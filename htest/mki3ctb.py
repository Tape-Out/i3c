"""i3c behavior testbench generator."""
import json
import pathlib
import sys

out = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else ".")
out.mkdir(parents=True, exist_ok=True)
cfg = json.loads(sys.argv[2]) if len(sys.argv) > 2 else {}
label = cfg.get("label", "")
k = cfg.get("knobs", {})
depth = int(k.get("depth", 8))
ibi = bool(k.get("ibi", False))
dma_req = bool(k.get("dmaReq", False))

cap_val = depth | ((1 if ibi else 0) << 8) | ((1 if dma_req else 0) << 9)
feats = f"ibi: {'True' if ibi else 'False'}, dmaReq: {'True' if dma_req else 'False'}"

ibi_tests = ("""
    // IBI capture test
    wr(8'h00, 32'h0000_0009); // en=1, ibi_en=1
    wr(8'h2C, 32'hF);
    // Pull SDA low while SCL=1 to initiate IBI with slaveTx pre-armed
    action
      slaveTx <= 19'h15679; // { 1'b0 (START), 8'h55 (addr+rnw), 1'b1 (ACK slot), 8'h3C (MDB), 1'b1 (STOP release) }
      slaveIdx <= 18;
      slaveDrive <= True;
    endaction
    repeat (120) noAction;
    slaveDrive <= False;
    rdCheck(8'h18, 32'h0000_3CAA); // mdb=0x3C, rnw=1, addr=0x2A
""" if ibi else "")

dma_tests = ("""
    // DMA tx_req / rx_req check
    action
      if (!d.dma.tx_req) begin
        $display("FAIL dma.tx_req low when TX FIFO empty");
        bad <= True;
      end
    endaction
""" if dma_req else "")

TEMPLATE = """package I3c@L@Tb;

import StmtFSM::*;
import RegIf::*;
import I3c::*;

(* synthesize *)
module mkI3c@L@Tb(Empty);
  I3cIfc#(8, 32, @DEPTH@) d <- mkI3c(I3cCfg { @FEATS@ });

  Reg#(Bool) bad <- mkReg(False);
  Reg#(Bit#(1)) prevScl <- mkReg(1);
  Reg#(Bool) slaveAck <- mkReg(False);
  Reg#(Bool) slaveDrive <- mkReg(False);
  Reg#(Bit#(19)) slaveTx <- mkReg(19'h15679);
  Reg#(Bit#(5)) slaveIdx <- mkReg(18);

  Bool sdaDriveLow = slaveAck || (slaveDrive && slaveTx[slaveIdx] == 0);
  Bit#(1) busScl = (d.pins.scl_oe == 1) ? d.pins.scl_o : 1;
  Bit#(1) busSda = sdaDriveLow ? 0 : ((d.pins.sda_oe == 1) ? d.pins.sda_o : 1);

  rule bus_wire;
    d.pins.pins_in(busScl, busSda);
    prevScl <= busScl;
    if (slaveDrive && busScl == 0 && prevScl == 1 && slaveIdx > 0)
      slaveIdx <= slaveIdx - 1;
  endrule

  function Stmt wr(Bit#(8) a, Bit#(32) v);
    return (seq action
      let _ <- d.regs.access(RegReq { addr: a, write: True, wdata: v, wstrb: 4'hF });
    endaction endseq);
  endfunction

  function Stmt rdCheck(Bit#(8) a, Bit#(32) exp);
    return (seq action
      let x <- d.regs.access(RegReq { addr: a, write: False, wdata: 0, wstrb: 4'hF });
      if (x.rdata != exp) begin
        $display("FAIL rd %02h got %08h want %08h", a, x.rdata, exp);
        bad <= True;
      end
    endaction endseq);
  endfunction

  Stmt test = seq
    // IDs
    rdCheck(8'hF4, 32'h0600_000E);
    rdCheck(8'hF8, 32'h@CAP@);
    rdCheck(8'hFC, 32'h0001_0000);

    // Enable controller & configure dividers
    wr(8'h08, 32'h0002_0002);
    wr(8'h00, 32'h0000_0001);
    @DMA_TESTS@

    // SDR Write 1 byte (0xA5) to addr 0x2A
    wr(8'h10, 32'hA5);
    // cmd: addr=0x2A, rnw=0, len=1, op=0 (SDR), stop=1 -> 0x0004_012A
    wr(8'h0C, 32'h0004_012A);
    // Wait for address + ACK (ack=0 on bus because sda pulled low during ACK)
    slaveAck <= True;
    repeat (180) noAction;
    slaveAck <= False;
    // Check not busy
    action
      let x <- d.regs.access(RegReq { addr: 8'h04, write: False, wdata: 0, wstrb: 4'hF });
      if (x.rdata[0] != 0 || x.rdata[5] != 0) begin
        $display("FAIL SDR write status=%08h", x.rdata);
        bad <= True;
      end
    endaction

    // CCC broadcast (op=1, 7'h7E + byte 0x12)
    wr(8'h10, 32'h12);
    wr(8'h0C, 32'h0005_0100);
    slaveAck <= True;
    repeat (180) noAction;
    slaveAck <= False;

    // IRQ_SET / IRQ_CLR
    wr(8'h2C, 32'hF);
    wr(8'h24, 32'hF);
    wr(8'h30, 32'h1);
    repeat (2) noAction;
    action
      if (!d.irq) begin
        $display("FAIL irq_set did not raise irq");
        bad <= True;
      end
    endaction
    wr(8'h2C, 32'hF);
    repeat (2) noAction;
    action
      if (d.irq) begin
        $display("FAIL irq_clr did not clear irq");
        bad <= True;
      end
    endaction

    @IBI_TESTS@
  endseq;

  FSM fsm <- mkFSM(test);
  Reg#(Bool) started <- mkReg(False);
  Reg#(Bit#(32)) cyc <- mkReg(0);
  rule go (!started); started <= True; fsm.start; endrule
  rule tick;
    cyc <= cyc + 1;
    if (cyc > 20000) begin $display("TIMEOUT"); $finish(1); end
  endrule
  rule fin (started && fsm.done);
    if (bad) $display("FAILED");
    else $display("PASS i3c: depth=@DEPTH@");
    $finish(bad ? 1 : 0);
  endrule
endmodule

endpackage
"""

txt = (TEMPLATE.replace("@L@", label)
       .replace("@DEPTH@", str(depth))
       .replace("@FEATS@", feats)
       .replace("@CAP@", f"{cap_val:08X}")
       .replace("@DMA_TESTS@", dma_tests)
       .replace("@IBI_TESTS@", ibi_tests))

(out / f"I3c{label}Tb.bsv").write_text(txt, encoding="utf-8")
print(f"  i3c tb ready: depth={depth} ibi={ibi} dmaReq={dma_req}")
