package I3c;

import FIFOF::*;
import RegIf::*;
import I3cRegs::*;

function Reg#(t) roReg(t init) = interface Reg;
  method t _read = init;
  method Action _write(t _) = noAction;
endinterface;

typedef struct {
  Bool ibi;
  Bool dmaReq;
} I3cCfg;

typedef enum {
  ST_IDLE,
  ST_START,
  ST_ADDR_BIT,
  ST_ADDR_ACK,
  ST_TX_BIT,
  ST_TX_TBIT,
  ST_RX_BIT,
  ST_RX_TBIT,
  ST_STOP,
  ST_IBI_ADDR,
  ST_IBI_ACK,
  ST_IBI_MDB
} I3cState deriving (Bits, Eq);

interface I3cPins;
  (* always_ready, result = "scl_o"  *) method Bit#(1) scl_o;
  (* always_ready, result = "scl_oe" *) method Bit#(1) scl_oe;
  (* always_ready, result = "sda_o"  *) method Bit#(1) sda_o;
  (* always_ready, result = "sda_oe" *) method Bit#(1) sda_oe;
  (* always_ready, always_enabled, prefix = "" *)
  method Action pins_in((* port = "scl_i" *) Bit#(1) scl,
                        (* port = "sda_i" *) Bit#(1) sda);
endinterface

interface I3cDmaPins;
  (* always_ready, result = "tx_req" *) method Bool tx_req;
  (* always_ready, result = "rx_req" *) method Bool rx_req;
endinterface

interface I3cIfc#(numeric type aw, numeric type dw, numeric type depth);
  interface RegIf#(aw, dw) regs;
  interface I3cPins        pins;
  interface I3cDmaPins     dma;
  (* always_ready *) method Bool irq;
endinterface

module mkI3c#(I3cCfg cfg)(I3cIfc#(aw, dw, depth))
    provisos (Mul#(TDiv#(dw, 8), 8, dw), Add#(_a, 8, aw), Add#(_b, 32, dw),
              Add#(_c, 16, dw), Add#(_d, 8, dw), Add#(_e, 7, dw),
              Add#(_f, 4, dw), Add#(_g, 1, dw));

  I3cRegsIfc#(aw, dw) r <- mkI3cRegs(I3cRegsCfg { ibi: cfg.ibi });

  FIFOF#(Bit#(8)) txF <- mkUGSizedFIFOF(valueOf(depth));
  FIFOF#(Bit#(8)) rxF <- mkUGSizedFIFOF(valueOf(depth));

  Wire#(Bit#(1)) sclIn <- mkBypassWire;
  Wire#(Bit#(1)) sdaIn <- mkBypassWire;

  Reg#(I3cState) state <- mkReg(ST_IDLE);
  Reg#(Bit#(16)) divCnt <- mkReg(0);
  Reg#(Bit#(1))  phase  <- mkReg(0);
  Reg#(Bit#(4))  bitIdx <- mkReg(0);
  Reg#(Bit#(8))  shReg  <- mkReg(0);

  Reg#(Bit#(7))  cmdAddr <- mkReg(0);
  Reg#(Bit#(1))  cmdRnw  <- mkReg(0);
  Reg#(Bit#(8))  cmdLen  <- mkReg(0);
  Reg#(Bit#(2))  cmdOp   <- mkReg(0);
  Reg#(Bool)     cmdStop <- mkReg(True);
  Reg#(Bool)     cccHdr  <- mkReg(False);
  Reg#(Bool)     daaRead <- mkReg(False);
  Reg#(Bool)     nackFlag <- mkReg(False);

  Reg#(Bit#(1))  sclOut  <- mkReg(1);
  Reg#(Bit#(1))  sclOe   <- mkReg(0);
  Reg#(Bit#(1))  sdaOut  <- mkReg(1);
  Reg#(Bit#(1))  sdaOe   <- mkReg(0);

  Reg#(Bit#(7))  ibiAddr = roReg(0);
  Reg#(Bit#(1))  ibiRnw  = roReg(0);
  Reg#(Bit#(8))  ibiMdb  = roReg(0);
  Reg#(Bool)     ibiPend = roReg(False);
  if (cfg.ibi) begin
    ibiAddr <- mkReg(0);
    ibiRnw  <- mkReg(0);
    ibiMdb  <- mkReg(0);
    ibiPend <- mkReg(False);
  end

  Reg#(Bit#(4)) irqRaw <- mkReg(0);
  Reg#(Maybe#(Bit#(32))) cmdPend[2]    <- mkCReg(2, tagged Invalid);
  Reg#(Maybe#(Bit#(8)))  txPushPend[2] <- mkCReg(2, tagged Invalid);
  Reg#(Bool)             rxPopPend[2]  <- mkCReg(2, False);
  Reg#(Bit#(4))          irqClrPend[2] <- mkCReg(2, 0);
  Reg#(Bit#(4))          irqSetPend[2] <- mkCReg(2, 0);

  Wire#(Maybe#(Bit#(32))) cmdW    <- mkDWire(tagged Invalid);
  Wire#(Maybe#(Bit#(8)))  txPushW <- mkDWire(tagged Invalid);
  Wire#(Bit#(4))          irqClrW <- mkDWire(0);
  Wire#(Bit#(4))          irqSetW <- mkDWire(0);

  rule mark;
    if (cmdW matches tagged Valid .c) cmdPend[1] <= tagged Valid c;
    if (txPushW matches tagged Valid .b) txPushPend[1] <= tagged Valid b;
    if (r.rx_data_rd) rxPopPend[1] <= True;
    if (irqClrW != 0) irqClrPend[1] <= irqClrPend[1] | irqClrW;
    if (irqSetW != 0) irqSetPend[1] <= irqSetPend[1] | irqSetW;
  endrule

  Bit#(8) d8 = fromInteger(valueOf(depth));
  rule drive_regs;
    r.arch_id_in(32'h0600_000E);
    r.cap_in({ 22'h0, pack(cfg.dmaReq), pack(cfg.ibi), d8 });
    r.version_in(32'h0001_0000);
    r.status_busy_in(pack(state != ST_IDLE));
    r.status_tx_empty_in(pack(!txF.notEmpty));
    r.status_tx_full_in(pack(!txF.notFull));
    r.status_rx_empty_in(pack(!rxF.notEmpty));
    r.status_rx_full_in(pack(!rxF.notFull));
    r.status_nack_in(pack(nackFlag));
    r.status_ibi_pend_in(pack(cfg.ibi && ibiPend));
    if (cfg.ibi) begin
      r.ibi_data_addr_in(ibiAddr);
      r.ibi_data_rnw_in(ibiRnw);
      r.ibi_data_mdb_in(ibiMdb);
    end
    r.irq_raw_in(irqRaw);
    r.irq_sts_in(irqRaw & r.irq_en);
  endrule

  rule drive_rx_head (rxF.notEmpty);
    r.rx_data_in(rxF.first);
  endrule

  rule step;
    if (txPushPend[0] matches tagged Valid .b) begin
      if (txF.notFull) txF.enq(b);
      txPushPend[0] <= tagged Invalid;
    end
    if (rxPopPend[0]) begin
      if (rxF.notEmpty) rxF.deq;
      rxPopPend[0] <= False;
    end

    Bool doneEv = False;
    Bool nackEv = False;
    Bool ibiEv  = False;

    Bool odMode = (r.ctrl_i2c_mode == 1) || (r.ctrl_od_en == 1);
    Bit#(16) halfDiv = (state == ST_START || state == ST_ADDR_BIT || state == ST_ADDR_ACK || state == ST_STOP || odMode)
                       ? ((r.clk_div_od_div == 0) ? 16'd1 : r.clk_div_od_div)
                       : ((r.clk_div_pp_div == 0) ? 16'd1 : r.clk_div_pp_div);

    if (r.ctrl_en == 0) begin
      state <= ST_IDLE;
      sclOut <= 1; sclOe <= 0;
      sdaOut <= 1; sdaOe <= 0;
      divCnt <= 0;
      cmdPend[0] <= tagged Invalid;
    end else if (state == ST_IDLE) begin
      if (cmdPend[0] matches tagged Valid .c) begin
        sclOut <= 1; sclOe <= 0;
        sdaOut <= 1; sdaOe <= 0;
        divCnt <= 0;
        cmdPend[0] <= tagged Invalid;
        Bit#(2) op = c[17:16];
        cmdAddr <= c[6:0];
        cmdRnw  <= c[7];
        cmdLen  <= c[15:8];
        cmdOp   <= op;
        cmdStop <= (c[18] == 1);
        nackFlag <= False;
        cccHdr <= (op != 0);
        daaRead <= False;
        shReg <= (op != 0) ? { 7'h7E, 1'b0 } : { c[6:0], c[7] };
        state <= ST_START;
        phase <= 0;
      end else if (cfg.ibi && r.ctrl_ibi_en == 1 && sdaIn == 0 && sclIn == 1) begin
        // Target pulled SDA low while bus idle: accept IBI header
        state <= ST_IBI_ADDR;
        phase <= 0;
        bitIdx <= 0;
        shReg <= 0;
        sclOut <= 0; sclOe <= 1;
        sdaOut <= 1; sdaOe <= 0;
        divCnt <= 0;
      end else begin
        sclOut <= 1; sclOe <= 0;
        sdaOut <= 1; sdaOe <= 0;
        divCnt <= 0;
      end
    end else if (divCnt + 1 < halfDiv) begin
      // Respect clock stretching when driving SCL high in open-drain
      if (!(sclOut == 1 && sclOe == 0 && sclIn == 0))
        divCnt <= divCnt + 1;
    end else begin
      divCnt <= 0;
      case (state)
        ST_START: begin
          if (phase == 0) begin
            sclOut <= 1; sclOe <= 1;
            sdaOut <= 0; sdaOe <= 1;
            phase <= 1;
          end else begin
            sclOut <= 0; sclOe <= 1;
            bitIdx <= 0;
            phase <= 0;
            state <= ST_ADDR_BIT;
          end
        end
        ST_ADDR_BIT: begin
          if (phase == 0) begin
            sclOut <= 0; sclOe <= 1;
            sdaOut <= shReg[7];
            sdaOe <= (shReg[7] == 0) ? 1 : 0; // open-drain address
            phase <= 1;
          end else begin
            sclOut <= 1; sclOe <= 1;
            shReg <= { shReg[6:0], 1'b0 };
            if (bitIdx == 7) begin
              state <= ST_ADDR_ACK;
              phase <= 0;
            end else begin
              bitIdx <= bitIdx + 1;
              phase <= 0;
            end
          end
        end
        ST_ADDR_ACK: begin
          if (phase == 0) begin
            sclOut <= 0; sclOe <= 1;
            sdaOut <= 1; sdaOe <= 0;
            phase <= 1;
          end else begin
            sclOut <= 1; sclOe <= 1;
            if (sdaIn == 1) begin
              nackFlag <= True;
              nackEv = True;
              state <= ST_STOP;
              phase <= 0;
            end else if (cccHdr) begin
              cccHdr <= False;
              if (cmdOp == 2 && !daaRead) begin
                // ENTDAA: send 0x07 CCC then Sr + 0x7E R
                shReg <= 8'h07;
                state <= ST_TX_BIT;
                bitIdx <= 0;
                phase <= 0;
              end else begin
                // Broadcast CCC: send bytes from TX FIFO
                shReg <= txF.notEmpty ? txF.first : 8'h00;
                if (txF.notEmpty) txF.deq;
                state <= ST_TX_BIT;
                bitIdx <= 0;
                phase <= 0;
              end
            end else if (cmdLen == 0) begin
              state <= ST_STOP;
              phase <= 0;
            end else if (cmdRnw == 1 || daaRead) begin
              state <= ST_RX_BIT;
              bitIdx <= 0;
              phase <= 0;
            end else begin
              shReg <= txF.notEmpty ? txF.first : 8'h00;
              if (txF.notEmpty) txF.deq;
              state <= ST_TX_BIT;
              bitIdx <= 0;
              phase <= 0;
            end
          end
        end
        ST_TX_BIT: begin
          if (phase == 0) begin
            sclOut <= 0; sclOe <= 1;
            sdaOut <= shReg[7];
            sdaOe <= odMode ? ((shReg[7] == 0) ? 1 : 0) : 1; // push-pull in I3C SDR!
            phase <= 1;
          end else begin
            sclOut <= 1; sclOe <= 1;
            shReg <= { shReg[6:0], 1'b0 };
            if (bitIdx == 7) begin
              state <= ST_TX_TBIT;
              phase <= 0;
            end else begin
              bitIdx <= bitIdx + 1;
              phase <= 0;
            end
          end
        end
        ST_TX_TBIT: begin
          if (phase == 0) begin
            sclOut <= 0; sclOe <= 1;
            if (odMode) begin
              sdaOut <= 1; sdaOe <= 0; // I2C ACK slot
            end else begin
              Bit#(1) oddP = ~(^shReg); // T-bit odd parity
              sdaOut <= oddP; sdaOe <= 1;
            end
            phase <= 1;
          end else begin
            sclOut <= 1; sclOe <= 1;
            if (cmdOp == 2 && !daaRead) begin
              daaRead <= True;
              shReg <= { 7'h7E, 1'b1 };
              state <= ST_START;
              phase <= 0;
            end else if (cmdLen <= 1) begin
              cmdLen <= 0;
              state <= cmdStop ? ST_STOP : ST_IDLE;
              if (!cmdStop) doneEv = True;
              phase <= 0;
            end else begin
              cmdLen <= cmdLen - 1;
              shReg <= txF.notEmpty ? txF.first : 8'h00;
              if (txF.notEmpty) txF.deq;
              state <= ST_TX_BIT;
              bitIdx <= 0;
              phase <= 0;
            end
          end
        end
        ST_RX_BIT: begin
          if (phase == 0) begin
            sclOut <= 0; sclOe <= 1;
            sdaOut <= 1; sdaOe <= 0;
            phase <= 1;
          end else begin
            sclOut <= 1; sclOe <= 1;
            Bit#(8) nextB = { shReg[6:0], sdaIn };
            shReg <= nextB;
            if (bitIdx == 7) begin
              if (rxF.notFull) rxF.enq(nextB);
              state <= ST_RX_TBIT;
              phase <= 0;
            end else begin
              bitIdx <= bitIdx + 1;
              phase <= 0;
            end
          end
        end
        ST_RX_TBIT: begin
          if (phase == 0) begin
            sclOut <= 0; sclOe <= 1;
            Bool more = (cmdLen > 1);
            sdaOut <= more ? 0 : 1; // ACK/continue vs NACK/stop
            sdaOe <= odMode ? (more ? 1 : 0) : 1;
            phase <= 1;
          end else begin
            sclOut <= 1; sclOe <= 1;
            if (cmdLen <= 1) begin
              cmdLen <= 0;
              state <= cmdStop ? ST_STOP : ST_IDLE;
              if (!cmdStop) doneEv = True;
              phase <= 0;
            end else begin
              cmdLen <= cmdLen - 1;
              state <= ST_RX_BIT;
              bitIdx <= 0;
              phase <= 0;
            end
          end
        end
        ST_STOP: begin
          if (phase == 0) begin
            sclOut <= 0; sclOe <= 1;
            sdaOut <= 0; sdaOe <= 1;
            phase <= 1;
          end else begin
            sclOut <= 1; sclOe <= 1;
            sdaOut <= 1; sdaOe <= 1;
            state <= ST_IDLE;
            doneEv = True;
            phase <= 0;
          end
        end
        ST_IBI_ADDR: begin
          if (phase == 0) begin
            sclOut <= 0; sclOe <= 1;
            sdaOut <= 1; sdaOe <= 0;
            phase <= 1;
          end else begin
            sclOut <= 1; sclOe <= 1;
            Bit#(8) nextB = { shReg[6:0], sdaIn };
            shReg <= nextB;
            if (bitIdx == 7) begin
              if (cfg.ibi) begin
                ibiAddr <= nextB[7:1];
                ibiRnw  <= nextB[0];
              end
              state <= ST_IBI_ACK;
              phase <= 0;
            end else begin
              bitIdx <= bitIdx + 1;
              phase <= 0;
            end
          end
        end
        ST_IBI_ACK: begin
          if (phase == 0) begin
            sclOut <= 0; sclOe <= 1;
            sdaOut <= 0; sdaOe <= 1; // ACK IBI
            phase <= 1;
          end else begin
            sclOut <= 1; sclOe <= 1;
            state <= ST_IBI_MDB;
            bitIdx <= 0;
            phase <= 0;
          end
        end
        ST_IBI_MDB: begin
          if (phase == 0) begin
            sclOut <= 0; sclOe <= 1;
            sdaOut <= 1; sdaOe <= 0;
            phase <= 1;
          end else begin
            sclOut <= 1; sclOe <= 1;
            Bit#(8) nextB = { shReg[6:0], sdaIn };
            shReg <= nextB;
            if (bitIdx == 7) begin
              if (cfg.ibi) begin
                ibiMdb <= nextB;
                ibiPend <= True;
                ibiEv = True;
              end
              state <= ST_STOP;
              phase <= 0;
            end else begin
              bitIdx <= bitIdx + 1;
              phase <= 0;
            end
          end
        end
      endcase
    end

    Bit#(4) hwEv = { pack(rxF.notEmpty), pack(ibiEv), pack(nackEv), pack(doneEv) };
    Bit#(4) nextIrq = (irqRaw & ~irqClrPend[0]) | irqSetPend[0] | hwEv;
    irqRaw <= nextIrq;
    irqClrPend[0] <= 0;
    irqSetPend[0] <= 0;
  endrule

  interface RegIf regs;
    method ActionValue#(RegRsp#(dw)) access(RegReq#(aw, dw) req);
      Bit#(8) a = truncate(req.addr);
      if (req.write && a == 8'h0C) cmdW <= tagged Valid truncate(req.wdata);
      if (req.write && a == 8'h10) txPushW <= tagged Valid truncate(req.wdata);
      if (req.write && a == 8'h2C) irqClrW <= truncate(req.wdata);
      if (req.write && a == 8'h30) irqSetW <= truncate(req.wdata);
      let rsp <- r.regs.access(req);
      return rsp;
    endmethod
  endinterface

  interface I3cPins pins;
    method Bit#(1) scl_o = sclOut;
    method Bit#(1) scl_oe = sclOe;
    method Bit#(1) sda_o = sdaOut;
    method Bit#(1) sda_oe = sdaOe;
    method Action pins_in(Bit#(1) scl, Bit#(1) sda);
      sclIn <= scl;
      sdaIn <= sda;
    endmethod
  endinterface

  interface I3cDmaPins dma;
    method Bool tx_req = cfg.dmaReq && (r.ctrl_en == 1) && txF.notFull;
    method Bool rx_req = cfg.dmaReq && (r.ctrl_en == 1) && rxF.notEmpty;
  endinterface

  method Bool irq = (irqRaw & r.irq_en) != 0;
endmodule

endpackage
