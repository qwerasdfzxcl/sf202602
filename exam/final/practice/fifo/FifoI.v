From CRIS.common Require Import CRIS.
From CRIS.exam_fifo Require Import FifoHdr.

Module FifoI. Section FifoI.
  Context `{!crisG Γ Σ α β τ _S _I}.

  Definition scopes : list string := [].

  Definition new (_ : ()) : itree crisE FifoHdr.loc :=
    'p : val <- ccallU MemHdr.alloc [Vint 3];;
    l <- (unptr p)?;;
    '_ : val <- ccallU MemHdr.store [Vptr l; Vint 0];;
    '_ : val <- ccallU MemHdr.store [Vptr (FifoHdr.offset l 1); Vint 0];;
    '_ : val <- ccallU MemHdr.store [Vptr (FifoHdr.offset l 2); Vint 0];;
    Ret l.

  Definition enqueue (arg : FifoHdr.loc * Z) : itree crisE bool :=
    let '(l, v) := arg in
    'size : val <- ccallU MemHdr.load [Vptr l];;
    match size with
    | Vint 0 =>
        '_ : val <- ccallU MemHdr.store [Vptr (FifoHdr.offset l 1); Vint v];;
        '_ : val <- ccallU MemHdr.store [Vptr l; Vint 1];;
        Ret true
    | Vint 1 =>
        '_ : val <- ccallU MemHdr.store [Vptr (FifoHdr.offset l 2); Vint v];;
        '_ : val <- ccallU MemHdr.store [Vptr l; Vint 2];;
        Ret true
    | Vint 2 => Ret false
    | _ => triggerUB
    end.

  Definition dequeue (l : FifoHdr.loc) : itree crisE (option Z) :=
    'size : val <- ccallU MemHdr.load [Vptr l];;
    match size with
    | Vint 0 => Ret None
    | Vint 1 =>
        'front : val <- ccallU MemHdr.load [Vptr (FifoHdr.offset l 1)];;
        '_ : val <- ccallU MemHdr.store [Vptr l; Vint 0];;
        x <- (unint front)?;;
        Ret (Some x)
    | Vint 2 =>
        'front : val <- ccallU MemHdr.load [Vptr (FifoHdr.offset l 1)];;
        'back : val <- ccallU MemHdr.load [Vptr (FifoHdr.offset l 2)];;
        '_ : val <- ccallU MemHdr.store [Vptr (FifoHdr.offset l 1); back];;
        '_ : val <- ccallU MemHdr.store [Vptr l; Vint 1];;
        x <- (unint front)?;;
        Ret (Some x)
    | _ => triggerUB
    end.

  Definition fnsems : fnsemmap :=
    {[fid FifoHdr.new # (msk_real (msk_scp scopes msk_true), (None, cfunU FifoHdr.new new));
      fid FifoHdr.enqueue # (msk_real (msk_scp scopes msk_true), (None, cfunU FifoHdr.enqueue enqueue));
      fid FifoHdr.dequeue # (msk_real (msk_scp scopes msk_true), (None, cfunU FifoHdr.dequeue dequeue))]}.

  Program Definition smod : SMod.t := {|
    SMod.scopes := scopes;
    SMod.fnsems := fnsems;
    SMod.initial_st := ∅;
  |}.
  Solve All Obligations with mod_tac.

  Definition t := SMod.to_mod ∅ smod.
End FifoI. End FifoI.
