From CRIS.common Require Import CRIS.
From CRIS.exam_fifo Require Export FifoHdr FifoRes.

Set Implicit Arguments.

Module FifoA. Section FifoA.
  Context `{!crisG Γ Σ α β τ _S _I, !memGS}.
  Context (R : fifo_resources).

  Definition scopes : list string := [].

  (* Return a handle and ownership of the empty queue. *)
  Definition new (_ : ()) : itree crisE FifoHdr.loc.
  Admitted.

  (* If there is room, append the input and return true.
     For a full queue, return its original ownership and false. *)
  Definition enqueue (arg : FifoHdr.loc * Z) : itree crisE bool.
  Admitted.

  (* Remove and return the first element, or return None for an empty queue. *)
  Definition dequeue (l : FifoHdr.loc) : itree crisE (option Z).
  Admitted.

  Definition fnsems : fnsemmap :=
    {[fid FifoHdr.new # (msk_scp scopes msk_true, (None, cfunU FifoHdr.new new));
      fid FifoHdr.enqueue # (msk_scp scopes msk_true, (None, cfunU FifoHdr.enqueue enqueue));
      fid FifoHdr.dequeue # (msk_scp scopes msk_true, (None, cfunU FifoHdr.dequeue dequeue))]}.

  Program Definition smod : SMod.t := {|
    SMod.scopes := scopes;
    SMod.fnsems := fnsems;
    SMod.initial_st := ∅;
  |}.
  Solve All Obligations with mod_tac.

  Definition init_cond : iProp Σ := emp.
  Definition t := SMod.to_mod ∅ smod.
End FifoA. End FifoA.
