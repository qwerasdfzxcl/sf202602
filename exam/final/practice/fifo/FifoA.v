From CRIS.common Require Import CRIS.
From CRIS.exam_fifo Require Export FifoHdr FifoRes.

Set Implicit Arguments.

Module FifoA. Section FifoA.
  Context `{!crisG Γ Σ α β τ _S _I, !memGS}.
  Context (R : fifo_resources).

  Definition scopes : list string := [].

  (* Return a handle and ownership of the empty queue. *)
  Definition new (_ : ()) : itree crisE FifoHdr.loc :=
    l <- trigger (Choose FifoHdr.loc);;
    trigger (Guarantee (Queue R l []));;;
    Ret l.

  (* If there is room, append the input and return true.
     For a full queue, return its original ownership and false. *)
  Definition enqueue (arg : FifoHdr.loc * Z) : itree crisE bool :=
    let '(l, v) := arg in
    xs <- trigger (Take (list Z));;
    trigger (Assume (Queue R l xs));;;
    match xs with
    | [] =>
      trigger (Guarantee (Queue R l [v]));;;
      Ret true
    | [x] =>
      trigger (Guarantee (Queue R l [x; v]));;;
      Ret true
    | [x; y] =>
      trigger (Guarantee (Queue R l [x; y]));;;
      Ret false
    | _ => triggerUB
    end.

  (* Remove and return the first element, or return None for an empty queue. *)
  Definition dequeue (l : FifoHdr.loc) : itree crisE (option Z) :=
    xs <- trigger (Take (list Z));;
    trigger (Assume (Queue R l xs));;;
    match xs with
    | [] =>
      trigger (Guarantee (Queue R l []));;;
      Ret None
    | [x] =>
      trigger (Guarantee (Queue R l []));;;
      Ret (Some x)
    | [x; y] =>
      trigger (Guarantee (Queue R l [y]));;;
      Ret (Some x)
    | _ => triggerUB
    end.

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
