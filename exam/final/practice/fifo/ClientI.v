From CRIS.common Require Import CRIS.
From CRIS.exam_fifo Require Import FifoHdr ClientHdr.

Module ClientI. Section ClientI.
  Context `{!crisG Γ Σ α β τ _S _I}.

  Definition scopes : list string := [].

  Fixpoint rounds (l : FifoHdr.loc) (n : nat) : itree crisE () :=
    match n with
    | 0 => Ret tt
    | S n' =>
        x <- trigger (@IO () Z "input" tt);;
        y <- trigger (@IO () Z "input" tt);;
        first <- ccallU FifoHdr.enqueue (l, x);;
        second <- ccallU FifoHdr.enqueue (l, y);;
        if (first && second)%bool then
          a <- ccallU FifoHdr.dequeue l;;
          b <- ccallU FifoHdr.dequeue l;;
          match a, b with
          | Some u, Some v =>
              trigger (@IO Z () "output" u);;;
              trigger (@IO Z () "output" v);;;
              rounds l n'
          | _, _ => triggerUB
          end
        else triggerUB
    end.

  Definition main (n : nat) : itree crisE () :=
    l <- ccallU FifoHdr.new tt;;
    rounds l n.

  Definition fnsems : fnsemmap :=
    {[fid ClientHdr.main # (msk_real (msk_scp scopes msk_true),
      (None, cfunU ClientHdr.main main))]}.

  Program Definition smod : SMod.t := {|
    SMod.scopes := scopes;
    SMod.fnsems := fnsems;
    SMod.initial_st := ∅;
  |}.
  Solve All Obligations with mod_tac.

  Definition t := SMod.to_mod ∅ smod.
End ClientI. End ClientI.
