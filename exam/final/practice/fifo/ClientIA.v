From CRIS.common Require Import CRIS.
From CRIS.exam_fifo Require Import FifoA ClientHdr ClientI ClientA.

Set Implicit Arguments.

Module ClientIA. Section ClientIA.
  Context `{!crisG Γ Σ α β τ _S _I, !memGS}.
  Context (R : fifo_resources).

  Local Notation MA := ClientA.t.
  Local Notation MI := (ClientI.t ★ FifoA.t R).

  Definition Ist (_ : stateGS Σ) : iProp Σ.
  Admitted.

  (* After inlining [new], carry ownership of the empty queue into each round. *)
  Lemma simF_main :
    ⊢ ISim.sim_fun open MA MI Ist (fid ClientHdr.main).
  Admitted.

  Lemma sim : ClientA.init_cond ⊢ ISim.t open MA MI Ist.
  Admitted.

  Theorem ctxr : ClientA.init_cond ⊢ ctx_refines MI MA.
  Admitted.
End ClientIA.

Section Concrete.
  Context `{!crisG Γ Σ α β τ _S _I, !memGS}.

  Corollary ctxr_fifo :
    ClientA.init_cond ⊢
      ctx_refines (ClientI.t ★ FifoA.t fifo_instance) ClientA.t.
  Proof. apply ctxr. Qed.
End Concrete.
End ClientIA.
