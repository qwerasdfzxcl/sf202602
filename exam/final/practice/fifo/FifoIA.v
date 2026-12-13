From CRIS.common Require Import CRIS.
From CRIS.imp_system.mem Require Import MemTactics.
From CRIS.exam_fifo Require Import FifoI FifoA.

Set Implicit Arguments.

Module FifoIA. Section FifoIA.
  Context `{!crisG Γ Σ α β τ _S _I, !memGS}.
  Context (R : fifo_resources).

  Local Notation MA := (FifoA.t R).
  Local Notation MI := (FifoI.t ★ MemA.t ∅).

  Definition Ist (_ : stateGS Σ) : iProp Σ.
  Admitted.

  Lemma simF_new :
    ⊢ ISim.sim_fun open MA MI Ist (fid FifoHdr.new).
  Admitted.

  Lemma simF_enqueue :
    ⊢ ISim.sim_fun open MA MI Ist (fid FifoHdr.enqueue).
  Admitted.

  Lemma simF_dequeue :
    ⊢ ISim.sim_fun open MA MI Ist (fid FifoHdr.dequeue).
  Admitted.

  Lemma sim : FifoA.init_cond ⊢ ISim.t open MA MI Ist.
  Admitted.

  Theorem ctxr : FifoA.init_cond ⊢ ctx_refines MI MA.
  Admitted.
End FifoIA.

Section Concrete.
  Context `{!crisG Γ Σ α β τ _S _I, !memGS}.

  Corollary ctxr_fifo :
    FifoA.init_cond ⊢
      ctx_refines (FifoI.t ★ MemA.t ∅) (FifoA.t fifo_instance).
  Proof. apply ctxr. Qed.
End Concrete.
End FifoIA.
