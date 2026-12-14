From CRIS.common Require Import CRIS.
From CRIS.exam_fifo Require Import FifoA ClientHdr ClientI ClientA.

Set Implicit Arguments.

Module ClientIA. Section ClientIA.
  Context `{!crisG Γ Σ α β τ _S _I, !memGS}.
  Context (R : fifo_resources).

  Local Notation MA := ClientA.t.
  Local Notation MI := (ClientI.t ★ FifoA.t R).

  Definition Ist (_ : stateGS Σ) : iProp Σ :=
    (True)%I.

  (* After inlining [new], carry ownership of the empty queue into each round. *)
  Lemma simF_main :
    ⊢ ISim.sim_fun open MA MI Ist (fid ClientHdr.main).
  Proof.
    cStartFunSim. simpl. unfold ClientA.main, ClientI.main.
    cStepsS. cStepsT. destruct Any.downcast; cStepsS; des_ifs.
    cStepsT.

    cInlineT. cStepsT. unfold ClientI.rounds.
    iStopProof. induction n as [|n IHn]. iIntros "[IST Q]". cStep. done.
    iIntros "[IST Q]". cStep. cStep. cStepsT. 
    cInlineT. cStepsT. cForceT []. cForcesT. iFrame. cStepsT.
    cInlineT. cStepsT. cForceT [ret]. cForcesT. iFrame. cStepsT.
    cInlineT. cStepsT. cForceT [ret; ret0]. cForcesT. iFrame. cStepsT.
    cInlineT. cStepsT. cForceT [ret0]. cForcesT. iFrame. cStepsT.
    cStep. cStep. iStopProof. apply IHn.
  Qed.

  Lemma sim : ClientA.init_cond ⊢ ISim.t open MA MI Ist.
  Proof.
    cStartModSim. done. iApply simF_main.
  Qed.

  Theorem ctxr : ClientA.init_cond ⊢ ctx_refines MI MA.
  Proof.
    iIntros "H". iApply main_adequacy. iApply sim. iApply "H".
  Qed.
End ClientIA.

Section Concrete.
  Context `{!crisG Γ Σ α β τ _S _I, !memGS}.

  Corollary ctxr_fifo :
    ClientA.init_cond ⊢
      ctx_refines (ClientI.t ★ FifoA.t fifo_instance) ClientA.t.
  Proof. apply ctxr. Qed.
End Concrete.
End ClientIA.
