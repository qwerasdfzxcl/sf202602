From CRIS.common Require Import CRIS.
From CRIS.exam_stack Require Import StackA ClientHdr ClientI ClientA.

Set Implicit Arguments.

Module ClientIA. Section ClientIA.
  Context `{!crisG Γ Σ α β τ _S _I, !memGS}.
  Context (R : stack_resources).

  Local Notation MA := ClientA.t.
  Local Notation MI := (ClientI.t ★ StackA.t R).

  Definition Ist (_ : stateGS Σ) : iProp Σ :=
    (True)%I.

  Lemma simF_main :
    ⊢ ISim.sim_fun open MA MI Ist (fid ClientHdr.main).
  Proof.
    cStartFunSim. simpl. unfold ClientA.main, ClientI.main.
    cStepsS. cStepsT. destruct Any.downcast; cStepsS; des_ifs.
    cStepsT.

    iInduction n as [|n IHn]. cStep. iSplit. eauto. iApply "IST".
    simpl. cStepsT. cInlineT. cStepsT. cStep. cStepsT. cInlineT. cStepsT.
    cForceT []. cForcesT. iSplitL "GRT". iFrame. 
    cStepsT. cInlineT. cStepsT. 
    cForceT [ret]. cForcesT. iSplitL "GRT". iFrame. 
    cStepsT. cStep. iApply "IHn". iApply "IST".
  Qed.

  Lemma sim : ClientA.init_cond ⊢ ISim.t open MA MI Ist.
  Proof.
    cStartModSim.
    - done.
    - iApply simF_main.
  Qed.

  Theorem ctxr : ClientA.init_cond ⊢ ctx_refines MI MA.
  Proof. iIntros "INIT". iApply main_adequacy. by iApply sim. Qed.
End ClientIA.

Section Concrete.
  Context `{!crisG Γ Σ α β τ _S _I, !memGS}.

  Corollary ctxr_linked :
    ClientA.init_cond ⊢
      ctx_refines (ClientI.t ★ StackA.t linked_resources) ClientA.t.
  Proof.
    iApply ctxr.
  Qed.
End Concrete.
End ClientIA.
