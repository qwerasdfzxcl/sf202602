From CRIS.common Require Import CRIS.
From CRIS.exam_registers Require Import RegisterA ClientHdr ClientI ClientA.

Set Implicit Arguments.

Module ClientIA. Section ClientIA.
  Context `{!crisG Γ Σ α β τ _S _I}.
  Context (R : register_resources).

  Local Notation MA := ClientA.t.
  Local Notation MI := (ClientI.t ★ RegisterA.t R).

  Definition Ist (_ : stateGS Σ) : iProp Σ :=
    (True)%I.

  Lemma simF_main :
    ⊢ ISim.sim_fun open MA MI Ist (fid ClientHdr.main).
  Proof.
    cStartFunSim. simpl. unfold ClientA.main, ClientI.main.
    cStepsS. cStepsT. destruct Any.downcast; cStepsS; des_ifs.
    cStepsS. cStepsT.

    cInlineT. cStepsT. cInlineT. cStepsT.
    cInlineT. cStepsT. cForceT 7. cForcesT. 
    iSplitL "GRT". iFrame. cStepsT.
    cInlineT. cStepsT. cForceT 11. cForcesT.
    iSplitL "GRT'". iFrame. cStepsT.
    cStep.

    eauto.
  Qed.

  Lemma sim : ClientA.init_cond ⊢ ISim.t open MA MI Ist.
  Proof.
    cStartModSim.
    - done.
    - iApply simF_main.
  Qed.

  Theorem ctxr : ClientA.init_cond ⊢ ctx_refines MI MA.
  Proof.
    iIntros "H". iApply main_adequacy. iApply sim. iApply "H".
  Qed.
End ClientIA. End ClientIA.
