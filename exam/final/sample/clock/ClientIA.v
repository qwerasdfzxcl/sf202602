From CRIS.common Require Import CRIS.
From CRIS.exam_clock Require Import ClockA ClientHdr ClientI ClientA.

Set Implicit Arguments.
Local Open Scope nat_scope.

Module ClientIA. Section ClientIA.
  Context `{!crisG Γ Σ α β τ _S _I}.
  Context (R : clock_resources).

  Local Notation MA := ClientA.t.
  Local Notation MI := (ClientI.t ★ ClockA.t R).

  Definition Ist (_ : stateGS Σ) : iProp Σ :=
    (Time R 0)%I.

  Lemma simF_main :
    ⊢ ISim.sim_fun open MA MI Ist (fid ClientHdr.main).
  Proof using.
    cStartFunSim. simpl. unfold ClientA.main. unfold ClientI.main.
    cStepsS. cStepsT. destruct Any.downcast; cStepsS; des_ifs.
    cStepsT. cInlineT. cStepsT. cForceT 0. cForcesT.

    unfold Ist. iSplit. iFrame.
    cStepsT. cInlineT. cStepsT. cInlineT. cStepsT. cForceT _q. cForcesT.

    iDestruct "GRT" as "(T1 & H1)". iSplit. iFrame.
    cStepsT.

    iDestruct "GRT" as "(T2 & H2)".
    iDestruct "H2" as "%H2". apply leb_correct in H2. rewrite H2.
    cStepsT. cStep.

    iSplit. eauto. iFrame.
  Qed.

  Lemma sim : ClientA.init_cond R ⊢ ISim.t open MA MI Ist.
  Proof using.
    cStartModSim.
    - done.
    - iApply simF_main.
  Qed. 

  Theorem ctxr : ClientA.init_cond R ⊢ ctx_refines MI MA.
    iIntros "INIT". iApply main_adequacy. iApply sim. iFrame. 
  Qed.
End ClientIA. End ClientIA.
