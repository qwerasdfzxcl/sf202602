From CRIS.common Require Import CRIS.
From CRIS.exam_meter Require Import MeterA ClientHdr ClientI ClientA.

Set Implicit Arguments.
Local Open Scope nat_scope.

Module ClientIA. Section ClientIA.
  Context `{!crisG Γ Σ α β τ _S _I}.
  Context (R : meter_resources).

  Local Notation MA := ClientA.t.
  Local Notation MI := (ClientI.t ★ MeterA.t R).

  Definition Ist (_ : stateGS Σ) : iProp Σ :=
    (∃ v, Reading R v)%I.

  Lemma simF_main :
    ⊢ ISim.sim_fun open MA MI Ist (fid ClientHdr.main).
  Proof.
    cStartFunSim. simpl. unfold ClientA.main, ClientI.main.
    cStepsS. cStepsT. destruct Any.downcast; cStepsS; des_ifs.
    cStepsT.

    iDestruct "IST" as "[%v READ]".
    cInlineT. cStepsT. cForceT v. cForcesT. iFrame. cStepsT.
    iDestruct "GRT" as "[READ %H1]".
    cInlineT. cStepsT. cForceT _q. cForcesT. iFrame. cStepsT.
    iDestruct "GRT" as "[READ %H2]".
    cInlineT. cStepsT. cForceT _q0. cForcesT. iFrame. cStepsT.
    iDestruct "GRT" as "[READ %H3]".

    assert ((_q + n <=? _q1)= true).
    { apply leb_correct. nia. }
    rewrite H. cStepsT. cStep.

    iSplit. eauto. iFrame.
  Qed.

  Lemma sim : ClientA.init_cond R ⊢ ISim.t open MA MI Ist.
  Proof.
    cStartModSim.
    - iFrame.
    - iApply simF_main.
  Qed.

  Theorem ctxr : ClientA.init_cond R ⊢ ctx_refines MI MA.
  Proof.
    iIntros "H". iApply main_adequacy. iApply sim. iApply "H".
  Qed.
End ClientIA. End ClientIA.
