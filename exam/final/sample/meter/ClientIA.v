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

    cInlineT. cStepsT.
    iDestruct "IST" as "[%v READ]".
    cForceT v. cForcesT. iSplit. iFrame.
    
    cStepsT. cInlineT. cStepsT.
    cForceT _q. cForcesT.
    iDestruct "GRT" as "[R2 %H1]".
    iSplit. iFrame.

    cStepsT. cInlineT. cStepsT.
    cForceT _q0. cForcesT.
    iDestruct "GRT" as "[R3 %H2]".
    iSplit. iFrame.

    cStepsT. iDestruct "GRT" as "[R4 %H3]".
    pose proof (Nat.le_trans (_q + n) _q0 _q1 H2 H3) as H4.
    pose proof (leb_correct (_q + n) _q1 H4) as H5.
    rewrite H5. cStepsT. cStep.

    iSplit. eauto. iExists _q1. iFrame.
  Qed.

  Lemma sim : ClientA.init_cond R ⊢ ISim.t open MA MI Ist.
  Proof.
    cStartModSim.
    - iExists 0. iFrame.
    - iApply simF_main. 
  Qed.

  Theorem ctxr : ClientA.init_cond R ⊢ ctx_refines MI MA.
  Proof.
    iIntros "H". iApply main_adequacy. iApply sim. iFrame.
  Qed.
End ClientIA. End ClientIA.
