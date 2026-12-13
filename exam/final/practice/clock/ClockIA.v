From CRIS.common Require Import CRIS.
From CRIS.exam_clock Require Import ClockI ClockA.

Set Implicit Arguments.
Local Open Scope nat_scope.

Module ClockIA. Section ClockIA.
  Context `{!crisG Γ Σ α β τ _S _I}.
  Context (R : clock_resources).

  Local Notation MA := (ClockA.t R).
  Local Notation MI := ClockI.t.

  Definition Ist (_ : stateGS Σ) : iProp Σ :=
    (∃ t, ClockI.v_time ↦tgt t↑ ∗ (TimeAuth R t))%I.

  Lemma simF_tick :
    ⊢ ISim.sim_fun open MA MI Ist (fid ClockHdr.tick).
  Proof.
    cStartFunSim. simpl. unfold ClockA.tick, ClockI.tick.
    cStepsS. cStepsT. destruct Any.downcast; cStepsS; des_ifs.
    cStepsT.

    iDestruct "IST" as "[%t [H1 AUTH]]".
    cStepsT. cForceS (S t).
    iPoseProof (time_valid with "AUTH ASM") as "%H2".
    iMod (time_tick with "AUTH") as "AUTH".
    iPoseProof (time_snapshot with "AUTH") as "[AUTH TIME]".
    cForcesS. iSplitL "TIME". iFrame. iPureIntro. apply le_n_S, H2.
    cStepsS. cStep. iSplit. eauto. iExists (S t). iFrame.
  Qed.

  Lemma simF_now :
    ⊢ ISim.sim_fun open MA MI Ist (fid ClockHdr.now).
  Proof.
    cStartFunSim. simpl. unfold ClockA.now, ClockI.now.
    cStepsS. cStepsT. destruct Any.downcast; cStepsS; des_ifs.
    cStepsT.

    iDestruct "IST" as "[%t [H1 AUTH]]".
    cStepsT. cForceS t.
    iPoseProof (time_valid with "AUTH ASM") as "%H2".
    iPoseProof (time_snapshot with "AUTH") as "[AUTH TIME]".
    cForcesS. iSplitL "TIME". iFrame. eauto.
    cStepsS. cStep. iSplit. eauto. iExists t. iFrame.
  Qed.

  Lemma sim : ClockA.init_cond R ⊢ ISim.t open MA MI Ist.
  Proof.
    cStartModSim.
    - simpl.
      iPoseProof (state_init_tgt_acc _ _ ClockI.v_time with "TGT") as
        (ov) "(%Hcv & CV & _)".
      { set_solver. }
      subst. simpl_map. simpl.
      iExists 0. iFrame.
    - iApply simF_tick.
    - iApply simF_now.
  Qed.

  Theorem ctxr : ClockA.init_cond R ⊢ ctx_refines MI MA.
  Proof.
    iIntros "H". iApply main_adequacy. iApply sim. iApply "H".
  Qed.
End ClockIA. End ClockIA.
