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
    (∃ v, (ClockI.v_time ↦tgt v↑) ∗ (TimeAuth R v))%I.

  Lemma simF_tick :
    ⊢ ISim.sim_fun open MA MI Ist (fid ClockHdr.tick).
  Proof using.
    cStartFunSim. simpl. unfold ClockA.tick; unfold ClockI.tick.
    cStepsS. cStepsT. destruct Any.downcast; cStepsS; des_ifs.
    
    iDestruct "IST" as (v) "(CLOCK & AUTH)".
    iMod (time_tick with "AUTH") as "AUTH".
    cStepsT. cStep.
    
    iSplit. eauto.
    unfold Ist. iExists (S v). iFrame.
  Qed.

  Lemma simF_now :
    ⊢ ISim.sim_fun open MA MI Ist (fid ClockHdr.now).
  Proof using.
    cStartFunSim. simpl. unfold ClockA.now; unfold ClockI.now.
    cStepsS. cStepT. destruct Any.downcast; cStepsS; des_ifs.
    rename _q into old. iRename "ASM" into "TIME_OLD".

    iDestruct "IST" as (cur) "(CLOCK & AUTH)".
    cForceS cur. cForceS. 

    iPoseProof (time_snapshot with "AUTH") as "(AUTH & TIME_CUR)".
    iPoseProof (time_valid with "AUTH TIME_OLD") as "#H".
    iDestruct "H" as "-#H".
    
    iSplitL "TIME_CUR H". iFrame.
    cStepsS. cStepsT. cStep. iSplit; eauto.
    unfold Ist. iExists cur. iFrame.
  Qed.

  Lemma sim : ClockA.init_cond R ⊢ ISim.t open MA MI Ist.
  Proof using.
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
  Proof using.
    iIntros "INIT". iApply main_adequacy. iApply sim. iFrame. 
  Qed.

End ClockIA. End ClockIA.
