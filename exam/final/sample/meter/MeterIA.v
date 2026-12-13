From CRIS.common Require Import CRIS.
From CRIS.exam_meter Require Import MeterI MeterA.

Set Implicit Arguments.
Local Open Scope nat_scope.

Module MeterIA. Section MeterIA.
  Context `{!crisG Γ Σ α β τ _S _I}.
  Context (R : meter_resources).

  Local Notation MA := (MeterA.t R).
  Local Notation MI := MeterI.t.

  Definition Ist (_ : stateGS Σ) : iProp Σ :=
    (∃ v, MeterI.v_total ↦tgt v↑ ∗ MeterAuth R v)%I.

  Lemma simF_add :
    ⊢ ISim.sim_fun open MA MI Ist (fid MeterHdr.add).
  Proof.
    cStartFunSim. simpl. unfold MeterA.add, MeterI.add.
    cStepsS. cStepsT. destruct Any.downcast; cStepsS; des_ifs.
    cStepsT.

    rename _q into old.
    iDestruct "IST" as "[%v [H AUTH]]". 
    iPoseProof (reading_valid with "AUTH ASM") as "%Hle".
    iMod (meter_add R v n with "AUTH") as "AUTH".
    iPoseProof (reading_snapshot with "AUTH") as "[AUTH READ]".
    
    cStepsT.
    cForceS (v + n). cForcesS. iSplit. iSplit. iFrame.
    iPureIntro. nia.
    
    cStep. iSplit. eauto.
    iExists (v + n). iFrame.
  Qed.

  Lemma simF_read :
    ⊢ ISim.sim_fun open MA MI Ist (fid MeterHdr.read).
  Proof.
    cStartFunSim. simpl. unfold MeterA.read, MeterI.read.
    cStepsS. cStepsT. destruct Any.downcast; cStepsS; des_ifs.
    cStepsT.

    rename _q into old.
    iDestruct "IST" as "[%v [H AUTH]]". 
    iPoseProof (reading_valid with "AUTH ASM") as "%Hle".
    iPoseProof (reading_snapshot with "AUTH") as "[AUTH READ]".

    cStepsT. cForceS v. cForcesS. iSplit. iFrame.
    iPureIntro. eauto.

    cStepsS. cStep. iSplit. eauto.
    iExists v. iFrame.
  Qed.

  Lemma sim : MeterA.init_cond R ⊢ ISim.t open MA MI Ist.
  Proof.
    cStartModSim.
    - simpl.
      iPoseProof (state_init_tgt_acc _ _ MeterI.v_total with "TGT") as
        (ov) "(%Hcv & CV & _)".
      { set_solver. }
      subst. simpl_map. simpl.
      iExists 0. iFrame.
    - iApply simF_add.
    - iApply simF_read.
  Qed.

  Theorem ctxr : MeterA.init_cond R ⊢ ctx_refines MI MA.
  Proof.
    iIntros "H". iApply main_adequacy. iApply sim. iFrame.
  Qed.
End MeterIA. End MeterIA.
