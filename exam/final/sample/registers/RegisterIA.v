From CRIS.common Require Import CRIS.
From CRIS.exam_registers Require Import RegisterI RegisterA.

Set Implicit Arguments.
Local Open Scope nat_scope.

Module RegisterIA. Section RegisterIA.
  Context `{!crisG Γ Σ α β τ _S _I}.
  Context (R : register_resources).

  Local Notation MA := (RegisterA.t R).
  Local Notation MI := RegisterI.t.

  (* Relate the concrete map to authority and account for freshness of [next]. *)
  Definition Ist (_ : stateGS Σ) : iProp Σ :=
    (∃ (x: nat) (mp: gmap nat nat), 
      RegisterI.v_registers ↦tgt (x, mp)↑ 
      ∗ RegAuth R mp 
      ∗ ⌜∀ y, (x <= y) -> (mp !! y = None)⌝)%I.

  Lemma simF_new :
    ⊢ ISim.sim_fun open MA MI Ist (fid RegisterHdr.new).
  Proof.
    cStartFunSim. simpl. unfold RegisterA.new, RegisterI.new.
    cStepsS. cStepsT. destruct Any.downcast; cStepsS; des_ifs.
    cStepsT.

    iDestruct "IST" as "[%k [%mp [H1 [AUTH %H2]]]]". cStepsT.
    pose proof (H2 k) as H3. pose proof (le_n k) as H4. apply H3 in H4.
    iMod (slot_insert R _ _ n H4 with "AUTH") as "[AUTH SLOT]".
    cForceS k. cForcesS. iSplitL "SLOT". iFrame.

    cStepsS. cStep. iSplitL "". eauto.
    iExists (S k), (<[k:=n]> mp). iSplitL "H1". iFrame.
    iSplitL "AUTH". iFrame.
    iPureIntro. intros z H5. specialize H2 with z.
    assert (k <= z) as H6. {nia. } apply H2 in H6.
    assert (not (k = z)) as H7. {nia. }
    rewrite (lookup_insert_ne mp k z n H7). eauto.
  Qed.

  Lemma simF_swap :
    ⊢ ISim.sim_fun open MA MI Ist (fid RegisterHdr.swap).
  Proof.
    cStartFunSim. simpl. unfold RegisterA.swap, RegisterI.swap.
    cStepsS. cStepsT. destruct Any.downcast; cStepsS; des_ifs.
    cStepsS. cStepsT.

    iDestruct "IST" as "[%k [%mp [H1 [AUTH %H2]]]]". cStepsT.
    iPoseProof (slot_lookup with "AUTH ASM") as "%H3". rewrite H3.
    cStepsT.
    
    rename n into k'.
    rename _q into old.
    rename n0 into new.

    iMod (slot_update R _ _ _ new with "AUTH ASM") as "[H4 H5]".
    cForcesS. iSplitL "H5". iFrame. cStepsS. cStep.

    iSplitL "". eauto. iExists k, (<[k':=new]> mp).
    iSplitL "H1". iFrame.
    iSplitL "H4". iFrame.

    iPureIntro.
    intros y H. specialize H2 with y. apply H2 in H.
    assert (k' ≠ y) as H5. 
    {
      intros H6. rewrite H6 in H3. rewrite H in H3.
      inversion H3.
    }
    rewrite (lookup_insert_ne mp k' y new H5).
    eauto.
  Qed.

  Lemma simF_get :
    ⊢ ISim.sim_fun open MA MI Ist (fid RegisterHdr.get).
  Proof.
    cStartFunSim. simpl. unfold RegisterA.get, RegisterI.get.
    cStepsS. cStepsT. destruct Any.downcast; cStepsS; des_ifs.
    cStepsS. cStepsT.

    iDestruct "IST" as "[%k [%mp [H1 [AUTH %H2]]]]". cStepsT.
    rename _q into old.
    iPoseProof (slot_lookup with "AUTH ASM") as "%H3". rewrite H3.
    cStepsT.

    cForcesS. iSplitL "ASM". iFrame. cStepsS. cStep.
    iSplit. eauto. iExists k, mp.
    iSplitL "H1". iFrame.
    iSplitL "AUTH". iFrame.
    iPureIntro. eauto.
  Qed.

  Lemma sim : RegisterA.init_cond R ⊢ ISim.t open MA MI Ist.
  Proof.
    cStartModSim.
    - simpl. iPoseProof (state_init_tgt_acc _ _ RegisterI.v_registers with "TGT") as
        (ov) "(%Hcv & CV & _)".
      { set_solver. } 
      subst. simpl_map. simpl.
      iExists 0, ∅. iFrame. iPureIntro. eauto.
    - iApply simF_new.
    - iApply simF_swap.
    - iApply simF_get. 
  Qed.

  Theorem ctxr : RegisterA.init_cond R ⊢ ctx_refines MI MA.
  Proof.
    iIntros "H". iApply main_adequacy. iApply sim. iApply "H".
  Qed.
End RegisterIA. End RegisterIA.
