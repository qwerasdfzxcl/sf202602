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
    (∃ sz m, RegisterI.v_registers ↦tgt (sz, m)↑ ∗ (RegAuth R m) ∗ ⌜∀ k, (sz <= k) → (m !! k = None)⌝)%I.

  Lemma simF_new :
    ⊢ ISim.sim_fun open MA MI Ist (fid RegisterHdr.new).
  Proof.
    cStartFunSim. simpl. unfold RegisterA.new, RegisterI.new.
    cStepsS. cStepsT. destruct Any.downcast; cStepsS; des_ifs.
    cStepsT.

    iDestruct "IST" as "[%sz [%m [H1 [AUTH %H2]]]]".
    cStepsT. assert (m !! sz = None). { apply H2. nia. }
    iMod (slot_insert R m sz n H with "AUTH") as "[H3 SLOT]".
    cForceS sz. cForcesS. iFrame. cStepsS. cStep.

    iSplit. eauto. iExists (S sz). iExists (<[sz:=n]> m).
    iFrame. iPureIntro. intros k H4.
    assert (sz ≠ k). { nia. }
    rewrite (lookup_insert_ne m sz k n H0).
    apply H2. nia.
  Qed.

  Lemma simF_swap :
    ⊢ ISim.sim_fun open MA MI Ist (fid RegisterHdr.swap).
  Proof.
    cStartFunSim. simpl. unfold RegisterA.swap, RegisterI.swap.
    cStepsS. cStepsT. destruct Any.downcast; cStepsS; des_ifs.
    cStepsS. cStepsT.

    iDestruct "IST" as "[%sz [%m [H1 [AUTH %H2]]]]".
    cStepsT. iPoseProof (slot_lookup R m n _q with "AUTH ASM") as "%H3".
    rewrite H3. cStepsT. 
    iMod (slot_update R m n _q n0 with "AUTH ASM") as "[AUTH SLOT]".
    cForcesS. iFrame. cStepsS. cStep.

    iSplit. eauto. iExists sz. iExists (<[n:=n0]> m).
    iFrame. iPureIntro. intros k H4.
    assert (n ≠ k). 
    { 
      apply H2 in H4. intros H5. rewrite <-H5 in H4. 
      rewrite H4 in H3. inversion H3.
    }
    rewrite (lookup_insert_ne m n k n0 H).
    eauto.
  Qed.

  Lemma simF_get :
    ⊢ ISim.sim_fun open MA MI Ist (fid RegisterHdr.get).
  Proof.
    cStartFunSim. simpl. unfold RegisterA.get, RegisterI.get.
    cStepsS. cStepsT. destruct Any.downcast; cStepsS; des_ifs.
    cStepsT.

    iDestruct "IST" as "[%sz [%m [H1 [AUTH %H2]]]]".
    cStepsT. iPoseProof (slot_lookup R m n _q with "AUTH ASM") as "%H3".
    rewrite H3. cStepsT. cForcesS. iFrame. cStepsS. cStep.

    iSplit. eauto. iFrame. iPureIntro. eauto. 
  Qed.

  Lemma sim : RegisterA.init_cond R ⊢ ISim.t open MA MI Ist.
  Proof.
    cStartModSim.
    - simpl.
      iPoseProof (state_init_tgt_acc _ _ RegisterI.v_registers with "TGT") as
        (ov) "(%Hcv & CV & _)".
      { set_solver. }
      subst. simpl_map. simpl.
      iExists 0. iExists ∅. iFrame. iPureIntro. eauto.
    - iApply simF_new.
    - iApply simF_swap.
    - iApply simF_get.
  Qed.

  Theorem ctxr : RegisterA.init_cond R ⊢ ctx_refines MI MA.
  Proof.
    iIntros "H". iApply main_adequacy. iApply sim. iApply "H".
  Qed.
End RegisterIA. End RegisterIA.
