From CRIS.common Require Import CRIS.
From CRIS.exam_lib Require Import ExamRes.
From stdpp Require Import sorting.

Set Implicit Arguments.
Local Open Scope nat_scope.

Section Interface.
  Context `{!crisG Γ Σ α β τ _S _I}.

  Record meter_resources := {
    Reading : nat -> iProp Σ;
    MeterAuth : nat -> iProp Σ;
    reading_persistent : ∀ n, Persistent (Reading n);
    reading_valid : ∀ old cur, MeterAuth cur -∗ Reading old -∗ ⌜old <= cur⌝;
    reading_snapshot : ∀ n, MeterAuth n ⊢ MeterAuth n ∗ Reading n;
    meter_add : ∀ n delta, MeterAuth n ==∗ MeterAuth (n + delta);
  }.
End Interface.

Global Existing Instance reading_persistent.

Section Implementation.
  Context `{!crisG Γ Σ α β τ _S _I, !examG Σ}.

  (* Fill in the two predicates and prove the laws in the supplied context. *)
  Definition reading_own (γ : gname) (n : nat) : iProp Σ :=
    ∃ l, γ ↪◯ML l ∗ ⌜length l = n⌝. 

  Definition meter_auth_own (γ : gname) (n : nat) : iProp Σ :=
    ∃ l, γ ↪●ML l ∗ ⌜length l = n⌝.

  Global Instance reading_own_persistent γ n : Persistent (reading_own γ n).
  Proof.
    apply _.
  Qed.

  Lemma reading_own_valid γ old cur :
    meter_auth_own γ cur -∗ reading_own γ old -∗ ⌜old <= cur⌝.
  Proof.
    iIntros "H1 H2".
    iDestruct "H1" as "[%cl [H1 %L1]]".
    iDestruct "H2" as "[%ol [H2 %L2]]".
    iPoseProof (mono_list_auth_lb_own_valid with "H1 H2") as "[_ %P]".
    apply prefix_length in P.
    iPureIntro. nia.
  Qed.

  Lemma reading_own_snapshot γ n :
    meter_auth_own γ n ⊢ meter_auth_own γ n ∗ reading_own γ n.
  Proof.
    iIntros "[%l [AUTH %H]]".
    iSplit. iFrame. iPureIntro. eauto.
    iPoseProof (mono_list_lb_own_get with "AUTH") as "READ".
    iFrame. iPureIntro. eauto.
  Qed.

  Lemma meter_auth_own_add γ n delta :
    meter_auth_own γ n ==∗ meter_auth_own γ (n + delta).
  Proof.
    iIntros "[%l [AUTH %H]]".
    pose proof (length_replicate delta 0) as H2.
    pose proof (length_app l (replicate delta 0)) as H3.
    rewrite H in H3. rewrite H2 in H3.
    iMod (mono_list_auth_own_update_app (replicate delta 0) with "AUTH") as "[AUTH _]".
    iModIntro. iFrame. iPureIntro. eauto.
  Qed.

  Definition meter_instance (γ : gname) : meter_resources := {|
    Reading := reading_own γ;
    MeterAuth := meter_auth_own γ;
    reading_persistent := reading_own_persistent γ;
    reading_valid := reading_own_valid γ;
    reading_snapshot := reading_own_snapshot γ;
    meter_add := meter_auth_own_add γ;
  |}.

  Lemma meter_resources_alloc :
    ⊢ o=> ∃ R : meter_resources, MeterAuth R 0 ∗ Reading R 0.
  Proof.
    iMod (mono_list_own_alloc []) as "[%γ [AUTH READ]]".
    iModIntro. iExists (meter_instance γ). iFrame. iPureIntro. simpl. nia.
  Qed.
End Implementation.

Module Alternative.
Section Implementation.
  Context `{!crisG Γ Σ α β τ _S _I, !examG Σ}.

  (* Use a nondecreasing mono_list of meter totals. Include delta = 0. *)
  Definition reading_own (γ : gname) (n : nat) : iProp Σ :=
    (∃ l, γ ↪◯ML l ∗ ⌜last l = Some n⌝)%I.

  Definition meter_auth_own (γ : gname) (n : nat) : iProp Σ :=
    (∃ l, γ ↪●ML l ∗ ⌜StronglySorted Nat.le l ∧ last l = Some n⌝)%I.

  #[export] Instance reading_own_persistent γ n : Persistent (reading_own γ n).
  Proof.
    apply _.
  Qed.

  Lemma reading_own_valid γ old cur :
    meter_auth_own γ cur -∗ reading_own γ old -∗ ⌜old <= cur⌝.
  Proof.
    iIntros "[%cur_list [AUTH [%H1 %H2]]] [%old_list [READ %H3]]".
    iPoseProof (mono_list_auth_lb_own_valid with "AUTH READ") as "[_ %H4]".
    iPureIntro.

    apply last_Some_elem_of in H3.
    pose proof (elem_of_prefix old_list cur_list old H3 H4) as H5.
    apply last_Some in H2. destruct H2 as [l' H2].
    rewrite H2 in H1. rewrite H2 in H5.
    apply elem_of_app in H5.
    destruct H5. 2: { apply elem_of_list_singleton in H. nia. }
    assert (cur ∈ [cur]). { apply elem_of_list_singleton. nia. }
    apply (StronglySorted_app_1_elem_of Nat.le l' [cur] old cur H1 H H0).
  Qed.

  Lemma reading_own_snapshot γ n :
    meter_auth_own γ n ⊢ meter_auth_own γ n ∗ reading_own γ n.
  Proof.
    iIntros "[%l [AUTH [%H1 %H2]]]". iSplit. iFrame. eauto.
    iPoseProof (mono_list_lb_own_get with "AUTH") as "READ".
    iExists l. iFrame. eauto.
  Qed.

  Lemma meter_auth_own_add γ n delta :
    meter_auth_own γ n ==∗ meter_auth_own γ (n + delta).
  Proof.
    iIntros "[%l [AUTH [%H1 %H2]]]".
    assert (StronglySorted Nat.le [n + delta]) as H3. 
    {
      apply SSorted_cons. apply SSorted_nil.
      eauto.
    }

    assert (∀ x1 x2, x1 ∈ l → x2 ∈ [n + delta] → Nat.le x1 x2) as H4.
    {
      intros x1 x2 H4 H5.
      apply elem_of_list_singleton in H5. rewrite H5.
      apply last_Some in H2. destruct H2 as [l' H2]. rewrite H2 in H4.
      apply elem_of_app in H4. destruct H4. 
      2: { apply elem_of_list_singleton in H. rewrite H. nia. }
      rewrite H2 in H1.
      assert (n ∈ [n]). { apply elem_of_list_singleton. nia. }
      pose proof (StronglySorted_app_1_elem_of Nat.le l' [n] x1 n H1 H H0) as H6.
      nia.
    }

    pose proof (StronglySorted_app_2 Nat.le l [n + delta] H4 H1 H3) as H5.
    iMod (mono_list_auth_own_update_app [n + delta] with "AUTH") as "[AUTH READ]".
    iModIntro.

    iExists (l ++ [n + delta]). iFrame. iPureIntro. split. eauto.
    rewrite (last_app_cons l [] (n + delta)).
    apply last_singleton.
  Qed.

  Definition meter_instance (γ : gname) : meter_resources := {|
    Reading := reading_own γ;
    MeterAuth := meter_auth_own γ;
    reading_persistent := reading_own_persistent γ;
    reading_valid := reading_own_valid γ;
    reading_snapshot := reading_own_snapshot γ;
    meter_add := meter_auth_own_add γ;
  |}.

  Lemma meter_resources_alloc :
    ⊢ o=> ∃ R : meter_resources, MeterAuth R 0 ∗ Reading R 0.
  Proof.
    iMod (mono_list_own_alloc [0]) as "[%γ [AUTH READ]]".
    iModIntro. iExists (meter_instance γ).
    iFrame. iPureIntro. split. split. 
    apply SSorted_cons. apply SSorted_nil. eauto. eauto. eauto.
  Qed.
End Implementation.
End Alternative.
