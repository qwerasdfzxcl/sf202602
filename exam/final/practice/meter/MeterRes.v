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
    (∃ l, γ ↪◯ML l ∗ ⌜length l = n⌝)%I.

  Definition meter_auth_own (γ : gname) (n : nat) : iProp Σ :=
    (∃ l, γ ↪●ML l ∗ ⌜length l = n⌝)%I.

  Global Instance reading_own_persistent γ n : Persistent (reading_own γ n).
  Proof.
    apply _.
  Qed.

  Lemma reading_own_valid γ old cur :
    meter_auth_own γ cur -∗ reading_own γ old -∗ ⌜old <= cur⌝.
  Proof.
    iIntros "[%l1 [AUTH %H1]] [%l2 [READ %H2]]".
    iPoseProof (mono_list_auth_lb_own_valid with "AUTH READ") as "[_ %H3]".
    iPureIntro.
    rewrite <- H1, <- H2.
    apply prefix_length, H3.
  Qed.

  Lemma reading_own_snapshot γ n :
    meter_auth_own γ n ⊢ meter_auth_own γ n ∗ reading_own γ n.
  Proof.
    iIntros "[%l1 [AUTH %H1]]".
    iSplit. iFrame. eauto.
    iPoseProof (mono_list_lb_own_get with "AUTH") as "TIME".
    iFrame. eauto.
  Qed.

  Lemma meter_auth_own_add γ n delta :
    meter_auth_own γ n ==∗ meter_auth_own γ (n + delta).
  Proof.
    iIntros "[%l1 [AUTH %H1]]".
    iMod (mono_list_auth_own_update_app (replicate delta 0) with "AUTH") as "[AUTH _]".
    iModIntro. iFrame. iPureIntro.
    rewrite length_app. rewrite length_replicate. nia.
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
    iMod (mono_list_own_alloc []) as "[%γ [AUTH TIME]]".
    iModIntro. iExists (meter_instance γ). iFrame. eauto.
  Qed.
End Implementation.

Module Alternative.
Section Implementation.
  Context `{!crisG Γ Σ α β τ _S _I, !examG Σ}.

  (* Use a nondecreasing mono_list of meter totals. Include delta = 0. *)
  Definition reading_own (γ : gname) (n : nat) : iProp Σ :=
    (∃ l, γ ↪◯ML l ∗ ⌜last l = Some n⌝)%I.

  Definition meter_auth_own (γ : gname) (n : nat) : iProp Σ :=
    (∃ l, γ ↪●ML l ∗ ⌜Sorted Nat.le l ∧ last l = Some n⌝)%I.

  #[export] Instance reading_own_persistent γ n : Persistent (reading_own γ n).
  Proof.
    apply _.
  Qed.

  Lemma reading_own_valid γ old cur :
    meter_auth_own γ cur -∗ reading_own γ old -∗ ⌜old <= cur⌝.
  Proof.
    iIntros "[%l1 [AUTH [%H1 %H2]]] [%l2 [READ %H3]]".
    iPoseProof (mono_list_auth_lb_own_valid with "AUTH READ") as "[_ %H4]".
    iPureIntro.

    apply Sorted_StronglySorted in H1. 2: { apply _. }
    apply last_Some_elem_of in H3.
    apply last_Some in H2. destruct H2 as [l' H2].
    pose proof (elem_of_prefix l2 l1 old H3 H4) as H5.
    rewrite H2 in H5, H1.
    apply elem_of_app in H5. destruct H5.
    
    - apply StronglySorted_app in H1. destruct H1.
      apply H0. apply H. 
      apply elem_of_list_singleton. reflexivity.
    - apply elem_of_list_singleton in H. nia.
  Qed.

  Lemma reading_own_snapshot γ n :
    meter_auth_own γ n ⊢ meter_auth_own γ n ∗ reading_own γ n.
  Proof.
    iIntros "[%l1 [AUTH [%H1 %H2]]]".
    iSplit. iFrame. eauto.
    iPoseProof (mono_list_lb_own_get with "AUTH") as "TIME".
    iFrame. eauto.
  Qed.

  Lemma meter_auth_own_add γ n delta :
    meter_auth_own γ n ==∗ meter_auth_own γ (n + delta).
  Proof.
    iIntros "[%l1 [AUTH [%H1 %H2]]]".
    iMod (mono_list_auth_own_update_app [n + delta] with "AUTH") as "[AUTH _]".
    iModIntro. iFrame. iPureIntro. split.
    
    - apply Sorted_snoc. apply H1.
      apply last_Some in H2. destruct H2 as [l' H2].
      rewrite H2. apply TlRel_cons. nia.
    - apply last_snoc.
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
    iMod (mono_list_own_alloc [0]) as "[%γ [AUTH TIME]]".
    iModIntro. iExists (meter_instance γ). iFrame. eauto.
  Qed.
End Implementation.
End Alternative.
