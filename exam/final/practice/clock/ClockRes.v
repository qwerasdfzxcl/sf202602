From CRIS.common Require Import CRIS.
From CRIS.exam_lib Require Import ExamRes.
From stdpp Require Import sorting.

Set Implicit Arguments.
Local Open Scope nat_scope.

Section Interface.
  Context `{!crisG Γ Σ α β τ _S _I}.

  Record clock_resources := {
    Time : nat -> iProp Σ;
    TimeAuth : nat -> iProp Σ;
    time_persistent : ∀ t, Persistent (Time t);
    time_valid : ∀ old cur, TimeAuth cur -∗ Time old -∗ ⌜old <= cur⌝;
    time_snapshot : ∀ t, TimeAuth t ⊢ TimeAuth t ∗ Time t;
    time_tick : ∀ t, TimeAuth t ==∗ TimeAuth (S t);
  }.
End Interface.

Global Existing Instance time_persistent.

Section Implementation.
  Context `{!crisG Γ Σ α β τ _S _I, !examG Σ}.

  (* Exercise: define the predicates using the supplied resource environment.
     Keep the context and theorem signatures unchanged; add no hypotheses. *)
  Definition time_own (γ : gname) (t : nat) : iProp Σ :=
    (∃ l, γ ↪◯ML l ∗ ⌜length l = t⌝)%I.

  Definition time_auth_own (γ : gname) (t : nat) : iProp Σ :=
    (∃ l, γ ↪●ML l ∗ ⌜length l = t⌝)%I.

  Global Instance time_own_persistent γ t : Persistent (time_own γ t).
  Proof.
    apply _.
  Qed.

  Lemma time_own_valid γ old cur :
    time_auth_own γ cur -∗ time_own γ old -∗ ⌜old <= cur⌝.
  Proof.
    iIntros "[%l1 [AUTH %H1]] [%l2 [TIME %H2]]".
    iPoseProof (mono_list_auth_lb_own_valid with "AUTH TIME") as "[_ %H3]".
    apply prefix_length in H3.
    iPureIntro. nia.
  Qed.

  Lemma time_own_snapshot γ t :
    time_auth_own γ t ⊢ time_auth_own γ t ∗ time_own γ t.
  Proof.
    iIntros "H". iSplit. iFrame.
    iDestruct "H" as "[%l [AUTH %H]]".
    iPoseProof (mono_list_lb_own_get with "AUTH") as "TIME".
    iFrame. eauto.
  Qed.

  Lemma time_auth_own_tick γ t :
    time_auth_own γ t ==∗ time_auth_own γ (S t).
  Proof.
    iIntros "[%l [AUTH %H1]]".
    iMod (mono_list_auth_own_update_app [0] with "AUTH") as "[H2 H3]".
    iModIntro. iFrame. iPureIntro.
    rewrite length_app. simpl. nia.
  Qed.

  (* Provided: package the predicates and their proved laws. *)
  Definition clock_instance (γ : gname) : clock_resources := {|
    Time := time_own γ;
    TimeAuth := time_auth_own γ;
    time_persistent := time_own_persistent γ;
    time_valid := time_own_valid γ;
    time_snapshot := time_own_snapshot γ;
    time_tick := time_auth_own_tick γ;
  |}.

  Lemma clock_resources_alloc :
    ⊢ o=> ∃ R : clock_resources, TimeAuth R 0 ∗ Time R 0.
  Proof.
    iMod (mono_list_own_alloc []) as "[%γ [H1 H2]]".
    iModIntro. iExists (clock_instance γ). iFrame. eauto.
  Qed.
End Implementation.

Module Alternative.
Section Implementation.
  Context `{!crisG Γ Σ α β τ _S _I, !examG Σ}.

  (* Define a second resource representation and prove the same clock laws. *)
  Definition time_own (γ : gname) (t : nat) : iProp Σ :=
    (∃ l, γ ↪◯ML l ∗ ⌜last l = Some t⌝)%I.

  Definition time_auth_own (γ : gname) (t : nat) : iProp Σ :=
    (∃ l, γ ↪●ML l ∗ ⌜StronglySorted Nat.le l ∧ last l = Some t⌝)%I.

  #[export] Instance time_own_persistent γ t : Persistent (time_own γ t).
  Proof.
    apply _.
  Qed.

  Lemma time_own_valid γ old cur :
    time_auth_own γ cur -∗ time_own γ old -∗ ⌜old <= cur⌝.
  Proof.
    iIntros "[%l1 [AUTH [%H1 %H2]]] [%l2 [TIME %H3]]".
    iPoseProof (mono_list_auth_lb_own_valid with "AUTH TIME") as "[_ %H4]".
    iPureIntro.

    apply last_Some_elem_of in H3.
    pose proof (elem_of_prefix l2 l1 old H3 H4) as H5.
    apply last_Some in H2. destruct H2 as [l' H2]. rewrite H2 in H5, H1.
    apply elem_of_app in H5. destruct H5.
    apply StronglySorted_app in H1. destruct H1. apply (H0 _ cur) in H. eauto.
    apply elem_of_list_singleton. reflexivity.
    apply elem_of_list_singleton in H. nia.
  Qed.

  Lemma time_own_snapshot γ t :
    time_auth_own γ t ⊢ time_auth_own γ t ∗ time_own γ t.
  Proof.
    iIntros "[%l1 [AUTH [%H1 %H2]]]". iSplit. iFrame. eauto.
    iPoseProof (mono_list_lb_own_get with "AUTH") as "TIME".
    iFrame. eauto.
  Qed.

  Lemma time_auth_own_tick γ t :
    time_auth_own γ t ==∗ time_auth_own γ (S t).
  Proof.
    iIntros "[%l1 [AUTH [%H1 %H2]]]".
    iMod (mono_list_auth_own_update_app [S t] with "AUTH") as "[AUTH _]".
    iModIntro. iFrame. iPureIntro. split.
    apply StronglySorted_app. split. intros x1 x2 H3 H4.
    apply last_Some in H2. destruct H2 as [l' H2]. rewrite H2 in H3, H1.
    apply elem_of_app in H3. destruct H3.
    apply StronglySorted_app in H1. destruct H1. destruct H1.
    specialize H0 with x1 t. apply H0 in H. apply elem_of_list_singleton in H4. nia.
    apply elem_of_list_singleton. nia.
    apply elem_of_list_singleton in H, H4. nia. split. apply H1.
    apply StronglySorted_cons. split. eauto. apply SSorted_nil.
    rewrite last_snoc. reflexivity.
  Qed.

  Definition clock_instance (γ : gname) : clock_resources := {|
    Time := time_own γ;
    TimeAuth := time_auth_own γ;
    time_persistent := time_own_persistent γ;
    time_valid := time_own_valid γ;
    time_snapshot := time_own_snapshot γ;
    time_tick := time_auth_own_tick γ;
  |}.

  Lemma clock_resources_alloc :
    ⊢ o=> ∃ R : clock_resources, TimeAuth R 0 ∗ Time R 0.
  Proof.
    iMod (mono_list_own_alloc [0]) as "[%γ [AUTH TIME]]".
    iModIntro. iExists (clock_instance γ). iSplitL "AUTH".
    iFrame. iPureIntro. split.
    apply StronglySorted_cons. split. eauto. apply SSorted_nil. eauto.
    iFrame. iPureIntro. eauto.
  Qed.
End Implementation.
End Alternative.
