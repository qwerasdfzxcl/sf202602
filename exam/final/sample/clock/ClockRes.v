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
    ∃ history : list nat,
      (γ ↪◯ML history) ∗ (⌜last history = Some t⌝).

  Definition time_auth_own (γ : gname) (t : nat) : iProp Σ :=
    ∃ history : list nat,
      (γ ↪●ML history) ∗ (⌜(Sorted Nat.le history) ∧ (last history = Some t)⌝).

  Global Instance time_own_persistent γ t : Persistent (time_own γ t).
    Proof. apply _. 
  Qed.

  Lemma time_own_valid γ old cur :
    time_auth_own γ cur -∗ time_own γ old -∗ ⌜old <= cur⌝.
  Proof.
    iIntros "CUR OLD".
    iDestruct "CUR" as (cur_list) "[AUTH [%Hsorted %Hcur]]".
    iDestruct "OLD" as (old_list) "[TIME %Hold]".
    iPoseProof (mono_list_auth_lb_own_valid with "AUTH TIME") as "[%Hd %Hprefix]".

    assert (old <= cur). {
      apply last_Some_elem_of in Hold.
      pose proof (elem_of_prefix old_list cur_list old Hold Hprefix) as Hin.
      apply last_Some in Hcur as [l]. rewrite H in Hsorted.
      apply Sorted_StronglySorted in Hsorted.
      apply StronglySorted_app in Hsorted.
      rewrite H in Hin.
      apply elem_of_app in Hin.
      destruct Hin.
      destruct Hsorted. apply H1. eauto. 
      apply elem_of_list_singleton. eauto.
      apply elem_of_list_singleton in H0. rewrite H0. eauto.
      apply _.
    }
    iPureIntro. eauto.
  Qed.

  Lemma time_own_snapshot γ t :
    time_auth_own γ t ⊢ time_auth_own γ t ∗ time_own γ t.
  Proof.
    iIntros "H". iSplit. iApply "H".
    iDestruct "H" as (cur_list) "[AUTH [%H1 %H2]]".
    iExists cur_list. iSplit. iApply (mono_list_lb_own_get with "AUTH").
    iPureIntro. eauto.
  Qed.

  Lemma time_auth_own_tick γ t :
    time_auth_own γ t ==∗ time_auth_own γ (S t).
  Proof.
    iIntros "H".
    iDestruct "H" as (cur_list) "[AUTH [%H1 %H2]]".
    iMod (mono_list_auth_own_update_app [S t] with "AUTH") as "[H _]".
    iModIntro. iExists (cur_list ++ [S t]). iSplit. iApply "H".
    iPureIntro. split.
    - apply Sorted_snoc. eauto.
      pose proof (Nat.le_succ_diag_r t) as H3.
      apply last_Some in H2 as [l' H2].
      rewrite H2. apply TlRel_cons. apply H3.
    - rewrite last_app. eauto.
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
    iMod (mono_list_own_alloc [0]) as (γ) "[AUTH TIME]".
    iExists (clock_instance γ).
    iModIntro. iSplit. 
    - iFrame. iPureIntro. eauto.
    - iFrame. iPureIntro. eauto.
  Qed.
End Implementation.

Module Alternative.
Section Implementation.
  Context `{!crisG Γ Σ α β τ _S _I, !examG Σ}.

  (* Define a second resource representation and prove the same clock laws. *)
  Definition time_own (γ : gname) (t : nat) : iProp Σ :=
    ∃ history : list nat,
      (γ ↪◯ML history) ∗ (⌜length history = t⌝).

  Definition time_auth_own (γ : gname) (t : nat) : iProp Σ :=
    ∃ history : list nat,
      (γ ↪●ML history) ∗ (⌜length history = t⌝).

  #[export] Instance time_own_persistent γ t : Persistent (time_own γ t).
  Proof.
    apply _.
  Qed.

  Lemma time_own_valid γ old cur :
    time_auth_own γ cur -∗ time_own γ old -∗ ⌜old <= cur⌝.
  Proof.
    iIntros "[%cl [P1 %Q1]] [%ol [P2 %Q2]]".
    iPoseProof (mono_list_auth_lb_own_valid with "P1 P2") as "[_ %H]".
    iPureIntro. rewrite <- Q1, <- Q2. apply prefix_length, H.
  Qed.

  Lemma time_own_snapshot γ t :
    time_auth_own γ t ⊢ time_auth_own γ t ∗ time_own γ t.
  Proof.
    iIntros "[%l [P %Q]]". iSplit. iFrame. iPureIntro. eauto.
    iExists l. iSplit. iApply mono_list_lb_own_get. iFrame.
    iPureIntro. apply Q.
  Qed.

  Lemma time_auth_own_tick γ t :
    time_auth_own γ t ==∗ time_auth_own γ (S t).
  Proof.
    iIntros "[%l [P %Q]]".

    iMod (mono_list_auth_own_update_app [0] with "P") as "[X _]".
    iModIntro. iExists (l ++ [0]). iFrame. iPureIntro.
    rewrite length_app. simpl. rewrite Q. nia.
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
    iMod (mono_list_own_alloc []) as "[%γ [X Y]]".
    iModIntro. iExists (clock_instance γ). iSplitL "X".
    - iFrame. iPureIntro. eauto.
    - iFrame. iPureIntro. eauto.
  Qed.
End Implementation.
End Alternative.
