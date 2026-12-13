From CRIS.common Require Import CRIS.
From CRIS.exam_lib Require Import ExamRes.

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
