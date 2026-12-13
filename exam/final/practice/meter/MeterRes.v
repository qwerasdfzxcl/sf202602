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
  Definition reading_own (γ : gname) (n : nat) : iProp Σ.
  Admitted.

  Definition meter_auth_own (γ : gname) (n : nat) : iProp Σ.
  Admitted.

  Global Instance reading_own_persistent γ n : Persistent (reading_own γ n).
  Admitted.

  Lemma reading_own_valid γ old cur :
    meter_auth_own γ cur -∗ reading_own γ old -∗ ⌜old <= cur⌝.
  Admitted.

  Lemma reading_own_snapshot γ n :
    meter_auth_own γ n ⊢ meter_auth_own γ n ∗ reading_own γ n.
  Admitted.

  Lemma meter_auth_own_add γ n delta :
    meter_auth_own γ n ==∗ meter_auth_own γ (n + delta).
  Admitted.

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
  Admitted.
End Implementation.

Module Alternative.
Section Implementation.
  Context `{!crisG Γ Σ α β τ _S _I, !examG Σ}.

  (* Use a nondecreasing mono_list of meter totals. Include delta = 0. *)
  Definition reading_own (γ : gname) (n : nat) : iProp Σ.
  Admitted.

  Definition meter_auth_own (γ : gname) (n : nat) : iProp Σ.
  Admitted.

  #[export] Instance reading_own_persistent γ n : Persistent (reading_own γ n).
  Admitted.

  Lemma reading_own_valid γ old cur :
    meter_auth_own γ cur -∗ reading_own γ old -∗ ⌜old <= cur⌝.
  Admitted.

  Lemma reading_own_snapshot γ n :
    meter_auth_own γ n ⊢ meter_auth_own γ n ∗ reading_own γ n.
  Admitted.

  Lemma meter_auth_own_add γ n delta :
    meter_auth_own γ n ==∗ meter_auth_own γ (n + delta).
  Admitted.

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
  Admitted.
End Implementation.
End Alternative.
