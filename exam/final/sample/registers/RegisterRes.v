From CRIS.common Require Import CRIS.
From CRIS.exam_lib Require Import ExamRes.

Set Implicit Arguments.

Section Interface.
  Context `{!crisG Γ Σ α β τ _S _I}.

  Record register_resources := {
    RegAuth : gmap nat nat -> iProp Σ;
    Slot : nat -> nat -> iProp Σ;
    slot_lookup : ∀ m k v, RegAuth m -∗ Slot k v -∗ ⌜m !! k = Some v⌝;
    slot_insert : ∀ m k v, m !! k = None →
      RegAuth m ==∗ RegAuth (<[k:=v]> m) ∗ Slot k v;
    slot_update : ∀ m k old v,
      RegAuth m -∗ Slot k old ==∗ RegAuth (<[k:=v]> m) ∗ Slot k v;
  }.
End Interface.

Section Implementation.
  Context `{!crisG Γ Σ α β τ _S _I, !examG Σ}.

  (* Use [ghost_map] to implement whole-map authority and an owned slot. *)
  Definition reg_auth_own (γ : gname) (m : gmap nat nat) : iProp Σ :=
    ghost_map_auth γ (DfracOwn 1) m.

  Definition slot_own (γ : gname) (k v : nat) : iProp Σ :=
    k ↪[γ] v.

  Lemma slot_own_lookup γ m k v :
    reg_auth_own γ m -∗ slot_own γ k v -∗ ⌜m !! k = Some v⌝.
  Proof.
    iIntros "H1 H2". 
    iPoseProof (ghost_map_lookup with "H1 H2") as "H3".
    iFrame.
  Qed.

  Lemma slot_own_insert γ m k v :
    m !! k = None →
    reg_auth_own γ m ==∗ reg_auth_own γ (<[k:=v]> m) ∗ slot_own γ k v.
  Proof.
    intros H1.
    iIntros "H2".
    iMod (ghost_map_insert k v H1 with "H2") as "H3".
    iModIntro.
    iDestruct "H3" as "[H3 H4]".
    iFrame.
  Qed.

  Lemma slot_own_update γ m k old v :
    reg_auth_own γ m -∗ slot_own γ k old ==∗
      reg_auth_own γ (<[k:=v]> m) ∗ slot_own γ k v.
  Proof.
    iIntros "H1 H2".
    unfold reg_auth_own, slot_own.
    iMod (ghost_map_update with "H1 H2") as "H3".
    iModIntro. iFrame.
  Qed.

  Definition register_instance (γ : gname) : register_resources := {|
    RegAuth := reg_auth_own γ;
    Slot := slot_own γ;
    slot_lookup := slot_own_lookup γ;
    slot_insert := slot_own_insert γ;
    slot_update := slot_own_update γ;
  |}.

  Lemma register_resources_alloc :
    ⊢ o=> ∃ R : register_resources, RegAuth R ∅.
  Proof.
    iMod (ghost_map_alloc_empty) as "[%γ H]".
    iModIntro. iExists (register_instance γ).
    iApply "H".
  Qed.
End Implementation.
