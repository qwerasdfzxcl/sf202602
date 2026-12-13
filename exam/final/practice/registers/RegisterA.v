From CRIS.common Require Import CRIS.
From CRIS.exam_registers Require Export RegisterHdr RegisterRes.

Set Implicit Arguments.

Module RegisterA. Section RegisterA.
  Context `{!crisG Γ Σ α β τ _S _I}.
  Context (R : register_resources).

  Definition scopes := [RegisterHdr.mn].

  (* Choose a key and give the caller ownership of its initialized slot. *)
  Definition new (v : nat) : itree crisE nat :=
    k <- trigger (Choose nat);;
    trigger (Guarantee (Slot R k v));;;
    Ret k.

  (* Take the old value, require its slot, and return it with the updated slot. *)
  Definition swap (arg : nat * nat) : itree crisE nat :=
    let '(k, v) := arg in
    old <- trigger (Take nat);;
    trigger (Assume (Slot R k old));;;
    trigger (Guarantee (Slot R k v));;;
    Ret old.

  (* Take a value, require its slot, and return the same value and slot. *)
  Definition get (k : nat) : itree crisE nat :=
    v <- trigger (Take nat);;
    trigger (Assume (Slot R k v));;;
    trigger (Guarantee (Slot R k v));;;
    Ret v.

  Definition fnsems : fnsemmap :=
    {[fid RegisterHdr.new # (msk_scp scopes msk_true, (None, cfunU RegisterHdr.new new));
      fid RegisterHdr.swap # (msk_scp scopes msk_true, (None, cfunU RegisterHdr.swap swap));
      fid RegisterHdr.get # (msk_scp scopes msk_true, (None, cfunU RegisterHdr.get get))]}.

  Program Definition smod : SMod.t := {|
    SMod.scopes := scopes;
    SMod.fnsems := fnsems;
    SMod.initial_st := ∅;
  |}.
  Solve All Obligations with mod_tac.

  Definition init_cond : iProp Σ := RegAuth R ∅.
  Definition t := SMod.to_mod ∅ smod.
End RegisterA. End RegisterA.
