From CRIS.common Require Import CRIS.
From CRIS.exam_registers Require Import RegisterHdr.

Module RegisterI. Section RegisterI.
  Context `{!crisG Γ Σ α β τ _S _I}.

  Definition scopes := [RegisterHdr.mn].
  Definition v_registers := RegisterHdr.mn ↯ "registers".
  Definition initial : nat * gmap nat nat := (0%nat, ∅).

  Definition new (v : nat) : itree crisE nat :=
    'state : nat * gmap nat nat <- cgetU v_registers;;
    let '(next, m) := state in
    cput v_registers (S next, <[next:=v]> m);;;
    Ret next.

  Definition swap (arg : nat * nat) : itree crisE nat :=
    let '(k, v) := arg in
    'state : nat * gmap nat nat <- cgetU v_registers;;
    let '(next, m) := state in
    match m !! k with
    | Some old => cput v_registers (next, <[k:=v]> m);;; Ret old
    | None => triggerUB
    end.

  Definition get (k : nat) : itree crisE nat :=
    'state : nat * gmap nat nat <- cgetU v_registers;;
    let '(_, m) := state in
    match m !! k with
    | Some v => Ret v
    | None => triggerUB
    end.

  Definition fnsems : fnsemmap :=
    {[fid RegisterHdr.new # (msk_real (msk_scp scopes msk_true), (None, cfunU RegisterHdr.new new));
      fid RegisterHdr.swap # (msk_real (msk_scp scopes msk_true), (None, cfunU RegisterHdr.swap swap));
      fid RegisterHdr.get # (msk_real (msk_scp scopes msk_true), (None, cfunU RegisterHdr.get get))]}.

  Program Definition smod : SMod.t := {|
    SMod.scopes := scopes;
    SMod.fnsems := fnsems;
    SMod.initial_st := {[v_registers # initial↑]};
  |}.
  Solve All Obligations with mod_tac.

  Definition t := SMod.to_mod ∅ smod.
End RegisterI. End RegisterI.
