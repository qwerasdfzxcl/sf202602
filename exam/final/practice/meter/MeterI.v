From CRIS.common Require Import CRIS.
From CRIS.exam_meter Require Import MeterHdr.

Module MeterI. Section MeterI.
  Context `{!crisG Γ Σ α β τ _S _I}.

  Definition scopes := [MeterHdr.mn].
  Definition v_total := MeterHdr.mn ↯ "total".

  Definition add (delta : nat) : itree crisE () :=
    'n : nat <- cgetU v_total;;
    cput v_total (n + delta)%nat;;;
    Ret tt.

  Definition read (_ : ()) : itree crisE nat :=
    'n : nat <- cgetU v_total;;
    Ret n.

  Definition fnsems : fnsemmap :=
    {[fid MeterHdr.add # (msk_real (msk_scp scopes msk_true), (None, cfunU MeterHdr.add add));
      fid MeterHdr.read # (msk_real (msk_scp scopes msk_true), (None, cfunU MeterHdr.read read))]}.

  Program Definition smod : SMod.t := {|
    SMod.scopes := scopes;
    SMod.fnsems := fnsems;
    SMod.initial_st := {[v_total # (0%nat)↑]};
  |}.
  Solve All Obligations with mod_tac.

  Definition t := SMod.to_mod ∅ smod.
End MeterI. End MeterI.
