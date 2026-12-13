From CRIS.common Require Import CRIS.
From CRIS.exam_meter Require Export MeterHdr MeterRes.

Set Implicit Arguments.
Local Open Scope nat_scope.

Module MeterA. Section MeterA.
  Context `{!crisG Γ Σ α β τ _S _I}.
  Context (R : meter_resources).

  Definition scopes := [MeterHdr.mn].

  (* From Reading old, supply a reading mid with old + delta <= mid. *)
  Definition add (delta : nat) : itree crisE () :=
    old <- trigger (Take nat);;
    trigger (Assume (Reading R old));;;
    mid <- trigger (Choose nat);;
    trigger (Guarantee (Reading R mid ∗ ⌜old + delta <= mid⌝));;;
    Ret tt.

  (* From Reading old, return cur with Reading cur and old <= cur. *)
  Definition read (_ : ()) : itree crisE nat :=
    old <- trigger (Take nat);;
    trigger (Assume (Reading R old));;;
    cur <- trigger (Choose nat);;
    trigger (Guarantee (Reading R cur ∗ ⌜old <= cur⌝));;;
    Ret cur.

  Definition fnsems : fnsemmap :=
    {[fid MeterHdr.add # (msk_scp scopes msk_true, (None, cfunU MeterHdr.add add));
      fid MeterHdr.read # (msk_scp scopes msk_true, (None, cfunU MeterHdr.read read))]}.

  Program Definition smod : SMod.t := {|
    SMod.scopes := scopes;
    SMod.fnsems := fnsems;
    SMod.initial_st := ∅;
  |}.
  Solve All Obligations with mod_tac.

  Definition init_cond : iProp Σ := MeterAuth R 0.
  Definition t := SMod.to_mod ∅ smod.
End MeterA. End MeterA.
