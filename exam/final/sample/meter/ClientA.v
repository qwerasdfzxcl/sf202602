From CRIS.common Require Import CRIS.
From CRIS.exam_meter Require Import ClientHdr MeterRes.

Set Implicit Arguments.
Local Open Scope nat_scope.

Module ClientA. Section ClientA.
  Context `{!crisG Γ Σ α β τ _S _I}.

  Definition scopes : list string := [].
  Definition main (_ : nat) : itree crisE () := Ret tt.

  Definition fnsems : fnsemmap :=
    {[fid ClientHdr.main # (msk_scp scopes msk_true, (None, cfunU ClientHdr.main main))]}.

  Program Definition smod : SMod.t := {|
    SMod.scopes := scopes;
    SMod.fnsems := fnsems;
    SMod.initial_st := ∅;
  |}.
  Solve All Obligations with mod_tac.

  Definition init_cond (R : meter_resources) : iProp Σ := Reading R 0.
  Definition t := SMod.to_mod ∅ smod.
End ClientA. End ClientA.
