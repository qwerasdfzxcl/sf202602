From CRIS.common Require Import CRIS.
From CRIS.exam_meter Require Import MeterHdr ClientHdr.

Module ClientI. Section ClientI.
  Context `{!crisG Γ Σ α β τ _S _I}.

  Definition scopes : list string := [].

  Definition main (delta : nat) : itree crisE () :=
    old <- ccallU MeterHdr.read tt;;
    ccallU MeterHdr.add delta;;;
    new <- ccallU MeterHdr.read tt;;
    if Nat.leb (old + delta) new then Ret tt else triggerUB.

  Definition fnsems : fnsemmap :=
    {[fid ClientHdr.main # (msk_real (msk_scp scopes msk_true),
      (None, cfunU ClientHdr.main main))]}.

  Program Definition smod : SMod.t := {|
    SMod.scopes := scopes;
    SMod.fnsems := fnsems;
    SMod.initial_st := ∅;
  |}.
  Solve All Obligations with mod_tac.

  Definition t := SMod.to_mod ∅ smod.
End ClientI. End ClientI.
