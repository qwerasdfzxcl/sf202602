From CRIS.common Require Import CRIS.
From CRIS.exam_registers Require Import RegisterHdr ClientHdr.

Module ClientI. Section ClientI.
  Context `{!crisG Γ Σ α β τ _S _I}.

  Definition scopes : list string := [].

  Definition main (_ : ()) : itree crisE () :=
    first <- ccallU RegisterHdr.new 7%nat;;
    second <- ccallU RegisterHdr.new 11%nat;;
    old <- ccallU RegisterHdr.swap (first, 23%nat);;
    other <- ccallU RegisterHdr.get second;;
    if (Nat.eqb old 7 && Nat.eqb other 11)%bool then Ret tt else triggerUB.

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
