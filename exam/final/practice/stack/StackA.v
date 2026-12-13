From CRIS.common Require Import CRIS.
From CRIS.exam_stack Require Export StackHdr StackRes.

Set Implicit Arguments.

Module StackA. Section StackA.
  Context `{!crisG Γ Σ α β τ _S _I, !memGS}.
  Context (R : stack_resources).

  Definition scopes : list string := [].

  Definition new (_ : ()) : itree crisE StackHdr.loc :=
    head <- trigger (Choose StackHdr.loc);;
    trigger (Guarantee (Stack R head []));;;
    Ret head.

  Definition push (arg : StackHdr.loc * Z) : itree crisE () :=
    let (head, val) := arg in
    l <- trigger (Take (list Z));;
    trigger (Assume (Stack R head l));;;
    trigger (Guarantee (Stack R head (val :: l)));;;
    Ret tt.

  Definition pop (head : StackHdr.loc) : itree crisE (option Z) :=
    l <- trigger (Take (list Z));;
    trigger (Assume (Stack R head l));;;
    match l with
    | [] => 
      trigger (Guarantee (Stack R head []));;;
      Ret None
    | h :: t =>
      trigger (Guarantee (Stack R head t));;;
      Ret (Some h)
    end.

  Definition fnsems : fnsemmap :=
    {[fid StackHdr.new # (msk_scp scopes msk_true, (None, cfunU StackHdr.new new));
      fid StackHdr.push # (msk_scp scopes msk_true, (None, cfunU StackHdr.push push));
      fid StackHdr.pop # (msk_scp scopes msk_true, (None, cfunU StackHdr.pop pop))]}.

  Program Definition smod : SMod.t := {|
    SMod.scopes := scopes;
    SMod.fnsems := fnsems;
    SMod.initial_st := ∅;
  |}.
  Solve All Obligations with mod_tac.

  Definition init_cond : iProp Σ := emp.
  Definition t := SMod.to_mod ∅ smod.
End StackA. End StackA.
