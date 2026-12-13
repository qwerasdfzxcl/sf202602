From CRIS.common Require Import CRIS.
From CRIS.imp_system.mem Require Import MemTactics.
From CRIS.exam_stack Require Import StackI StackA.

Set Implicit Arguments.

Module StackIA. Section StackIA.
  Context `{!crisG Γ Σ α β τ _S _I, !memGS}.
  Context (R : stack_resources).

  Local Notation MA := (StackA.t R).
  Local Notation MI := (StackI.t ★ MemA.t ∅).

  Definition Ist (_ : stateGS Σ) : iProp Σ :=
    (True)%I.

  Lemma simF_new :
    ⊢ ISim.sim_fun open MA MI Ist (fid StackHdr.new).
  Proof.
    cStartFunSim. simpl. unfold StackA.new, StackI.new.
    cStepsS. cStepsT. destruct Any.downcast; cStepsS; des_ifs.
    cStepsT.

    mAllocT as (b) "NODE". simpl.
    iDestruct "NODE" as "[NODE _]".
    mStore. cForceS (b, 0%Z). cForcesS. 
    iSplitL "NODE". iFrame. iApply nodes_nil. eauto.

    cStepsS. cStep. eauto.
  Qed.

  Lemma simF_push :
    ⊢ ISim.sim_fun open MA MI Ist (fid StackHdr.push).
  Proof.
    cStartFunSim. simpl. unfold StackA.push, StackI.push.
    cStepsS. cStepsT. destruct Any.downcast; cStepsS; des_ifs.
    cStepsS. cStepsT.

    rewrite stack_unfold.
    iDestruct "ASM" as "[%p [H1 H2]]".
    destruct l as [lb lo].
    mLoad.

    mAllocT as (b) "NODE". simpl.
    iDestruct "NODE" as "[X [Y _]]".
    mStore. mStore. mStore.
    cForcesS. iSplitR "". rewrite stack_unfold. 
    iExists (Vptr (b, 0%Z)). iFrame.
    iApply nodes_cons. iFrame. eauto.

    cStepsS. cStep. eauto.
  Qed.

  Lemma simF_pop :
    ⊢ ISim.sim_fun open MA MI Ist (fid StackHdr.pop).
  Proof.
    cStartFunSim. simpl. unfold StackA.pop, StackI.pop.
    cStepsS. cStepsT. destruct Any.downcast; cStepsS; des_ifs.
    cStepsS. cStepsT. rewrite stack_unfold.

    iDestruct "ASM" as "[%p [H1 H2]]".
    destruct l as [lb lo].
    mLoad. iPoseProof (nodes_nil_inv with "H2") as "%H3". 
    rewrite H3. simpl.
    cStepsT. cForcesS. iSplitL "H1 H2". iFrame. cStep. eauto.

    iDestruct "ASM" as "[%p [H1 H2]]".
    destruct l as [lb lo].
    cStepsT. mLoad.
    iPoseProof (nodes_cons_inv with "H2") as "[%l [%next [%H2 [H3 H4]]]]".
    rewrite H2. simpl. cStepsT.
    destruct l as [lb' lo'].
    iDestruct "H3" as "[H5 [H6 _]]". simpl.
    replace ((lo' + 0%nat)%Z) with lo'. 2:{ nia. }
    replace ((lo' + 1%nat)%Z) with (lo' + 1)%Z. 2:{ nia. }
    mLoad. mLoad. mStore. cForcesS.
    iSplitR "". rewrite stack_unfold.
    iExists next. iFrame.
    cStepsS. cStep. eauto.
  Qed.

  Lemma sim : StackA.init_cond ⊢ ISim.t open MA MI Ist.
  Proof.
    cStartModSim.
    - done.
    - iApply simF_new.
    - iApply simF_push.
    - iApply simF_pop.
  Qed.

  Theorem ctxr : StackA.init_cond ⊢ ctx_refines MI MA.
  Proof. iIntros "INIT". iApply main_adequacy. by iApply sim. Qed.
End StackIA.

Section Concrete.
  Context `{!crisG Γ Σ α β τ _S _I, !memGS}.

  Corollary ctxr_linked :
    StackA.init_cond ⊢
      ctx_refines (StackI.t ★ MemA.t ∅) (StackA.t linked_resources).
  Proof.
    iIntros "H". iApply main_adequacy. iApply sim. iApply "H".
  Qed.
End Concrete.
End StackIA.
