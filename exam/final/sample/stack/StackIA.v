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
    cStartFunSim. simpl. unfold StackA.new. unfold StackI.new.
    cStepsS. cStepsT. destruct Any.downcast; cStepsS; des_ifs.
    cStepsT.

    mAllocT as (b) "NODE". iDestruct "NODE" as "[X _]".
    mStore. cForceS (b, 0%Z). cForcesS. iSplitL "X".
    - iExists (Vint 0). iSplitL "X". iApply "X". 
      iApply nodes_nil. iPureIntro. eauto.
    - cStepsS. cStep. iSplit. eauto. iApply "IST".
  Qed.

  Lemma simF_push :
    ⊢ ISim.sim_fun open MA MI Ist (fid StackHdr.push).
  Proof.
    cStartFunSim. simpl. unfold StackA.push, StackI.push.
    cStepsS. cStepsT. destruct Any.downcast; cStepsS; des_ifs.
    cStepsT.

    rename _q into st. destruct p as [head val].
    simpl. cStepsT.
    iEval (rewrite stack_unfold) in "ASM".
    iDestruct "ASM" as "[%p [H1 H2]]". destruct head as [hb ho].
    
    mLoad. 
    mAllocT as (b) "NODE". simpl.
    iDestruct "NODE" as "[VALUE [NEXT _]]".
    mStore. mStore. mStore.
    
    cForcesS. iSplitL "H1 H2 VALUE NEXT".
    - iExists (Vptr (b, 0%Z)). iSplitL "H1". iFrame.
      iApply (nodes_cons R (b, 0%Z) p). iSplitL "VALUE NEXT".
      iFrame. eauto. iFrame.
    - cStepsS. cStep. iSplit. eauto. iFrame.
  Qed.

  Lemma simF_pop :
    ⊢ ISim.sim_fun open MA MI Ist (fid StackHdr.pop).
  Proof.
    cStartFunSim. simpl. unfold StackA.pop, StackI.pop.
    cStepsS. cStepsT. destruct Any.downcast; cStepsS; des_ifs.
    cStepsT. 
    
    - cStepsS. iEval (rewrite stack_unfold) in "ASM".
      iDestruct "ASM" as "[%p [H1 H2]]".
      destruct l as [hb ho].
      iPoseProof (nodes_nil_inv R p with "H2") as "H2".
      iDestruct "H2" as "%H2".
      mLoad. rewrite H2. simpl. cStepsT.
      cForcesS. 
      iSplitL "H1". iFrame. iApply nodes_nil. eauto.
      cStepsS. cStep. iSplit. eauto. iApply "IST".
    
    - cStepsS. iEval (rewrite stack_unfold) in "ASM".
      iDestruct "ASM" as "[%p [H1 H2]]".
      destruct l as [hb ho].
      cStepsT. mLoad.
      iPoseProof (nodes_cons_inv R p z l0 with "H2") as "H2".
      iDestruct "H2" as "[%l2 [%next [%H2 [H3 H4]]]]".
      rewrite H2. simpl. cStepsT. destruct l2 as [lb lo].
      iDestruct "H3" as "[VALUE [NEXT _]]".
      replace (lo + 0%nat)%Z with lo. 2: nia.
      replace (lo + 1%nat)%Z with (lo + 1)%Z. 2: nia.
      mLoad. mLoad. mStore.
      cForcesS. iSplitL "H1 H4".
      iExists next. iSplitR "H4". iFrame. iFrame.
      cStepsS. cStep. iSplit. eauto. iApply "IST".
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
    iApply ctxr.
  Qed.
End Concrete.
End StackIA.
