From CRIS.common Require Import CRIS.
From CRIS.imp_system.mem Require Import MemTactics.
From CRIS.exam_fifo Require Import FifoI FifoA.

Set Implicit Arguments.

Module FifoIA. Section FifoIA.
  Context `{!crisG Γ Σ α β τ _S _I, !memGS}.
  Context (R : fifo_resources).

  Local Notation MA := (FifoA.t R).
  Local Notation MI := (FifoI.t ★ MemA.t ∅).

  Definition Ist (_ : stateGS Σ) : iProp Σ :=
    (True)%I.

  Lemma simF_new :
    ⊢ ISim.sim_fun open MA MI Ist (fid FifoHdr.new).
  Proof.
    cStartFunSim. simpl. unfold FifoA.new, FifoI.new.
    cStepsS. cStepsT. destruct Any.downcast; cStepsS; des_ifs.
    cStepsT.

    mAllocT as (b) "NODE". simpl.
    iDestruct "NODE" as "[C0 [C1 [C2 _]]]".
    mStore. mStore. mStore.

    cForceS (b, 0%Z). cForcesS.
    iAssert (Queue R (b, 0%Z) []) with "[C0 C1 C2]" as "Q".
    { iApply (queue_close R _ [] 0 0). iFrame. done. }
    iFrame. cStepsS. cStep.

    done.
  Qed.

  Lemma simF_enqueue :
    ⊢ ISim.sim_fun open MA MI Ist (fid FifoHdr.enqueue).
  Proof.
    cStartFunSim. simpl. unfold FifoA.enqueue, FifoI.enqueue.
    cStepsS. cStepsT. destruct Any.downcast; cStepsS; des_ifs.
    cStepsS. cStepsT.

    iPoseProof (queue_open with "ASM") as "[%front [%back [Q %H1]]]".
    destruct l as [lb lo]. iDestruct "Q" as "[Q1 [Q2 [Q3 _]]]".
    unfold FifoHdr.offset. simpl.
    replace ((lo + 0%nat)%Z) with (lo). 2: { nia. }
    replace ((lo + 1%nat)%Z) with ((lo + 1)%Z). 2: { nia. }
    replace ((lo + 2%nat)%Z) with ((lo + 2)%Z). 2: { nia. }

    mLoad. destruct _q.
    {
      cStepsT. mStore. mStore. cForcesS.
      iAssert (Queue R (lb, lo) [z]) with "[Q1 Q2 Q3]" as "Q".
      { 
        iApply (queue_close R (lb, lo) [z] z back). simpl. iFrame.
        replace ((lo + 0%nat)%Z) with (lo). 2: { nia. }
        iFrame. done.
      }
      iFrame. cStepsS. cStep. done. 
    }

    destruct _q.
    {
      cStepsT. mStore. mStore. cForcesS.
      unfold fifo_contents in H1. rewrite H1.
      iAssert (Queue R (lb, lo) [z0; z]) with "[Q1 Q2 Q3]" as "Q".
      { 
        iApply (queue_close R (lb, lo) [z0; z] z0 z). simpl. iFrame.
        replace ((lo + 0%nat)%Z) with (lo). 2: { nia. }
        iFrame. done.
      }
      iFrame. cStepsS. cStep. done.
    }

    destruct _q.
    {
      cStepsT. cForcesS.
      unfold fifo_contents in H1. destruct H1 as [H1 H2].
      rewrite H1 H2.
      iAssert (Queue R (lb, lo) [z0; z1]) with "[Q1 Q2 Q3]" as "Q".
      { 
        iApply (queue_close R (lb, lo) [z0; z1] z0 z1). simpl. iFrame.
        replace ((lo + 0%nat)%Z) with (lo). 2: { nia. }
        iFrame. done.
      }
      iFrame. cStepsS. cStep. done.
    }

    cStepsS. inversion _q0.
  Qed.

  Lemma simF_dequeue :
    ⊢ ISim.sim_fun open MA MI Ist (fid FifoHdr.dequeue).
  Proof.
    cStartFunSim. simpl. unfold FifoA.enqueue, FifoI.enqueue.
    cStepsS. cStepsT. destruct Any.downcast; cStepsS; des_ifs.
    cStepsS. cStepsT.

    {
      iPoseProof (queue_open with "ASM") as "[%front [%back [Q %H1]]]".
      destruct l as [lb lo]. iDestruct "Q" as "[Q1 [Q2 [Q3 _]]]".
      replace ((lo + 0%nat)%Z) with (lo). 2: { nia. }
      replace ((lo + 1%nat)%Z) with ((lo + 1)%Z). 2: { nia. }
      replace ((lo + 2%nat)%Z) with ((lo + 2)%Z). 2: { nia. }
      mLoad. cForcesS.

      iAssert (Queue R (lb, lo) []) with "[Q1 Q2 Q3]" as "Q". 
      {
        iApply (queue_close R (lb, lo) [] front back). simpl. iFrame.
        replace ((lo + 0%nat)%Z) with (lo). 2: { nia. }
        iFrame.
      }
      iFrame. cStepsS. cStep. done.
    }

    {
      iPoseProof (queue_open with "ASM") as "[%front [%back [Q %H1]]]".
      destruct l as [lb lo]. iDestruct "Q" as "[Q1 [Q2 [Q3 _]]]".
      replace ((lo + 0%nat)%Z) with (lo). 2: { nia. }
      replace ((lo + 1%nat)%Z) with ((lo + 1)%Z). 2: { nia. }
      replace ((lo + 2%nat)%Z) with ((lo + 2)%Z). 2: { nia. }
      
      cStepsT. mLoad. mLoad. mStore. cForcesS.
      unfold fifo_contents in H1. 
      rewrite H1.
      iAssert (Queue R (lb, lo) []) with "[Q1 Q2 Q3]" as "Q". 
      {
        iApply (queue_close R (lb, lo) [] z back). simpl. iFrame.
        replace ((lo + 0%nat)%Z) with (lo). 2: { nia. }
        iFrame.
      }
      iFrame. cStepsS. cStep. done.
    }

    {
      iPoseProof (queue_open with "ASM") as "[%front [%back [Q %H1]]]".
      destruct l as [lb lo]. iDestruct "Q" as "[Q1 [Q2 [Q3 _]]]".
      replace ((lo + 0%nat)%Z) with (lo). 2: { nia. }
      replace ((lo + 1%nat)%Z) with ((lo + 1)%Z). 2: { nia. }
      replace ((lo + 2%nat)%Z) with ((lo + 2)%Z). 2: { nia. }

      cStepsT. mLoad. mLoad. mLoad. mStore. mStore. cForcesS.
      unfold fifo_contents in H1. destruct H1 as [H1 H2].
      rewrite H1 H2.
      iAssert (Queue R (lb, lo) [z0]) with "[Q1 Q2 Q3]" as "Q". 
      {
        iApply (queue_close R (lb, lo) [z0] z0 z0). simpl. iFrame.
        replace ((lo + 0%nat)%Z) with (lo). 2: { nia. }
        iFrame. done.
      }
      iFrame. cStepsS. cStep. done.
    }
    
    cStepsS. inversion _q.
  Qed.

  Lemma sim : FifoA.init_cond ⊢ ISim.t open MA MI Ist.
  Proof.
    cStartModSim.
    - done.
    - iApply simF_new.
    - iApply simF_enqueue.
    - iApply simF_dequeue.
  Qed.

  Theorem ctxr : FifoA.init_cond ⊢ ctx_refines MI MA.
  Proof.
    iIntros "H". iApply main_adequacy. iApply sim. iApply "H".
  Qed.
End FifoIA.

Section Concrete.
  Context `{!crisG Γ Σ α β τ _S _I, !memGS}.

  Corollary ctxr_fifo :
    FifoA.init_cond ⊢
      ctx_refines (FifoI.t ★ MemA.t ∅) (FifoA.t fifo_instance).
  Proof. apply ctxr. Qed.
End Concrete.
End FifoIA.
