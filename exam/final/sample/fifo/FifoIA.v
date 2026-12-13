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
    iDestruct "NODE" as "[SIZE [X [Y _]]]".
    mStore. mStore. mStore.
    cForceS (b, 0%Z).
    iPoseProof (queue_close R (b, 0%Z) [] 0 0) as "H". simpl.
    replace ((0 + 0%nat)%Z) with (0%Z). 2: { nia. }
    replace ((0 + 1%nat)%Z) with ((0 + 1)%Z). 2: { nia. }
    replace ((0 + 2%nat)%Z) with ((0 + 2)%Z). 2: { nia. }
    
    cForcesS. iSplitL "H SIZE X Y". iApply "H". iFrame.
    cStepsS. cStep. eauto.
  Qed.

  Lemma simF_enqueue :
    ⊢ ISim.sim_fun open MA MI Ist (fid FifoHdr.enqueue).
  Proof.
    cStartFunSim. simpl. unfold FifoA.enqueue, FifoI.enqueue.
    cStepsS. cStepsT. destruct Any.downcast; cStepsS; des_ifs.
    cStepsS. cStepsT.

    iPoseProof (queue_open with "ASM") as "[%front [%back [H1 %H2]]]".
    destruct l as [lb lo]. simpl. iDestruct "H1" as "[H1 [H2 [H3 _]]]".
    replace ((lo + 0%nat)%Z) with lo. 2: { nia. }
    replace ((lo + 1%nat)%Z) with ((lo + 1)%Z). 2: { nia. }
    replace ((lo + 2%nat)%Z) with ((lo + 2)%Z). 2: { nia. }

    mLoad. destruct _q. 
    - simpl. cStepsT. mStore. mStore. cForcesS.
      iSplitL "H1 H2 H3". 
      iPoseProof (queue_close R (lb, lo) [z] z back) as "H4". simpl.
      replace ((lo + 0%nat)%Z) with lo. 2: { nia. }
      replace ((lo + 1%nat)%Z) with ((lo + 1)%Z). 2: { nia. }
      replace ((lo + 2%nat)%Z) with ((lo + 2)%Z). 2: { nia. }
      iApply "H4". iFrame. eauto. cStepsS. cStep. eauto.
    - destruct _q.
      + simpl. cStepsT. mStore. mStore. cForcesS.
        simpl in H2. rewrite H2.
        iSplitL "H1 H2 H3".
        iPoseProof (queue_close R (lb, lo) [z0; z] z0 z) as "H4". simpl.
        replace ((lo + 0%nat)%Z) with lo. 2: { nia. }
        replace ((lo + 1%nat)%Z) with ((lo + 1)%Z). 2: { nia. }
        replace ((lo + 2%nat)%Z) with ((lo + 2)%Z). 2: { nia. }
        iApply "H4". iFrame. eauto. cStepsS. cStep. eauto.
      + destruct _q.
        * simpl. cStepsT. cStepsS. cStep. eauto.
        * cStepsS. inversion _q0.
  Qed.

  Lemma simF_dequeue :
    ⊢ ISim.sim_fun open MA MI Ist (fid FifoHdr.dequeue).
  Proof.
    cStartFunSim. simpl. unfold FifoA.dequeue, FifoI.dequeue.
    cStepsS. cStepsT. destruct Any.downcast; cStepsS; des_ifs.

    - destruct l as [lb lo].
      iPoseProof (queue_open R with "ASM") as "[%front [%back [H1 %H2]]]". simpl.
      iDestruct "H1" as "[H1 [H2 [H3 _]]]".
      replace ((lo + 0%nat)%Z) with lo. 2: { nia. }
      replace ((lo + 1%nat)%Z) with ((lo + 1)%Z). 2: { nia. }
      replace ((lo + 2%nat)%Z) with ((lo + 2)%Z). 2: { nia. }
      cStepsT. mLoad. cStep. eauto.

    - destruct l as [lb lo].
      iPoseProof (queue_open R with "ASM") as "[%front [%back [H1 %H2]]]". simpl.
      iDestruct "H1" as "[H1 [H2 [H3 _]]]".
      replace ((lo + 0%nat)%Z) with lo. 2: { nia. }
      replace ((lo + 1%nat)%Z) with ((lo + 1)%Z). 2: { nia. }
      replace ((lo + 2%nat)%Z) with ((lo + 2)%Z). 2: { nia. }
      cStepsT. mLoad. mLoad. mStore.
      cForcesS. iSplitL "H1 H2 H3".
      iPoseProof (queue_close R (lb, lo) [] front back) as "H4". simpl.
      replace ((lo + 0%nat)%Z) with lo. 2: { nia. }
      replace ((lo + 1%nat)%Z) with ((lo + 1)%Z). 2: { nia. }
      replace ((lo + 2%nat)%Z) with ((lo + 2)%Z). 2: { nia. }
      iApply "H4". iFrame. cStepsS. simpl in H2. rewrite H2. cStep. eauto.
    
    - destruct l as [lb lo].
      iPoseProof (queue_open R with "ASM") as "[%front [%back [H1 %H2]]]". simpl.
      iDestruct "H1" as "[H1 [H2 [H3 _]]]".
      replace ((lo + 0%nat)%Z) with lo. 2: { nia. }
      replace ((lo + 1%nat)%Z) with ((lo + 1)%Z). 2: { nia. }
      replace ((lo + 2%nat)%Z) with ((lo + 2)%Z). 2: { nia. }
      cStepsT. mLoad. mLoad. mLoad. mStore. mStore.
      cForcesS. iSplitL "H1 H2 H3".
      iPoseProof (queue_close R (lb, lo) [back] back back) as "H4". simpl.
      replace ((lo + 0%nat)%Z) with lo. 2: { nia. }
      replace ((lo + 1%nat)%Z) with ((lo + 1)%Z). 2: { nia. }
      replace ((lo + 2%nat)%Z) with ((lo + 2)%Z). 2: { nia. }
      simpl in H2. destruct H2 as [H2 H2']. rewrite H2'.
      iApply "H4". iFrame. eauto. cStepsS. 
      simpl in H2. destruct H2 as [H2 H2']. rewrite H2.
      cStep. eauto.
    
    - cStepsS. inversion _q.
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
