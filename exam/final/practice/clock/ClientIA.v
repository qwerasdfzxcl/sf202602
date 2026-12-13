From CRIS.common Require Import CRIS.
From CRIS.exam_clock Require Import ClockA ClientHdr ClientI ClientA.

Set Implicit Arguments.
Local Open Scope nat_scope.

Module ClientIA. Section ClientIA.
  Context `{!crisG Γ Σ α β τ _S _I}.
  Context (R : clock_resources).

  Local Notation MA := ClientA.t.
  Local Notation MI := (ClientI.t ★ ClockA.t R).

  Definition Ist (_ : stateGS Σ) : iProp Σ :=
    (∃ t, Time R t)%I.

  Lemma simF_main :
    ⊢ ISim.sim_fun open MA MI Ist (fid ClientHdr.main).
  Proof.
    cStartFunSim. simpl. unfold ClientA.main, ClientI.main.
    cStepsS. cStepsT. destruct Any.downcast; cStepsS; des_ifs.
    cStepsT.

    cInlineT. cStepsT.
    iDestruct "IST" as "[%t TIME]".
    cForceT t. cForcesT. iFrame.
    cStepsT. iDestruct "GRT" as "[TIME %H1]".
    rename _q into t1.

    cInlineT. cStepsT.
    cForceT t1. cForcesT. iFrame.
    cStepsT. iDestruct "GRT" as "[TIME %H2]".
    rename _q into t2.

    cInlineT. cStepsT.
    cForceT t2. cForcesT. iFrame.
    cStepsT. iDestruct "GRT" as "[TIME %H3]".
    rename _q into t3.

    pose proof (Nat.le_trans (S t1) t2 t3 H2 H3) as H4.
    destruct t3. inversion H4.

    apply leb_correct in H4. simpl in H4. rewrite H4.
    cStepsT. cStep. iSplit. eauto. iExists (S t3). iFrame.
  Qed.

  Lemma sim : ClientA.init_cond R ⊢ ISim.t open MA MI Ist.
  Proof.
    cStartModSim.
    - iExists 0. iFrame.
    - iApply simF_main.
  Qed.

  Theorem ctxr : ClientA.init_cond R ⊢ ctx_refines MI MA.
  Proof.
    iIntros "H". iApply main_adequacy. iApply sim. iApply "H".
  Qed.
End ClientIA. End ClientIA.
