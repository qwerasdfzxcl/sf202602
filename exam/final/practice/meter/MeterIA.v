From CRIS.common Require Import CRIS.
From CRIS.exam_meter Require Import MeterI MeterA.

Set Implicit Arguments.
Local Open Scope nat_scope.

Module MeterIA. Section MeterIA.
  Context `{!crisG Γ Σ α β τ _S _I}.
  Context (R : meter_resources).

  Local Notation MA := (MeterA.t R).
  Local Notation MI := MeterI.t.

  Definition Ist (_ : stateGS Σ) : iProp Σ.
  Admitted.

  Lemma simF_add :
    ⊢ ISim.sim_fun open MA MI Ist (fid MeterHdr.add).
  Admitted.

  Lemma simF_read :
    ⊢ ISim.sim_fun open MA MI Ist (fid MeterHdr.read).
  Admitted.

  Lemma sim : MeterA.init_cond R ⊢ ISim.t open MA MI Ist.
  Admitted.

  Theorem ctxr : MeterA.init_cond R ⊢ ctx_refines MI MA.
  Admitted.
End MeterIA. End MeterIA.
