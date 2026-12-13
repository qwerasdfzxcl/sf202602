From CRIS.common Require Import CRIS.
From CRIS.exam_registers Require Import RegisterA ClientHdr ClientI ClientA.

Set Implicit Arguments.

Module ClientIA. Section ClientIA.
  Context `{!crisG Γ Σ α β τ _S _I}.
  Context (R : register_resources).

  Local Notation MA := ClientA.t.
  Local Notation MI := (ClientI.t ★ RegisterA.t R).

  Definition Ist (_ : stateGS Σ) : iProp Σ.
  Admitted.

  Lemma simF_main :
    ⊢ ISim.sim_fun open MA MI Ist (fid ClientHdr.main).
  Admitted.

  Lemma sim : ClientA.init_cond ⊢ ISim.t open MA MI Ist.
  Admitted.

  Theorem ctxr : ClientA.init_cond ⊢ ctx_refines MI MA.
  Admitted.
End ClientIA. End ClientIA.
