From CRIS.common Require Import CRIS.
From CRIS.exam_registers Require Import RegisterI RegisterA.

Set Implicit Arguments.
Local Open Scope nat_scope.

Module RegisterIA. Section RegisterIA.
  Context `{!crisG Γ Σ α β τ _S _I}.
  Context (R : register_resources).

  Local Notation MA := (RegisterA.t R).
  Local Notation MI := RegisterI.t.

  (* Relate the concrete map to authority and account for freshness of [next]. *)
  Definition Ist (_ : stateGS Σ) : iProp Σ.
  Admitted.

  Lemma simF_new :
    ⊢ ISim.sim_fun open MA MI Ist (fid RegisterHdr.new).
  Admitted.

  Lemma simF_swap :
    ⊢ ISim.sim_fun open MA MI Ist (fid RegisterHdr.swap).
  Admitted.

  Lemma simF_get :
    ⊢ ISim.sim_fun open MA MI Ist (fid RegisterHdr.get).
  Admitted.

  Lemma sim : RegisterA.init_cond R ⊢ ISim.t open MA MI Ist.
  Admitted.

  Theorem ctxr : RegisterA.init_cond R ⊢ ctx_refines MI MA.
  Admitted.
End RegisterIA. End RegisterIA.
