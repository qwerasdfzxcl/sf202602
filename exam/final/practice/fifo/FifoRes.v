From CRIS.common Require Import CRIS.
From CRIS.imp_system.mem Require Export MemA.
From CRIS.exam_fifo Require Export FifoHdr.

Set Implicit Arguments.

(* The first live value is at offset 1, the second at offset 2. *)
Definition fifo_contents (xs : list Z) (front back : Z) : Prop :=
  match xs with
  | [] => True
  | [x] => front = x
  | [x; y] => front = x ∧ back = y
  | _ => False
  end.

Section FifoRes.
  Context `{!crisG Γ Σ α β τ _S _I, !memGS}.

  Record fifo_resources := {
    Queue : FifoHdr.loc -> list Z -> iProp Σ;
    queue_open : ∀ l xs, Queue l xs ⊢
      ∃ front back, l |-> [Vint (Z.of_nat (List.length xs)); Vint front; Vint back] ∗
        ⌜fifo_contents xs front back⌝;
    queue_close : ∀ l xs front back,
      l |-> [Vint (Z.of_nat (List.length xs)); Vint front; Vint back] ∗
        ⌜fifo_contents xs front back⌝ ⊢ Queue l xs;
  }.

  (* Own all three cells, including unused slots. *)
  Definition queue_own (l : FifoHdr.loc) (xs : list Z) : iProp Σ :=
    ∃ front back, l |-> [Vint (Z.of_nat (List.length xs)); Vint front; Vint back] ∗
      ⌜fifo_contents xs front back⌝.

  Lemma queue_own_open l xs : queue_own l xs ⊢
    ∃ front back, l |-> [Vint (Z.of_nat (List.length xs)); Vint front; Vint back] ∗
      ⌜fifo_contents xs front back⌝.
  Proof.
    iIntros "H". iApply "H".
  Qed.

  Lemma queue_own_close l xs front back :
    l |-> [Vint (Z.of_nat (List.length xs)); Vint front; Vint back] ∗
      ⌜fifo_contents xs front back⌝ ⊢ queue_own l xs.
  Proof.
    iIntros "H". iExists front, back. iApply "H".
  Qed.

  Definition fifo_instance : fifo_resources := {|
    Queue := queue_own;
    queue_open := queue_own_open;
    queue_close := queue_own_close;
  |}.
End FifoRes.
