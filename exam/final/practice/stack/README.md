# Sequential linked-list stack

The stack handle `head : StackHdr.loc` is the address of an allocated, mutable
head cell. Its contents are either null or a pointer to the first list node.
Each node contains an integer (encoded directly as `Vint v`) and the
next pointer. Operations are sequential and contain no scheduler or yield.
`pop` unlinks the first node; reclamation is outside this exercise.

```text
head --> [p]       p --> [value; next] --> ... --> null
```

`StackRes.v` provides two predicates.

- `Nodes p st` describes the list starting at pointer value `p`.
  The record provides construction at null, inversion of the empty case,
  and folding/unfolding of a cons cell.
- `Stack R head st` owns the head cell and the list described by record `R`
  through `∃ p, head ↦ p ∗ Nodes R p st`.

Consequently, the empty-stack construction law is
`head ↦ Vnullptr ⊢ Stack R head []`. An allocated head cell is still needed
for an empty stack. The recursive predicate's base case is
`Nodes p [] := ⌜p = Vnullptr⌝`. Define `linked_nodes` as a `Fixpoint` on the
abstract list. The supplied `linked_resources` instantiates the record.

Start with `StackRes.v`.

1. In `StackRes.v`, define the list predicate and prove its laws. Replace the
   `linked_nodes` placeholder with a `Fixpoint`. The record construction
   `linked_resources`, the generic `Stack` definition, and the proofs of
   `stack_unfold` and `stack_empty` are supplied.
2. In `StackA.v`, define `new`, `push`, and `pop` using direct `Assume` and
   `Guarantee` events over resources. `new` returns the chosen handle.
3. In `StackIA.v`, prove each operation's simulation and contextual refinement
   from `StackI.t ★ MemA.t ∅` to `StackA.t R`.
4. In `ClientIA.v`, prove the client's simulation and contextual refinement
   from `ClientI.t ★ StackA.t R` to `ClientA.t`.

The stack specification and generic simulation proofs can be completed
independently of the list-resource exercise. The supplied `Stack` definition
and helper lemmas depend only on the abstract record `R`, so the generic
`StackIA.ctxr` theorem need not depend on any admitted resource exercise.
Both simulation files also specialize contextual refinement to the concrete
resource instance; these `ctxr_linked` specializations depend on completing
the list-resource exercise.

In each of `n` rounds, the supplied client allocates a stack, reads an integer
through `input`, pushes and pops it, and emits it through `output`. Its
specification reads and emits an integer `n` times directly. Both `main` functions are structural fixpoints
over `n`, with no calls or I/O at zero. The client simulation uses induction
on `n`. Both abstract modules have
initial condition `emp`. All sample function declarations use `None` for
the function specification; no function-specification development is required.
The stack proof uses the existing memory abstraction and `MemTactics` from
`CRIS-examples`.

## Building

Initialize and build CRIS dependencies as described in the repository's main
README. Run these commands from the repository root with Rocq/opam active.

```sh
make -C CRIS-examples sequential/imp_system/mem/MemTactics.vo
make -C exam/final/practice/stack
```
