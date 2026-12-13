From CRIS.common Require Import CRIS.

Module RegisterHdr.
  Definition mn := "Registers".
  Definition new := fnsig "Registers.new" (fntyp nat nat).
  Definition swap := fnsig "Registers.swap" (fntyp (nat * nat) nat).
  Definition get := fnsig "Registers.get" (fntyp nat nat).
End RegisterHdr.
