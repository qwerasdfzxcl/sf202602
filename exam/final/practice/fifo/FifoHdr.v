From CRIS.common Require Import CRIS.
From CRIS.imp_system.mem Require Export MemHeader.

Module FifoHdr.
  Definition loc := (mblock * ptrofs)%type.
  Definition offset (l : loc) (n : Z) : loc := (l.1, l.2 + n)%Z.

  Definition new := fnsig "Fifo.new" (fntyp () loc).
  Definition enqueue := fnsig "Fifo.enqueue" (fntyp (loc * Z) bool).
  Definition dequeue := fnsig "Fifo.dequeue" (fntyp loc (option Z)).
End FifoHdr.
