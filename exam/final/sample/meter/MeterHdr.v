From CRIS.common Require Import CRIS.

Module MeterHdr.
  Definition mn := "Meter".
  Definition add := fnsig "Meter.add" (fntyp nat ()).
  Definition read := fnsig "Meter.read" (fntyp () nat).
End MeterHdr.
