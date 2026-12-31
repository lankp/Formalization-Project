/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Henselian/Criteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Henselian

/-!
# Criteria for a local ring to be henselian

## Main results

* `henselianLocalRing_of_isAdicComplete_maximalIdeal`: a complete local ring is henselian.

## References

* [Stacks Project, Tag 04GM](https://stacks.math.columbia.edu/tag/04GM)
-/

@[expose] public section

open Polynomial IsLocalRing

/-- A complete local ring is Henselian: `IsAdicComplete.henselianRing` provides the lifting
property, and we transport the simple-root hypothesis along `Ideal.Quotient.mk`. See also
[EGA, IV 18.5.14], [EGA, IV 18.5.16], [SGA, 3 X 4.0]. -/
@[stacks 04GM]
theorem henselianLocalRing_of_isAdicComplete_maximalIdeal
    (R : Type*) [CommRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] :
    HenselianLocalRing R :=
  .mk fun f hf a₀ ha₀ ha₀' ↦
    (IsAdicComplete.henselianRing R _).is_henselian f hf a₀ ha₀
      (ha₀'.map (Ideal.Quotient.mk _))
