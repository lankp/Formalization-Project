/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/GorensteinSchemes/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.MoreOnAlgebra.Dualizing.Gorenstein

/-!
# Gorenstein schemes

## Main definitions

* `AlgebraicGeometry.IsGorenstein`: a locally Noetherian scheme with Gorenstein local rings

## Main results

* `AlgebraicGeometry.isGorenstein_iff`

## References

* [Stacks Project, Tag 0AWW](https://stacks.math.columbia.edu/tag/0AWW)
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

/-- A scheme is Gorenstein if it is locally Noetherian and all its local rings are Gorenstein. -/
@[stacks 0AWW]
class IsGorenstein (X : Scheme.{u}) : Prop extends IsLocallyNoetherian X where
  /-- The local ring at every point is Gorenstein. -/
  isGorensteinLocalRing (x : X) :
    letI : IsLocallyNoetherian X := toIsLocallyNoetherian
    Dualizing.IsGorensteinLocalRing (X.presheaf.stalk x)

/-- A scheme is Gorenstein if and only if it is locally Noetherian and all its local rings are
Gorenstein. -/
@[simp]
theorem isGorenstein_iff (X : Scheme.{u}) :
    IsGorenstein X ↔
      ∃ h : IsLocallyNoetherian X,
        letI : IsLocallyNoetherian X := h
        ∀ x : X, Dualizing.IsGorensteinLocalRing (X.presheaf.stalk x) :=
  ⟨fun h ↦ ⟨h.toIsLocallyNoetherian, h.isGorensteinLocalRing⟩,
    fun ⟨hN, hG⟩ ↦ { toIsLocallyNoetherian := hN, isGorensteinLocalRing := hG }⟩

end AlgebraicGeometry
