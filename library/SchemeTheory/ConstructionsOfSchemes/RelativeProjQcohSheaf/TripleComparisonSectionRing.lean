/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/TripleComparisonSectionRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.GluedRepresents
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.TripleComparison

/-!
# The map on the graded ring of global sections induced by a quadruple

Let `𝒜` be a graded algebra on a scheme `S` and `T` a scheme over `S`.  The graded map `ψ`
of a quadruple induces maps from the homogeneous parts of the graded ring of global sections of `𝒜`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.sectionRingHom`: the maps.

## References

* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry DCAG.RingedSpace
open DCAG.AlgebraicGeometry.RelativeProjBridge

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {T S : Scheme.{u}} {f : T ⟶ S} {B : SheafGradedAlgebra S} {d : ℕ}
  {L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- The map that `ψ` induces from the part of degree `k d` of the graded ring of global sections of
`𝒜` to the global sections of `L^{⊗ k}`. -/
def sectionRingHom (ψ : Twisting f (situationAlgebra B) (d : ℤ) L) (k : ℕ) :
    B.sectionPieces ⊤ (k * d) →+
      ((laurent L).piece (k : ℤ)).val.obj (op (⊤ : Opens T.toRingedSpace.carrier)) :=
  ψ.globalSectionHom (k : ℤ)

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf
