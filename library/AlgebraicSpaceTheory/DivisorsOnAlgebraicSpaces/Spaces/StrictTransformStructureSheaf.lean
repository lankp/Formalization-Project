/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformStructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ReesProjBaseChangeComposition
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformComparisonOffExceptional
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ClosedSubspaceStructureSheaf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartIdealSheafPreimage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportedSectionsEtaleRestriction
public import Preliminaries.ModulesOnSites.Sheaf.FreeSheafification
public import SchemeTheory.Divisors.AdmissibleDominating
public import SchemeTheory.Divisors.ReesSituationComparison

/-!
# The strict transform of the structure sheaf

Let `b : A' ⟶ A` be the blowup of an algebraic space in a closed subspace and `f : X ⟶ A` a
morphism.  The strict transform of the module `𝒪_X` is the direct image of the structure sheaf of
the strict transform of `X`.

## Main results

* `AlgebraicGeometry.Space.nonempty_strictTransformSheaf_unit_iso`: the two modules on `X ×_A A'`
  are isomorphic.

## References

* [Stacks Project, Tag 0862](https://stacks.math.columbia.edu/tag/0862)
* [Stacks Project, Tag 09RP](https://stacks.math.columbia.edu/tag/09RP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `b : A' ⟶ A` be the blowup of `A` in `Z`, let `f : X ⟶ A` be a morphism and
`j : X' ⟶ X ×_A A'` the strict transform of `X`.  The strict transform of the module `𝒪_X` is
`j_*𝒪_{X'}`. -/
theorem nonempty_strictTransformSheaf_unit_iso {A X A' : AlgebraicSpaces B S hS} (f : X ⟶ A)
    (b : A' ⟶ A) {Z : ClosedSubspaces B S hS A.1} (hb : IsBlowupAlong B S hS Z b) :
    Nonempty (strictTransformSheaf B S hS f b (Z.1.preimage b.hom)
        (SheafOfModules.unit (structureRingSheaf B S hS X)) ≅
      pushforwardStructureSheaf B S hS (strictTransformPullback B S hS f b)
        (strictTransform B S hS f b (Z.1.preimage b.hom))) := by
  have e₂ := conormalAlgebraDegreeZeroIso B S hS (strictTransformPullback B S hS f b)
    (strictTransform B S hS f b (Z.1.preimage b.hom))
  change cokernel (definingIdealSheaf B S hS (strictTransformPullback B S hS f b)
    (strictTransform B S hS f b (preimageClosedSubspace b Z).1)).ι ≅ _ at e₂
  rw [definingIdealSheaf_strictTransform_of_isBlowupAlong B S hS f b Z hb] at e₂
  exact ⟨supportedSectionsQuotientMapIso B S hS _ _ _
      (modulePullbackUnitIso B S hS (strictTransformPullbackToSource B S hS f b)) ≪≫ e₂⟩

end AlgebraicGeometry.Space

end
