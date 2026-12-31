/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformComparisonOffExceptional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresFiniteDecent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreConditions
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupFinality
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupFlatBaseChange
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupIsomorphismOffCentre
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformSpaceEtaleRestriction
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentAbelian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportedQuotientNoSupportedSections
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange

/-!
# The inverse image of the centre and the ideal of the strict transform

Let `b : A' ⟶ A` be the blowup of `A` in `Z`, and `f : X ⟶ A` a morphism.  The inverse image of
`b⁻¹(Z)` in `X ×_A A'` is the inverse image of `f⁻¹(Z)`, and the ideal of the strict transform of
`X` consists of the functions on `X ×_A A'` supported on it.

## Main definitions

* `AlgebraicGeometry.Space.exceptionalPreimageClosedSubspace`: the inverse image of `b⁻¹(Z)` in
  `X ×_A A'`.

## Main results

* `AlgebraicGeometry.Space.preimage_exceptionalPreimage_eq_preimage_centre`,
  `AlgebraicGeometry.Space.preimage_preimageClosedSubspace_comp_toSource`: the inverse images of the
  centre.
* `AlgebraicGeometry.Space.definingIdealSheaf_strictTransform_of_isBlowupAlong`: the ideal of the
  strict transform.

## References

* [Stacks Project, Tag 0862](https://stacks.math.columbia.edu/tag/0862)
* [Stacks Project, Tag 0864](https://stacks.math.columbia.edu/tag/0864)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {A X A' X'' : AlgebraicSpaces B S hS} (f : X ⟶ A) (b : A' ⟶ A)
  (Z : ClosedSubspaces B S hS A.1) (b'' : X'' ⟶ X)

/-- The inverse image of `b⁻¹(Z)` in `X ×_A A'`, as a closed subspace. -/
abbrev exceptionalPreimageClosedSubspace :
    ClosedSubspaces B S hS (strictTransformPullback B S hS f b).1 :=
  ⟨exceptionalPreimage B S hS f b (preimageClosedSubspace b Z).1,
    exceptionalPreimage_isClosedSubspace B S hS f b (preimageClosedSubspace b Z).1
      (preimageClosedSubspace b Z).2⟩

/-- For `g : Y ⟶ X ×_A A'`, the inverse image under `g` of the inverse image of `b⁻¹(Z)` is the
inverse image of `Z` under `Y ⟶ A`. -/
theorem preimage_exceptionalPreimage_eq_preimage_centre {Y : AlgebraicSpaces B S hS}
    (g : Y.1 ⟶ (strictTransformPullback B S hS f b).1) :
    (exceptionalPreimageClosedSubspace B S hS f b Z).1.preimage g =
      Z.1.preimage (g ≫ (strictTransformPullbackToSource B S hS f b).hom ≫ f.hom) := by
  have hsq : (strictTransformPullbackToSource B S hS f b).hom ≫ f.hom =
      (strictTransformPullbackToBlowUp B S hS f b).hom ≫ b.hom :=
    congrArg (·.hom) (AlgebraicSpaces.isPullback_fiberProduct B S hS f b).w
  rw [hsq]
  change ((Z.1.preimage b.hom).preimage
    (strictTransformPullbackToBlowUp B S hS f b).hom).preimage g = _
  rw [← Subfunctor.preimage_comp, ← Subfunctor.preimage_comp, Category.assoc]

/-- For `g : Y ⟶ X ×_A A'`, the inverse image of `f⁻¹(Z)` under `Y ⟶ X` is the inverse image of `Z`
under `Y ⟶ A`. -/
theorem preimage_preimageClosedSubspace_comp_toSource {Y : AlgebraicSpaces B S hS}
    (g : Y.1 ⟶ (strictTransformPullback B S hS f b).1) :
    (preimageClosedSubspace f Z).1.preimage
        (g ≫ (strictTransformPullbackToSource B S hS f b).hom) =
      Z.1.preimage (g ≫ (strictTransformPullbackToSource B S hS f b).hom ≫ f.hom) := by
  change (Z.1.preimage f.hom).preimage _ = _
  rw [← Subfunctor.preimage_comp, Category.assoc]

/-- Let `E` be an effective Cartier divisor on `A'`.  Then the ideal of the strict transform of `X`
consists of the functions on `X ×_A A'` supported over `E`. -/
theorem definingIdealSheaf_strictTransform_of_isEffectiveCartierDivisor
    (E : ClosedSubspaces B S hS A'.1) (hE : IsEffectiveCartierDivisor B S hS A' E) :
    definingIdealSheaf B S hS (strictTransformPullback B S hS f b)
        (strictTransform B S hS f b E.1) = strictTransformIdealSubmodule B S hS f b E.1 := by
  obtain ⟨Z₀, hZ₀⟩ := strictTransform_exists_of_isEffectiveCartierDivisor B S hS f b E hE
  rwa [show strictTransform B S hS f b E.1 = Z₀ from Subtype.ext
    (strictTransformSubfunctor_eq_of_definingIdealSheaf_eq B S hS f b E.1 Z₀ hZ₀)]

/-- Let `b` be the blowup of `A` in `Z`.  Then the ideal of the strict transform of `X` consists of
the functions on `X ×_A A'` supported over `b⁻¹(Z)`. -/
theorem definingIdealSheaf_strictTransform_of_isBlowupAlong (hb : IsBlowupAlong B S hS Z b) :
    definingIdealSheaf B S hS (strictTransformPullback B S hS f b)
        (strictTransform B S hS f b (preimageClosedSubspace b Z).1) =
      strictTransformIdealSubmodule B S hS f b (preimageClosedSubspace b Z).1 :=
  definingIdealSheaf_strictTransform_of_isEffectiveCartierDivisor B S hS f b _
    hb.isPullbackDefined

end AlgebraicGeometry.Space

end
