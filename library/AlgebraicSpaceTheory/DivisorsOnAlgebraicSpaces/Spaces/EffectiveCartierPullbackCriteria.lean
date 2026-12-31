/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EffectiveCartierPullbackCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedReduced
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleLocalRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleGeometricPointCriterion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleLocallyRinged
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StalkIndependenceOfGeometricPoint
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociatedFieldExtension
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Functoriality
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.LinearEquiv
public import Preliminaries.CommutativeAlgebra.TensorProduct.LocalAlgebra
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated

/-!
# The pullback of an effective Cartier divisor along a flat morphism of algebraic spaces

## Main results

* `AlgebraicGeometry.Space.isPullbackDefined_of_isFlat`: the pullback of an effective Cartier
  divisor along a flat morphism is defined.

## References

* [Stacks Project, Tag 083Z](https://stacks.math.columbia.edu/tag/083Z)
* [Stacks Project, Tag 083C](https://stacks.math.columbia.edu/tag/083C)
* [Stacks Project, Tag 02OO](https://stacks.math.columbia.edu/tag/02OO)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The pullback of an effective Cartier divisor along a flat morphism of algebraic spaces is
defined. -/
@[stacks 083Z "part (2): a flat morphism"]
theorem isPullbackDefined_of_isFlat {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (D : ClosedSubspaces B S hS Y.1) (hD : IsEffectiveCartierDivisor B S hS Y D)
    (hf : IsFlat B S hS f.hom) :
    IsPullbackDefined B S hS f D := by
  obtain ⟨V, q, hqSurj, hqEtale⟩ := Y.2.exists_atlas
  obtain ⟨U, p, α, hcomm, hpSurj, hpEtale⟩ :=
    exists_surjective_etale_presentation_lift B S hS X.2 Y.2 f.hom V q hqSurj hqEtale
  have : Flat ((BigFppfOver.toScheme B S hS).map α) :=
    hf U V p q α hpEtale hqEtale hcomm.symm
  obtain ⟨I, R, j, e, hI, hmap, hran⟩ :=
    isSchemeEffectiveCartierPullback_comp_of_flat B S hS Y D q α
      (hasEffectiveCartierEtalePullbacks_of_isEffectiveCartier B S hS Y D hD V q
        (isEtale_of_presheaf_etale B S hS hqEtale))
  refine isEffectiveCartierDivisor_of_hasEffectiveCartierEtaleCover B S hS X _
    ⟨U, p, isEtale_of_presheaf_etale B S hS hpEtale,
      (presheafSurjective_iff_isSurjective_yoneda B S hS X.1 X.2 U p).1 hpSurj,
      I, R, j, e, hI, hmap, ?_⟩
  rw [← hran]
  change (D.1.preimage f.hom).preimage p = _
  rw [← Subfunctor.preimage_comp, hcomm]

end AlgebraicGeometry.Space

end
