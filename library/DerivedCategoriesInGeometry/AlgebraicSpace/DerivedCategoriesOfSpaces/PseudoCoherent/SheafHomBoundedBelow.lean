/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.SimplicialSpaces.Sites.FlatIsomorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReasonableDenseSchematicLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackCompAssoc
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PseudoCoherent.BoundedAbove
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SheafHomPushforwardAmplitude
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.RelativeDualizingComplexUniqueness
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomBoundedBelow
public import Preliminaries.DerivedCategories.DerivedCategory.LeftDerivedOfExactFunctor

/-!
# The derived internal Hom out of a pseudo-coherent object is bounded below

Let `X` be a quasi-compact algebraic space, `K ∈ D(𝒪_X)` pseudo-coherent and `L ∈ D(𝒪_X)` bounded
below.  Then `𝐑𝓗om(K, L)` is bounded below.

## Main results

* `AlgebraicGeometry.Space.exists_isGE_smallEtaleDerivedSheafHom_of_isPseudoCoherent`: the
  statement.

## Implementation notes

The derived internal Hom is étale local (Stacks 04LX, 08JB: AxiomMath's
`AlgebraicGeometry.Space.smallEtaleDerivedSheafHomChartIso`), and so are lower bounds.  On an affine
étale chart this is Stacks 0A6H (1): the restriction of `K` is bounded above, and AxiomMath's
`AlgebraicGeometry.Space.isGE_smallEtaleDerivedSheafHom` bounds `𝐑𝓗om` below.

## References

* [Stacks Project, Tags 04LX, 08JB, 0A6H](https://stacks.math.columbia.edu)

## Tags

pseudo-coherent, derived internal Hom, bounded below, algebraic space
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- On a quasi-compact algebraic space `X`, if `K` is pseudo-coherent and `L` is bounded below,
then `𝐑𝓗om(K, L)` is bounded below (Stacks 0A6H (1) on an affine étale chart, and étale
locality of `𝐑𝓗om`). -/
theorem exists_isGE_smallEtaleDerivedSheafHom_of_isPseudoCoherent {X : AlgebraicSpaces B S hS}
    (hX : IsQuasiCompactSpace B S hS X.1)
    (K L : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hK : RingedSite.IsPseudoCoherent (smallEtaleRingedSite B S hS X.1 X.2) K) (n : ℤ)
    (hL : L.IsGE n) :
    ∃ c : ℤ, (((smallEtaleDerivedSheafHom B S hS X).obj (op K)).obj L).IsGE c := by
  obtain ⟨W, w, hW, hws, hwe⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).1 hX
  let U : SmallEtale B S hS X.1 := ⟨CostructuredArrow.mk w, presheaf_etale_of_isEtale B S hS hwe⟩
  have hU := SmallEtale.coversTop_of_isSurjective B S hS X.1 X.2 U
    (isSurjective_of_presheafSurjective B S hS w hws)
  let s := chartToSpace B S hS X U
  have hUqc : IsQuasiCompactSpace B S hS (chartSpace B S hS X U).1 :=
    isQuasiCompactSpace_yoneda_obj B S hS
      (inferInstanceAs (CompactSpace ((BigFppfOver.toScheme B S hS).obj W)))
  obtain ⟨m, hm⟩ := exists_isLE_of_isPseudoCoherent hUqc
    ((smallEtaleDerivedModulePullback B S hS s).obj K)
    (isPseudoCoherent_smallEtaleDerivedModulePullback s K hK)
  have hsL := isGE_smallEtaleDerivedModulePullback_obj_of_isEtale s
    (isEtale_chartToSpace B S hS X U) L n hL
  refine ⟨n - m, isGE_of_isGE_smallEtaleDerivedModulePullback_chartToSpace B S hS hU _ _ fun _ ↦ ?_⟩
  have h := isGE_smallEtaleDerivedSheafHom B S hS
    ((smallEtaleDerivedModulePullback B S hS s).obj K)
    ((smallEtaleDerivedModulePullback B S hS s).obj L) m n hm hsL
  exact DerivedCategory.TStructure.t.isGE_of_iso
    (smallEtaleDerivedSheafHomChartIso B S hS X U K L).symm (n - m)

end AlgebraicGeometry.Space
