/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/SupportedComplexes/SupportedSectionsCanonicalMaps.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Preliminaries.DerivedCategories.Absolute
public import Preliminaries.Categories.Localization.AbsoluteLeftDerivedAdjunction
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import Preliminaries.DerivedCategories.DerivedFunctorLongExact
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
public import Preliminaries.CohomologyOfSheaves.Perfect.SupportedCohomology
public import Preliminaries.SheavesOnSpaces.Topologies.InverseImageRingedSpace
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.AbelianPushforwardExact
public import Preliminaries.SheavesOfModules.Sheaves.ClosedImmersion.SupportedSectionsOnClosed
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.Composition
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ExactFunctorDerivedHomology
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.CohomologyOfSheaves.Sheaves.Functors.Module.FlatPullback
public import Preliminaries.SheavesOfModules.Bridge.EssentialImage
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ClosedSubsetPullbackLeftExact
public import Preliminaries.SheavesOfModules.SupportedSectionsSheaf
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.CohomologyOfSheaves.Perfect.SupportClosedSubset.AugmentationInvertedByDerivedFunctor
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
public import Preliminaries.Injectives.GabrielPopescu
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.UnboundedTriangle
public import Preliminaries.Tags.StacksAttribute

/-!
# Canonical terms for the derived functor of sections supported on a closed subset

Let `Z` be a closed subset of a ringed space `X`, let `i : (Z, 𝒪_X|_Z) ⟶ (X, 𝒪_X)` be the
inclusion and let `RH_Z : D(𝒪_X) ⥤ D(𝒪_X|_Z)` be the total right derived functor of sections
supported on `Z`. The adjunction `i_* ⊣ RH_Z` and the distinguished triangle
`i_* RH_Z(K) ⟶ K ⟶ Rj_*(K|_U) ⟶ (i_* RH_Z(K))⟦1⟧` are available as existence statements; a
canonical map out of either of them — for instance the factorization of a map `i_* L ⟶ K`
through `i_* RH_Z(K)` — cannot be built through an existential. This file provides both as
*terms*.

Nothing here is a new theorem about `RH_Z`: the adjunction is Mathlib's
`CategoryTheory.Adjunction.derived`, whose four derived-functor hypotheses are discharged from
exactness of `i_*` on one side and from K-injective resolutions on the other, and the connecting
map of the triangle is the one that
`DCAG.Cohomology.RestrictionCover.derivedTriangleOfShortExactOnInjectives` already
constructs. The existing existence statements remain the stated forms of Stacks 0A3B (1) and
Stacks 0G72; the terms below are chosen refinements of them.

## Main definitions

* `derivedAdjunctionOfExactLeftAdjoint`: for an adjunction `G₀ ⊣ H₀` with `G₀` exact and a right
  derived functor `RF` of `H₀`, the adjunction `G₀.mapDerivedCategory ⊣ RF` as a term.

## Implementation notes

`CategoryTheory.Adjunction.derived` asks for four derived-functor properties: each of the two
derived functors must be one, and each must remain one after post-composition with the other
(*absoluteness*). Here the left adjoint `i_*` is exact, so `i_*.mapDerivedCategory` has an
invertible comparison `Functor.mapDerivedCategoryFactorsh` and both of its two properties are
free, by `CategoryTheory.Functor.isLeftDerivedFunctor_of_inverts`; this is the mirror image of
`CategoryTheory.Functor.isRightDerivedFunctor_mapDerivedCategory_of_exact`. On the right, that
`RH_Z` is a right derived functor is the instance
`derivedSupportedSectionsOnClosed_isRightDerivedFunctor`, and its absoluteness is
`CategoryTheory.Functor.isRightDerivedFunctor_comp_of_coresolutions` applied to the K-injective
resolutions of `Mod(𝒪_X)`, which `exists_isKInjective_quasiIso_moduleSheaves` supplies: a
K-injective complex is precisely one into which `DerivedCategory.Qh` is bijective on morphisms,
by `CochainComplex.IsKInjective.Qh_map_bijective`.

Because the adjunction is a term, the unit compatibility of
`exists_derivedPushforward_adj_derivedSupportedSectionsOnClosed_unit` becomes a lemma about it,
`CategoryTheory.Adjunction.derivedη_fac_app`, and invertibility of the unit is then the already
general `isIso_unit_of_fullyFaithful_of_isKInjective_map` applied to the term. So Stacks
0A3B (2) is also upgraded to a chosen natural isomorphism.

For the triangle only the statement of Stacks 0G72 is existential: its proof obtains `δ` from
`derivedTriangleOfShortExactOnInjectives`, which returns the connecting map *in a subtype*
together with its distinguishedness, so `δ` is read off the first component with no choice at
all. The two other maps of the triangle are already the natural transformations
`derivedSupportedSectionsToId` and `idToDerivedRestrictPush`.

The degree-`c` local cohomology sheaf of a complex is taken in the unbounded model, as the
degree-`c` cohomology sheaf of `RH_Z(K)`; its identification with the bounded-below
`localCohomologySheafFunctorInt` at a module placed in degree `0` is not available as a term,
because the comparison of the two models,
`DCAG.Perfect.CechAugmentation.nonempty_obj_iso_rightDerivedFunctorPlus`, is itself an
existence statement resting on a chosen injective resolution.

## References

* [Stacks Project, Lemma 20.34.1 (Tag 0A3B)](https://stacks.math.columbia.edu/tag/0A3B)
* [Stacks Project, Lemma 20.34.6 (Tag 0G72)](https://stacks.math.columbia.edu/tag/0G72)
* [Stacks Project, Remark 36.6.6 (Tag 0G7L)](https://stacks.math.columbia.edu/tag/0G7L)
* [Stacks Project, Lemma 13.30.3 (Tag 09T5)](https://stacks.math.columbia.edu/tag/09T5)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CategoryTheory.Pretriangulated
open ExtensionByZeroModules
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.RestrictionCover

universe u

namespace DCAG.Cohomology.SupportedComplexes

attribute [local instance] HasDerivedCategory.standard

/-! ### A chosen derived adjunction when the left adjoint is exact -/

section Derived

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  {G₀ : B ⥤ A} {H₀ : A ⥤ B} [G₀.Additive] [H₀.Additive]
  [PreservesFiniteLimits G₀] [PreservesFiniteColimits G₀]

/-- K-injective resolutions of cochain complexes are coresolutions in the sense that the
absoluteness criterion of `CategoryTheory.Functor.isRightDerivedFunctor_comp_of_coresolutions`
consumes: every object of the homotopy category admits a quasi-isomorphism into an object into
which `DerivedCategory.Qh` is bijective on morphisms. Bijectivity at a K-injective complex is
`CochainComplex.IsKInjective.Qh_map_bijective`. -/
theorem exists_quasiIso_qh_map_bijective
    (hres : ∀ K : CochainComplex A ℤ, ∃ (J : CochainComplex A ℤ) (q : K ⟶ J),
      J.IsKInjective ∧ QuasiIso q)
    (M : HomotopyCategory A (ComplexShape.up ℤ)) :
    ∃ (I : HomotopyCategory A (ComplexShape.up ℤ)) (s : M ⟶ I),
      HomotopyCategory.quasiIso A (ComplexShape.up ℤ) s ∧
        ∀ N : HomotopyCategory A (ComplexShape.up ℤ),
          Function.Bijective (DerivedCategory.Qh.map :
            (N ⟶ I) → (DerivedCategory.Qh.obj N ⟶ DerivedCategory.Qh.obj I)) := by
  obtain ⟨Mc, rfl⟩ := HomotopyCategory.quotient_obj_surjective M
  obtain ⟨J, q, hJ, hq⟩ := hres Mc
  have : J.IsKInjective := hJ
  exact ⟨(HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj J,
    (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map q,
    (HomotopyCategory.quotient_map_mem_quasiIso_iff q).2 hq,
    fun N => CochainComplex.IsKInjective.Qh_map_bijective N J⟩

/-- The functor induced by an exact functor on unbounded derived categories is the *left* derived
functor of its degreewise action on the homotopy category: the comparison
`Functor.mapDerivedCategoryFactorsh` is an isomorphism, which is all that is needed.

This is the mirror image of
`CategoryTheory.Functor.isRightDerivedFunctor_mapDerivedCategory_of_exact`. -/
theorem isLeftDerivedFunctor_mapDerivedCategory_of_exact :
    G₀.mapDerivedCategory.IsLeftDerivedFunctor G₀.mapDerivedCategoryFactorsh.hom
      (HomotopyCategory.quasiIso B (ComplexShape.up ℤ)) :=
  Functor.isLeftDerivedFunctor_of_inverts _ _ G₀.mapDerivedCategoryFactorsh

/-- The left derived functor of an exact functor is **absolute**: it remains a left derived
functor after post-composition with an arbitrary functor, the comparison being the whiskered
one. The whiskered comparison is still an isomorphism, and the functor being derived still
inverts quasi-isomorphisms. -/
theorem isLeftDerivedFunctor_mapDerivedCategory_comp_of_exact {H : Type*} [Category H]
    (Ψ : DerivedCategory A ⥤ H) :
    (G₀.mapDerivedCategory ⋙ Ψ).IsLeftDerivedFunctor
      ((DerivedCategory.Qh.associator G₀.mapDerivedCategory Ψ).inv ≫
        Functor.whiskerRight G₀.mapDerivedCategoryFactorsh.hom Ψ)
      (HomotopyCategory.quasiIso B (ComplexShape.up ℤ)) :=
  (Functor.isLeftDerivedFunctor_iff_of_inverts _ _
    (MorphismProperty.IsInvertedBy.of_comp _ _
      (Functor.isInvertedBy_mapHomotopyCategory_comp_Qh_of_exact G₀) _)).2 inferInstance

/-- **A chosen derived adjunction, Stacks 09T5 for an exact left adjoint.** Let `G₀ ⊣ H₀` be an
adjunction of additive functors between abelian categories with `G₀` exact, and let `RF` with
comparison `β` be a right derived functor of `H₀` on the unbounded derived category. If every
complex in the source of `H₀` admits a K-injective resolution, then the functor induced by `G₀`
on unbounded derived categories is left adjoint to `RF`.

Unlike `exists_derivedAdjunction_unit_compat_of_exact`, this is the adjunction itself; the unit
compatibility that pins it down is `derivedAdjunctionOfExactLeftAdjoint_unit_app`. The four
derived-functor hypotheses of `CategoryTheory.Adjunction.derived` are discharged by
`isLeftDerivedFunctor_mapDerivedCategory_of_exact` and
`isLeftDerivedFunctor_mapDerivedCategory_comp_of_exact` on the left, and by the ambient instance
and `CategoryTheory.Functor.isRightDerivedFunctor_comp_of_coresolutions` on the right. -/
noncomputable def derivedAdjunctionOfExactLeftAdjoint (adj : G₀ ⊣ H₀)
    (RF : DerivedCategory A ⥤ DerivedCategory B)
    (β : H₀.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor β (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (hres : ∀ K : CochainComplex A ℤ, ∃ (J : CochainComplex A ℤ) (q : K ⟶ J),
      J.IsKInjective ∧ QuasiIso q) :
    G₀.mapDerivedCategory ⊣ RF :=
  letI := isLeftDerivedFunctor_mapDerivedCategory_of_exact (G₀ := G₀)
  letI := isLeftDerivedFunctor_mapDerivedCategory_comp_of_exact (G₀ := G₀) RF
  letI := Functor.isRightDerivedFunctor_comp_of_coresolutions
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) β G₀.mapDerivedCategory
    (exists_quasiIso_qh_map_bijective hres)
  (Adjunction.mapHomotopyCategoryAdjunction adj (ComplexShape.up ℤ)).derived
    (HomotopyCategory.quasiIso B (ComplexShape.up ℤ))
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
    G₀.mapDerivedCategoryFactorsh.hom β

end Derived

end DCAG.Cohomology.SupportedComplexes

end
