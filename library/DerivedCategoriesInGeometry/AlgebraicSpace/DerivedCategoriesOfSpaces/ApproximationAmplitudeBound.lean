/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ApproximationAmplitudeBound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationAffineMember
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationInductionStep
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectEtaleLocal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedEtalePullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedPerfectPseudoCoherentTransport
public import Preliminaries.CohomologyOfSheaves.Noetherian.BoundedAbove

/-!
# The amplitude of a pseudo-coherent object over a quasi-compact étale space

Let `g : Y ⟶ X` be an étale morphism of algebraic spaces with `Y` quasi-compact, and let `E` be a
pseudo-coherent object of `D_QCoh(𝒪_X)`.  Then `Hⁱ(E)|_Y = 0` for all large `i`.

## Main results

* `AlgebraicGeometry.Space.exists_cohomologySupportedOnFrom_compl_range`

## References

* [Stacks Project, Tag 03E3](https://stacks.math.columbia.edu/tag/03E3)
* [Stacks Project, Tag 08HN](https://stacks.math.columbia.edu/tag/08HN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance 10000] HasDerivedCategory.standard smallEtaleRingedSite_hasSheafify
  smallEtaleRingedSite_wEqualsLocallyBijective smallEtaleRingedSite_hasSheafify_over
  smallEtaleRingedSite_wEqualsLocallyBijective_over

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

/-- Let `c : Y ⟶ X` be an étale morphism from a representable algebraic space, and let `E` in
`D(𝒪_X)` restrict to the object that `E₀` in the derived category of the scheme gives.  If `Hⁱ(E₀) =
0`, then `Hⁱ(E)|_Y = 0`. -/
private theorem isZero_etaleModulePullback_homology_of_iso {X : AlgebraicSpaces B S hS}
    (U₀ : BigFppfOver B S hS)
    (c : (⟨yoneda.obj U₀, isAlgebraicSpace_yoneda B S hS U₀⟩ : AlgebraicSpaces B S hS) ⟶ X)
    (hc : IsEtale B S hS c.hom) [(etaleModulePullback.{u, u} B S hS c hc).Additive]
    [PreservesFiniteLimits (etaleModulePullback.{u, u} B S hS c hc)]
    [PreservesFiniteColimits (etaleModulePullback.{u, u} B S hS c hc)]
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (E₀ : DerivedCategory.{u + 1} ((BigFppfOver.toScheme B S hS).obj U₀).Modules)
    (eE : (representedDerivedAssociatedModule B S hS U₀).obj E₀ ≅
      (etaleModulePullback.{u, u} B S hS c hc).mapDerivedCategory.obj E) (i : ℤ)
    (h₀ : IsZero ((DerivedCategory.homologyFunctor _ i).obj E₀)) :
    IsZero ((etaleModulePullback.{u, u} B S hS c hc).obj
      ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj E)) := by
  have h₁ : IsZero ((DerivedCategory.homologyFunctor _ i).obj
      ((representedDerivedAssociatedModule B S hS U₀).obj E₀)) :=
    ((representedAssociatedModule B S hS U₀ (isAlgebraicSpace_yoneda B S hS U₀)).map_isZero
      h₀).of_iso (((representedAssociatedModule B S hS U₀
        (isAlgebraicSpace_yoneda B S hS U₀)).mapDerivedCategoryHomologyIso i).app E₀)
  exact (h₁.of_iso ((DerivedCategory.homologyFunctor _ i).mapIso eE).symm).of_iso
    (((etaleModulePullback.{u, u} B S hS c hc).mapDerivedCategoryHomologyIso i).app E).symm

/-- Let `g : Y ⟶ X` be étale with `Y` quasi-compact, and let `E` be an `m`-pseudo-coherent object of
`D_QCoh(𝒪_X)`.  There is an integer `t` such that `Hⁱ(E)` is supported on the complement of the
image of `|Y|` for `i > t`. -/
theorem exists_cohomologySupportedOnFrom_compl_range {X Y : AlgebraicSpaces B S hS} (g : Y ⟶ X)
    (hg : IsEtale B S hS g.hom) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (m : ℤ)
    (hE : (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherentFrom E.obj m) :
    ∃ t : ℤ, CohomologySupportedOnFrom B S hS X.1 X.2
      (Set.range (pointsMap B S hS Y.1 g.hom))ᶜ (t + 1) E.obj := by
  obtain ⟨U₀, a, hcpt, hsurj, ha⟩ := hYqc
  have := hcpt
  let A : (⟨yoneda.obj U₀, isAlgebraicSpace_yoneda B S hS U₀⟩ : AlgebraicSpaces B S hS) ⟶ Y :=
    ObjectProperty.homMk a
  let c := A ≫ g
  have hc : IsEtale B S hS c.hom := isEtale_comp B S hS ha hg
  have := etaleModulePullback_additive.{u, u} B S hS c hc
  have := preservesFiniteLimits_etaleModulePullback B S hS c hc
  have := preservesFiniteColimits_etaleModulePullback B S hS c hc
  let E' := (etaleModulePullback.{u, u} B S hS c hc).mapDerivedCategory.obj E.obj
  have hE'q := derivedQuasicoherent_etaleModulePullback B S hS c hc E.obj E.property
  have hE'pc := isPseudoCoherentFrom_etaleModulePullback B S hS c hc E.obj m hE
  obtain ⟨E₀, hqc₀, ⟨eE⟩⟩ := exists_representedDerivedAssociatedModule_iso B S hS U₀ E' hE'q
  obtain ⟨K, hK, ⟨f⟩⟩ := hE'pc
  have hE₀ := isPseudoCoherentFrom_of_representedDerivedAssociatedModule B S hS U₀ E₀ m
    ⟨K, hK, ⟨f ≪≫ eE.symm⟩⟩
  obtain ⟨b, hb⟩ := isBoundedAbove_of_isPseudoCoherentFrom _ E₀ m hE₀
  refine ⟨b, ?_⟩
  have hsupp := cohomologySupportedOnFrom_compl_range_of_isZero B S hS c hc (b + 1) E.obj
    fun i hi ↦ isZero_etaleModulePullback_homology_of_iso B S hS U₀ c hc E.obj E₀ eE i
      (hb i (by lia))
  have hrange : Set.range (pointsMap B S hS _ c.hom) = Set.range (pointsMap B S hS Y.1 g.hom) := by
    change Set.range (pointsMap B S hS _ (a ≫ g.hom)) = _
    rw [pointsMap_comp, Set.range_comp,
      (isSurjective_of_presheafSurjective B S hS a hsurj).range_eq, Set.image_univ]
  rwa [hrange] at hsupp

end AlgebraicGeometry.Space
