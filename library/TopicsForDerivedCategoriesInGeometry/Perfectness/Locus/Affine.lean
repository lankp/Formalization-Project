/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.NoetherianAffineScheme
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ReducedClosedSubspaceIrreducible
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseOpenChartSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.DerivedModulePullbacksExistence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedGlobalFunctions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackKFlat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackLocallyFree
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePostcomp
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffinePerfectSections
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectProperPushforward
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PseudoCoherentIffCoherentHomology
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SingleDegreeFreeGeometricPoint
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SingleDegreeFreeLocality
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineQuasicoherentDerivedBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineQuasicoherentDerivedPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineQuasicoherentDerivedSectionsHomology
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Preliminaries.Categories.Limits.BiproductMatrixFunctor
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.LeftGradedModule
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.FiniteLocallyFreeOfRank
public import Preliminaries.MoreOnAlgebra.Fitting.Basic
public import Preliminaries.MoreOnAlgebra.Fitting.Rank
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.EtaleLocalAtSource
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Locus.Ring

/-!
# Perfectness spreads out along a morphism of affine objects

A step of [Nee23, Lemma 5.14 with Lemma 5.17], on one affine chart.  Let `g : U' ⟶ U` be a morphism
of affine objects of the big fppf site, with rings `R = Γ(U)`, `R' = Γ(U')`, and let `E ∈ D_qc(h_U)`
with derived sections `K = RΓ(E) ∈ D(R)` (so `E ≅ K^~`).

## Main definitions

* `representedAffinePullIso`: `Lg^*E ≅ (K ⊗^L_R R')^~`.

## Main results

* `isPerfect_sections_extension_of_isPerfect_pull`: if `Lg^*E` is perfect, then `K ⊗^L_R R'` is
  perfect (`Lg^*(K^~) ≅ (K ⊗^L_R R')^~`, AxiomMath's `representedAffineDerivedBaseChangeIso`,
  and the sections of a perfect object on an affine are perfect,
  `isPerfect_representedAffineDerivedSections_obj`).
* `isPerfect_pull_of_isPerfect_sections_extension`: conversely (`Φ` preserves perfect objects).
* `exists_basicOpen_isPerfect`: if `K` is pseudo-coherent and bounded below and `Lg^*E` is
  perfect, then every prime `q` of `R'` has a function `s ∈ R` outside `q ∩ R` such that the
  restriction of `E` to the basic open `D(s) ⊂ U` is perfect
  (`exists_away_isPerfect_of_isPerfect_baseChange`; the ring map `R ⟶ Γ(D(s))` factors
  through `R_s`, `s` being a unit on `D(s)`).
* `isPseudoCoherent_sections_and_isGE`: for `U` affine Noetherian and `E ∈ D_qc(h_U)`
  pseudo-coherent and bounded below, `RΓ(E)` is pseudo-coherent and bounded below (Stacks 066E).

## Implementation notes

Boundedness: `K` bounded below is a hypothesis (it is used by Stacks 0BYP).

## References

* [Nee23, Lemmas 5.14, 5.17].
* Stacks Project, Tags 066E, 0BYP.

## Tags

perfect complex, pseudo-coherent, basic open, affine, derived base change, algebraic spaces
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite
  CochainComplex.DerivedExtensionScalars

namespace DCAG.Perfectness

universe u

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Affine

variable {U' U : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
  [IsAffine ((BigFppfOver.toScheme B S hS).obj U')]

/-- For a morphism `g : U' ⟶ U` of affine objects of the site, with rings `R` and `R'`, and
`E ∈ D_qc(h_U)`, the pullback `Lg^*E` is the object associated with `RΓ(E) ⊗^L_R R'`. -/
def representedAffinePullIso (g : U' ⟶ U)
    (E : DerivedCategory (AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)))
    (hEq : QcohDerived B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ E) :
    (smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g)).obj E ≅
      (representedAffineDerivedAssociated B S hS U').obj
        ((representedAffineDerivedExtension B S hS g).functor.obj
          ((representedAffineDerivedSections B S hS U).obj E)) :=
  have := isIso_representedAffineDerivedAdjunction_counit_app B S hS U E hEq
  (smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g)).mapIso
    (asIso ((representedAffineDerivedAdjunction B S hS U).counit.app E)).symm ≪≫
      (representedAffineDerivedBaseChangeIso B S hS g).app _

/-- **The derived base change of the sections is perfect when the pullback is**: for
`g : U' ⟶ U` affine and `E ∈ D_qc(h_U)` with `Lg^*E` perfect, `RΓ(E) ⊗^L_R R'` is perfect. -/
theorem isPerfect_sections_extension_of_isPerfect_pull (g : U' ⟶ U)
    (E : DerivedCategory (AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)))
    (hEq : QcohDerived B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ E)
    (hE : (smallEtaleRingedSite B S hS (yoneda.obj U')
      (isAlgebraicSpace_yoneda B S hS U')).IsPerfect
      ((smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g)).obj E)) :
    DCAG.Perfect.IsPerfect ((representedAffineDerivedExtension B S hS g).functor.obj
      ((representedAffineDerivedSections B S hS U).obj E)) := by
  obtain ⟨P, a, b, h₁, h₂, h₃, h₄, ⟨i⟩⟩ :=
    isPerfect_representedAffineDerivedSections_obj B S hS U' _ (RingedSite.IsPerfect.of_iso _ hE
      (representedAffinePullIso B S hS g E hEq))
  exact ⟨P, a, b, h₁, h₂, h₃, h₄,
    ⟨asIso ((representedAffineDerivedAdjunction B S hS U').unit.app _) ≪≫ i⟩⟩

/-- **The pullback is perfect when the derived base change of the sections is**: for
`g : U' ⟶ U` affine and `E ∈ D_qc(h_U)` with `RΓ(E) ⊗^L_R R'` perfect, `Lg^*E` is perfect. -/
theorem isPerfect_pull_of_isPerfect_sections_extension (g : U' ⟶ U)
    (E : DerivedCategory (AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)))
    (hEq : QcohDerived B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ E)
    (hK : DCAG.Perfect.IsPerfect ((representedAffineDerivedExtension B S hS g).functor.obj
      ((representedAffineDerivedSections B S hS U).obj E))) :
    (smallEtaleRingedSite B S hS (yoneda.obj U') (isAlgebraicSpace_yoneda B S hS U')).IsPerfect
      ((smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g)).obj E) := by
  exact RingedSite.IsPerfect.of_iso _
    (isPerfect_representedAffineDerivedAssociated_obj B S hS U' _ hK)
    (representedAffinePullIso B S hS g E hEq).symm

end Affine

section BasicOpen

variable {U : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]

/-- A basic open subscheme of an affine object of the site is affine. -/
instance isAffine_openSub_basicOpen (s : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :
    IsAffine ((BigFppfOver.toScheme B S hS).obj
      (openSub U (((BigFppfOver.toScheme B S hS).obj U).basicOpen s))) :=
  (isAffineOpen_top ((BigFppfOver.toScheme B S hS).obj U)).basicOpen s

omit [IsAffine ((BigFppfOver.toScheme B S hS).obj U)] in
/-- On the basic open `D(s)` of an affine `U`, the function `s` becomes a unit. -/
theorem isUnit_representedAffineCommRingCatHom_openSubHom
    (s : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :
    IsUnit ((representedAffineCommRingCatHom B S hS
      (openSubHom U (((BigFppfOver.toScheme B S hS).obj U).basicOpen s))).hom s) := by
  have hk : (BigFppfOver.toScheme B S hS).map (openSubHom U
      (((BigFppfOver.toScheme B S hS).obj U).basicOpen s)) ⁻¹ᵁ
      ((BigFppfOver.toScheme B S hS).obj U).basicOpen s = ⊤ := by
    rw [toScheme_map_openSubHom]
    exact Scheme.Opens.ι_preimage_self _
  exact RingedSpace.isUnit_of_isUnit_germ _ ⊤ _ fun z hz ↦
    (RingedSpace.mem_basicOpen _ _ z hz).1
      (((Scheme.preimage_basicOpen_top _ _).symm.trans hk).ge hz)

/-- **Perfectness on a basic open** ([Nee23, Lemmas 5.14, 5.17]): let `g : U' ⟶ U` be a morphism of
affine objects and `E ∈ D_qc(h_U)` whose sections `K = RΓ(E) ∈ D(R)` are pseudo-coherent and bounded
below.  If `Lg^*E` is perfect, then for every prime `q` of `R' = Γ(U')` there is `s ∈ R` outside
`q ∩ R` with `E` perfect on `D(s)`. -/
theorem exists_basicOpen_isPerfect {U' : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U')] (g : U' ⟶ U)
    (E : DerivedCategory (AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)))
    (hEq : QcohDerived B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ E)
    (hKpc : DCAG.PseudoCoherence.IsPseudoCoherent
      ((representedAffineDerivedSections B S hS U).obj E))
    (hKb : ∃ c : ℤ, ((representedAffineDerivedSections B S hS U).obj E).IsGE c)
    (hE : (smallEtaleRingedSite B S hS (yoneda.obj U')
      (isAlgebraicSpace_yoneda B S hS U')).IsPerfect
      ((smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g)).obj E))
    (q : Ideal Γ((BigFppfOver.toScheme B S hS).obj U', ⊤)) [q.IsPrime] :
    ∃ s : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤),
      s ∉ q.comap (representedAffineCommRingCatHom B S hS g).hom ∧
        (smallEtaleRingedSite B S hS
          (yoneda.obj (openSub U (((BigFppfOver.toScheme B S hS).obj U).basicOpen s)))
          (isAlgebraicSpace_yoneda B S hS _)).IsPerfect
          ((smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS
            (openSubHom U (((BigFppfOver.toScheme B S hS).obj U).basicOpen s)))).obj E) := by
  set K := (representedAffineDerivedSections B S hS U).obj E
  obtain ⟨s, hs, hKs⟩ := exists_away_isPerfect_of_isPerfect_baseChange
    (representedAffineCommRingCatHom B S hS g).hom q K hKpc hKb
    (isPerfect_sections_extension_of_isPerfect_pull B S hS g E hEq hE)
  refine ⟨s, hs, isPerfect_pull_of_isPerfect_sections_extension B S hS _ E hEq ?_⟩
  -- `R ⟶ Γ(D(s))` factors through `R_s`
  set φ := (representedAffineCommRingCatHom B S hS
    (openSubHom U (((BigFppfOver.toScheme B S hS).obj U).basicOpen s))).hom
  let ℓ := IsLocalization.Away.lift (S := Localization.Away s) s
    (isUnit_representedAffineCommRingCatHom_openSubHom B S hS s)
  have hℓ : ℓ.comp (algebraMap _ (Localization.Away s)) = φ :=
    IsLocalization.Away.lift_comp _ _
  have e := (totalDerivedExtensionScalarsComp.{u, u} (algebraMap _ (Localization.Away s)) ℓ).app K
  have h := DCAG.Perfect.isPerfect_derivedExtensionScalars.{u, u, u} ℓ _ hKs
  rw [hℓ] at e
  obtain ⟨P, a, b, h₁, h₂, h₃, h₄, ⟨i⟩⟩ := h
  exact ⟨P, a, b, h₁, h₂, h₃, h₄, ⟨e.symm ≪≫ i⟩⟩

end BasicOpen

section Sections

variable {U : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
  [IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)]

/-- **The sections of a pseudo-coherent, bounded below object on a Noetherian affine** (Stacks
066E): for `U` affine Noetherian and `E ∈ D_qc(h_U)` pseudo-coherent with `Hⁱ(E) = 0` for
`i < c`, the derived sections `RΓ(E) ∈ D(Γ(U))` are pseudo-coherent and lie in degrees `≥ c`:
their cohomology modules are the sections of the coherent sheaves `Hⁱ(E)` (AxiomMath's
`representedAffineDerivedSectionsHomologyIso`,
`moduleFinite_homology_representedAffineDerivedSections`),
finite over the Noetherian ring `Γ(U)` and zero above some degree. -/
theorem isPseudoCoherent_sections_and_isGE
    (E : DerivedCategory (AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)))
    (hEq : QcohDerived B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ E)
    (hEpc : (smallEtaleRingedSite B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)).IsPseudoCoherent E)
    (c : ℤ) (hEc : ∀ i : ℤ, i < c → IsZero ((DerivedCategory.homologyFunctor
      (AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj U)
        (isAlgebraicSpace_yoneda B S hS U)) i).obj E)) :
    DCAG.PseudoCoherence.IsPseudoCoherent
        ((representedAffineDerivedSections B S hS U).obj E) ∧
      ((representedAffineDerivedSections B S hS U).obj E).IsGE c := by
  set K := (representedAffineDerivedSections B S hS U).obj E
  have hN := isNoetherian_yoneda_of_isAffine B S hS (T := U)
  obtain ⟨⟨b, hb⟩, hcoh⟩ := (isPseudoCoherent_iff_isCoherent_homology
    ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ hN ⟨E, hEq⟩).1 hEpc
  have hiso := representedAffineDerivedSectionsHomologyIso B S hS U E hEq
  have hzero : ∀ i : ℤ, IsZero ((DerivedCategory.homologyFunctor _ i).obj E) →
      IsZero ((DerivedCategory.homologyFunctor
        (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) i).obj K) := fun i h ↦
    ((representedAffineSections B S hS U).map_isZero h).of_iso (hiso i)
  refine ⟨((DCAG.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology.{u, u}
    K 0
    Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)).2.1).2 ⟨⟨b, fun i hi ↦ hzero i (hb i hi)⟩,
      fun i ↦
        moduleFinite_homology_representedAffineDerivedSections B S hS U E hEq hcoh i⟩, ?_⟩
  exact (DerivedCategory.isGE_iff K c).2 fun i hi ↦ hzero i (hEc i hi)

end Sections

end DCAG.Perfectness
