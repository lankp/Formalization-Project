/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/GorensteinSchemes/DualizingInvertible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDualizingPair
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinSchemes.GlobalInvertible
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinSchemes.OverEquivInvertible
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinSchemes.PullbackIsoInvertible
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinSchemes.StructureSheafDualizing
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingModelSliceSite
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.GorensteinRingDualizing
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExtensionByZeroDerivedAdjunction
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.InternalHom.InvertibleDerivedSheafHomCounitOnASite
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TensorBifunctorIsoGeneral
import Preliminaries.ModulesOnSites.ExtensionByZeroUnitIso

/-!
# A scheme is Gorenstein exactly when its dualizing complex is invertible

Let `X` be a locally Noetherian scheme with a dualizing complex `K`.  Then `X` is Gorenstein if and
only if `K` is an invertible object of `D(𝒪_X)`.  Over an affine open `U` of a Gorenstein scheme,
`K` is the complex associated to a dualizing complex over the Gorenstein ring `Γ(X, U)`, and this
complex is invertible.

## Main results

* `DCAG.Duality.isInvertible_derivedTilde_of_isGorensteinRing`: the complex associated to a
  dualizing complex over a Noetherian Gorenstein ring is invertible.
* `DCAG.Duality.isInvertible_restrictD_of_isGorenstein`: the restriction of a dualizing complex to
  the slice site over an affine open is invertible.
* `DCAG.Duality.isInvertible_dualizingComplex_of_isGorenstein`: the dualizing complex of a
  Gorenstein scheme is invertible.
* `DCAG.Duality.isGorenstein_iff_isInvertible_dualizingComplex`: the equivalence.

## References

* [Stacks Project, Tag 0BFQ](https://stacks.math.columbia.edu/tag/0BFQ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open TopologicalSpace

universe u

namespace DCAG.Duality

attribute [local instance 10000] HasDerivedCategory.standard

/-- An invertible object stays invertible for a braided monoidal structure with an isomorphic tensor
bifunctor and an isomorphic unit. -/
private theorem isInvertible_of_curriedTensor_iso {C : Type*} [Category C]
    (M M' : MonoidalCategory C) (B : @BraidedCategory C _ M')
    (e : @curriedTensor C _ M ≅ @curriedTensor C _ M')
    (u : @tensorUnit C _ M.toMonoidalCategoryStruct ≅ @tensorUnit C _ M'.toMonoidalCategoryStruct)
    {K : C} (h : @MonoidalCategory.IsInvertible _ _ M K) :
    @MonoidalCategory.IsInvertible _ _ M' K :=
  @MonoidalCategory.isInvertible_of_tensorComparison_of_braided _ _ M _ _ M' B (𝟭 _)
    (fun A B ↦ (e.app A).app B) u _ h

/-! ### The affine case -/

/-- **The complex associated to a dualizing complex over a Noetherian Gorenstein ring `R` is an
invertible object of `D(𝒪_{Spec R})`.** -/
theorem isInvertible_derivedTilde_of_isGorensteinRing (R : CommRingCat.{u})
    [IsNoetherianRing R]
    [HasSheafify (Opens.grothendieckTopology (Spec R)) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology (Spec R)).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} (Spec R).sheaf).Additive]
    [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (Spec R).sheaf).obj M).Additive]
    [∀ (K₁ K₂ : CochainComplex
        (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} (Spec R).sheaf)) ℤ),
      HomologicalComplex.HasMapBifunctor K₁ K₂
        (DCAG.SheafOfModules.Tensor.sheafTensor (Spec R).sheaf) (ComplexShape.up ℤ)]
    (hR : Dualizing.IsGorensteinRing R)
    {ω : DerivedCategory (ModuleCat.{u} R)} (hω : Dualizing.IsDualizingComplex ω) :
    letI := DCAG.SheafOfModules.derivedMonoidalStructure (Spec R).sheaf
    MonoidalCategory.IsInvertible ((derivedTildeStructureSheafModules R).obj ω) := by
  let := DCAG.SheafOfModules.derivedMonoidalStructure (Spec R).sheaf
  let := DCAG.SheafOfModules.derivedSymmetricStructure (Spec R).sheaf
  have hA := (Dualizing.exists_isDualizingComplex_iff_regularModule.{u, u} (R : Type u) hR).mp
    ⟨ω, hω⟩
  obtain ⟨L, hL, ⟨e⟩⟩ := exists_isInvertible_tensor_iso_derivedTildeStandard R hA hω
  let eU : (derivedTildeStructureSheafModules R).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)) ≅
      𝟙_ (DerivedCategory (DCAG.SheafOfModules.StructureSheafModules (Spec R).sheaf)) :=
    ((tilde.functor R).mapDerivedCategorySingleFunctor 0).app (ModuleCat.of (R : Type u) R) ≪≫
      (DerivedCategory.singleFunctor
        (DCAG.SheafOfModules.StructureSheafModules (Spec R).sheaf) 0).mapIso tildeSelf
  exact MonoidalCategory.isInvertible_of_iso
    ((λ_ L).symm ≪≫ MonoidalCategory.whiskerRightIso eU.symm L ≪≫ e) hL

/-! ### The restriction to the slice site over an affine open -/

section Scheme

variable {X : Scheme.{u}}

/-- The complex on `Spec Γ(X, U)` associated to a dualizing complex over `Γ(X, U)` is invertible for
the monoidal structure of [Stacks, Tag 0FPT], for an affine open `U` of a Gorenstein scheme `X`. -/
private theorem isInvertible_derivedTilde_sections [AlgebraicGeometry.IsGorenstein X]
    (U : X.Opens) (hU : IsAffineOpen U) [IsNoetherianRing Γ(X, U)]
    {ω : DerivedCategory (ModuleCat.{u} Γ(X, U))} (hω : Dualizing.IsDualizingComplex ω) :
    @MonoidalCategory.IsInvertible _ _
      (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal (Spec Γ(X, U)).sheaf)
      ((derivedTildeStructureSheafModules Γ(X, U)).obj ω) :=
  isInvertible_of_curriedTensor_iso
    (DCAG.SheafOfModules.derivedMonoidalStructure (Spec Γ(X, U)).sheaf) _
    (DCAG.SheafOfModules.DerivedMonoidal.derivedSymmetric
      (Spec Γ(X, U)).sheaf).toBraidedCategory
    (DCAG.SheafOfModules.derivedTensorMonoidalIso (Spec Γ(X, U)).sheaf).symm
    (DCAG.SheafOfModules.DerivedMonoidal.canonicalUnitIso (Spec Γ(X, U)).sheaf).symm
    (isInvertible_derivedTilde_of_isGorensteinRing Γ(X, U) (isGorensteinRing_sections U hU) hω)

/-- **The restriction of a dualizing complex of a Gorenstein scheme to the slice site over an affine
open is invertible.** -/
theorem isInvertible_restrictD_of_isGorenstein [AlgebraicGeometry.IsGorenstein X]
    (K : DerivedCategory X.Modules) (hK : IsDualizingComplex K) (U : X.Opens)
    (hU : IsAffineOpen U) :
    letI := RingedSite.derivedTensorMonoidal
      ((DCAG.SheafOfModules.ringedSite X.sheaf).over U)
    MonoidalCategory.IsInvertible
      ((DCAG.Cohomology.SliceDerivedSheafHom.restrictD
        (DCAG.SheafOfModules.ringedSite X.sheaf) U).obj K) := by
  have : HasSheafify ((Opens.grothendieckTopology X).over U) AddCommGrpCat.{u} := inferInstance
  have : HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} := inferInstance
  let : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  obtain ⟨ω, hω, ⟨e⟩⟩ :=
    exists_isDualizingComplex_iso_overFunctor_of_isDualizingComplex U K hU hK
  have h1 := DCAG.SheafOfModules.PullbackIsoTensor.isInvertible_restrictFunctor hU.isoSpec.hom
    ((derivedTildeStructureSheafModules Γ(X, U)).obj ω) (isInvertible_derivedTilde_sections U hU hω)
  have h2 := @MonoidalCategory.isInvertible_of_iso _ _
    (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal
      (DCAG.SheafOfModules.OverEquivTensor.openRingSheaf X U)) _ _
    (((DCAG.Cohomology.PerfectComplexTriangles.mapDerivedCategoryCompIso
      (tilde.functor Γ(X, U)) (Scheme.Modules.restrictFunctor hU.isoSpec.hom)).app ω).symm ≪≫
        e.symm) h1
  have h3 := DCAG.SheafOfModules.OverEquivTensor.isInvertible_of_isInvertible_overEquiv X U _ h2
  exact isInvertible_of_curriedTensor_iso _ _
      (RingedSite.derivedTensorSymmetric
        ((DCAG.SheafOfModules.ringedSite X.sheaf).over U)).toBraidedCategory
      (DCAG.SheafOfModules.DerivedMonoidal.derivedTensorMonoidalIso
        (DCAG.SheafOfModules.OverEquivTensor.sliceRingSheaf X U)
        (DCAG.SheafOfModules.DerivedTensorProduct.toRingedSiteDerivedTensorProduct.{u, u + 1}
          (DCAG.SheafOfModules.canonicalDerivedTensorProduct
            ((DCAG.SheafOfModules.ringedSite X.sheaf).over U))))
      (DCAG.SheafOfModules.DerivedMonoidal.canonicalUnitIso
        (DCAG.SheafOfModules.OverEquivTensor.sliceRingSheaf X U)) h3

/-- **A dualizing complex of a Gorenstein scheme `X` is an invertible object of `D(𝒪_X)`.** -/
theorem isInvertible_dualizingComplex_of_isGorenstein [AlgebraicGeometry.IsGorenstein X]
    (K : DerivedCategory X.Modules) (hK : IsDualizingComplex K) :
    letI := Scheme.Modules.derivedMonoidal X
    MonoidalCategory.IsInvertible K := by
  have hY : (DCAG.SheafOfModules.ringedSite X.sheaf).J.CoversTop
      (fun V : X.affineOpens ↦ (V : X.Opens)) :=
    (Opens.coversTop_iff _ _).2 (TopologicalSpace.IsOpenCover.mk (iSup_affineOpens_eq_top X))
  have h := DCAG.Cohomology.SliceDerivedSheafHom.isInvertible_of_isInvertible_restriction
    (DCAG.SheafOfModules.ringedSite X.sheaf) hY K
    (fun V ↦ isInvertible_restrictD_of_isGorenstein K hK V V.2)
  exact isInvertible_of_curriedTensor_iso
      (RingedSite.derivedTensorMonoidal (DCAG.SheafOfModules.ringedSite X.sheaf)) _
      (Scheme.Modules.derivedSymmetric X).toBraidedCategory
      (DCAG.SheafOfModules.DerivedMonoidal.derivedTensorMonoidalIso X.sheaf
        (DCAG.SheafOfModules.DerivedTensorProduct.toRingedSiteDerivedTensorProduct.{u, u + 1}
          (DCAG.SheafOfModules.canonicalDerivedTensorProduct
            (DCAG.SheafOfModules.ringedSite X.sheaf)))).symm
      (DCAG.SheafOfModules.DerivedMonoidal.canonicalUnitIso X.sheaf).symm h

/-- **A locally Noetherian scheme with a dualizing complex `K` is Gorenstein if and only if `K` is
an invertible object of `D(𝒪_X)`** [Stacks, Tag 0BFQ (1)(a)]. -/
@[stacks 0BFQ "part (1)(a)"]
theorem isGorenstein_iff_isInvertible_dualizingComplex [IsLocallyNoetherian X]
    (K : DerivedCategory X.Modules) (hK : IsDualizingComplex K) :
    AlgebraicGeometry.IsGorenstein X ↔
      letI := Scheme.Modules.derivedMonoidal X
      MonoidalCategory.IsInvertible K :=
  ⟨fun _ ↦ isInvertible_dualizingComplex_of_isGorenstein K hK,
    isGorenstein_of_isInvertible_dualizingComplex K hK⟩

end Scheme

end DCAG.Duality

end
