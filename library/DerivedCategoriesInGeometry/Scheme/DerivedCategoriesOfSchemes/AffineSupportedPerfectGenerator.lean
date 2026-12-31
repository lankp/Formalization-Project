/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration/AffineSupportedPerfectGenerator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ExtFinitenessLeray
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.GlobalSections
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.OpenCover
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerived.QcqsPerfectIsCompact
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.DerivedPushforward.ProjectionFormulaQuasiCoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedDerivedModules
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaLocalizationOnTheBase
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.SectionsOnASubsingletonSpace
public import Preliminaries.CohomologyOfSheaves.FilteredComplexSpectralSequence.HypercohomologySpectralSequence
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Sheaf.SheafifyUnitIso
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic
public import Preliminaries.MoreOnAlgebra.Tor.CohomologyProduct
public import SchemeTheory.LimitsOfSchemes.PullbackSectionCalculus
public import SchemeTheory.LimitsOfSchemes.RestrictSections
public import SchemeTheory.MorphismsOfSchemes.Differentials.ExternalTensorProduct
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen

/-!
# Perfect generators with support on an affine scheme

Let `X` be an affine scheme and `T ⊆ X` a closed subset with quasi-compact complement.  There is a
perfect complex `K` supported on `T` such that a complex `F` with quasi-coherent cohomology
supported on `T` is zero if `Hom(K[n], F) = 0` for all `n`.  If `T` is the intersection of a closed
subset with the complement of a quasi-compact open `O`, the maps into such an `F` do not change on
restriction to `O`.

## Main results

* `DCAG.Duality.AffineSupportedGenerator.exists_isPerfect_detecting_of_isAffine`: the generator
  ([Stacks, Tag 0A9A], affine case).
* `DCAG.Duality.AffineSupportedGenerator.exists_isPerfect_bijective_restrict_of_isAffine`: the
  restriction to `O` (compare the proof of [Stacks, Tag 0AEC]).

## References

* [Stacks Project, Tag 0A9A](https://stacks.math.columbia.edu/tag/0A9A)
* [Stacks Project, Tag 0AEC](https://stacks.math.columbia.edu/tag/0AEC)
-/

-- The locally small derived categories, which are not global instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated AlgebraicGeometry

universe w w' u

namespace CategoryTheory

section Transport

variable {D₁ D₂ : Type*} [Category D₁] [Category D₂] [Preadditive D₁] [Preadditive D₂]
  [HasShift D₁ ℤ] [HasShift D₂ ℤ]

/-- Let `Φ : D₁ ⥤ D₂` commute with the shifts, let every object with property `P₂` be the image of
one with property `P₁`, and let `Φ` be injective on the maps from shifts of `K` to objects with
property `P₁`.  If the objects with property `P₁` without a nonzero map from a shift of `K` are
zero, then so are those with property `P₂` without a nonzero map from a shift of `Φ(K)`. -/
theorem isZero_of_forall_hom_eq_zero_of_functor (Φ : D₁ ⥤ D₂) [Φ.CommShift ℤ]
    [Φ.PreservesZeroMorphisms] (K : D₁) (P₁ : ObjectProperty D₁) (P₂ : ObjectProperty D₂)
    (hess : ∀ F, P₂ F → ∃ F₁, P₁ F₁ ∧ Nonempty (Φ.obj F₁ ≅ F))
    (hfaith : ∀ F₁, P₁ F₁ → ∀ (n : ℤ) (g : K⟦n⟧ ⟶ F₁), Φ.map g = 0 → g = 0)
    (hK : ∀ F₁, P₁ F₁ → (∀ (n : ℤ) (g : K⟦n⟧ ⟶ F₁), g = 0) → IsZero F₁)
    (F : D₂) (hF : P₂ F) (h : ∀ (n : ℤ) (g : (Φ.obj K)⟦n⟧ ⟶ F), g = 0) : IsZero F := by
  obtain ⟨F₁, hF₁, ⟨e⟩⟩ := hess F hF
  refine (Φ.map_isZero (hK F₁ hF₁ fun n g ↦ hfaith F₁ hF₁ n g ?_)).of_iso e.symm
  calc Φ.map g = (Φ.commShiftIso n).hom.app K ≫
        ((Φ.commShiftIso n).inv.app K ≫ Φ.map g ≫ e.hom) ≫ e.inv := by simp
    _ = 0 := by rw [h n ((Φ.commShiftIso n).inv.app K ≫ Φ.map g ≫ e.hom)]; simp

end Transport

/-- Let `R₀ ⋙ ε' ≅ ε ⋙ R` be a square of functors, and let `ε` and `R₀` be bijective on `A₀ ⟶ G₀`
and `ε'` on `R₀ A₀ ⟶ R₀ G₀`.  Then `R` is bijective on `A ⟶ G` for all `A ≅ ε A₀` and `G ≅ ε G₀`.
-/
theorem bijective_map_of_iso_comp {D₀ D₀' D D' : Type*} [Category D₀] [Category D₀']
    [Category D] [Category D'] (ε : D₀ ⥤ D) (ε' : D₀' ⥤ D') (R₀ : D₀ ⥤ D₀') (R : D ⥤ D')
    (σ : R₀ ⋙ ε' ≅ ε ⋙ R) {A₀ G₀ : D₀}
    (hε : Function.Bijective (fun x : A₀ ⟶ G₀ ↦ ε.map x))
    (hε' : Function.Bijective (fun x : R₀.obj A₀ ⟶ R₀.obj G₀ ↦ ε'.map x))
    (hR₀ : Function.Bijective (fun x : A₀ ⟶ G₀ ↦ R₀.map x)) {A G : D}
    (eA : ε.obj A₀ ≅ A) (eG : ε.obj G₀ ≅ G) :
    Function.Bijective (fun x : A ⟶ G ↦ R.map x) := by
  let α : (A₀ ⟶ G₀) → (A ⟶ G) := (eA.homCongr eG) ∘ fun x ↦ ε.map x
  have hα : Function.Bijective α := (eA.homCongr eG).bijective.comp hε
  let β : (A₀ ⟶ G₀) → (R.obj A ⟶ R.obj G) :=
    ((R.mapIso eA).homCongr (R.mapIso eG)) ∘ ((σ.app A₀).homCongr (σ.app G₀)) ∘
      (fun y ↦ ε'.map y) ∘ fun x ↦ R₀.map x
  have hβ : Function.Bijective β :=
    ((R.mapIso eA).homCongr (R.mapIso eG)).bijective.comp
      (((σ.app A₀).homCongr (σ.app G₀)).bijective.comp (hε'.comp hR₀))
  have hcomp : (fun x : A ⟶ G ↦ R.map x) ∘ α = β := by
    funext x
    have hnat : R.map (ε.map x) = σ.inv.app A₀ ≫ ε'.map (R₀.map x) ≫ σ.hom.app G₀ := by
      have := σ.hom.naturality x
      simp only [Functor.comp_obj, Functor.comp_map] at this
      rw [this, Iso.inv_hom_id_app_assoc]
    simp only [α, β, Function.comp_apply, Iso.homCongr_apply, Functor.map_comp, hnat,
      Functor.mapIso_inv, Functor.mapIso_hom, Iso.app_inv, Iso.app_hom, Category.assoc]
  rw [← Function.Bijective.of_comp_iff _ hα, hcomp]
  exact hβ

end CategoryTheory

namespace DCAG.Duality.AffineSupportedGenerator

open DCAG.Duality.OpenImmersion DCAG.Koszul.Truncation

/-! ### Support and open immersions -/

section Support

variable {A B : Scheme.{u}} (g : A ⟶ B) [IsOpenImmersion g]

/-- Let `g : A ⟶ B` be an open immersion with `g⁻¹(T) ⊆ S`.  The restriction to `A` of a complex
supported on `T` is supported on `S`. -/
theorem derivedSupported_derivedRestrict (T : Set B) (S : Set A)
    (hS : ∀ x : A, x ∉ S → g.base x ∉ T) (E : DerivedCategory B.Modules)
    (hE : derivedSupported B.ringCatSheaf T E) :
    derivedSupported A.ringCatSheaf S ((derivedRestrict g).obj E) := fun n x hx ↦
  (hE n (g.base x) (hS x hx)).of_iso
    (DCAG.Duality.OpenImmersion.stalkHomologyDerivedRestrictIso g E n x)

/-- A complex that is zero on the open `A` is supported on the complement of `A`. -/
theorem derivedSupported_compl_range_of_isZero (E : DerivedCategory B.Modules)
    (hE : IsZero ((derivedRestrict g).obj E)) :
    derivedSupported B.ringCatSheaf (Set.range g.base)ᶜ E := by
  intro n y hy
  simp only [Set.mem_compl_iff, not_not] at hy
  obtain ⟨x, rfl⟩ := hy
  have h1 : IsZero ((DerivedCategory.homologyFunctor A.Modules n).obj
      ((derivedRestrict g).obj E)) := (DerivedCategory.homologyFunctor A.Modules n).map_isZero hE
  exact IsZero.of_iso ((SheafOfModules.stalkAddCommGroupFunctor A.ringCatSheaf x).map_isZero h1)
    (DCAG.Duality.OpenImmersion.stalkHomologyDerivedRestrictIso g E n x).symm

end Support

/-- A complex supported on the empty set is zero. -/
theorem isZero_of_derivedSupported_empty {X : Scheme.{u}}
    (E : DerivedCategory X.Modules) (hE : derivedSupported X.ringCatSheaf ∅ E) : IsZero E :=
  DCAG.Duality.isZero_of_forall_isZero_homology E fun n ↦
    SheafOfModules.isZero_of_isZero_stalk _ _
      fun x ↦ hE n x (Set.notMem_empty x)

/-- A complex supported on the complement of the open `A` is zero on `A`. -/
theorem isZero_derivedRestrict_of_derivedSupported {A B : Scheme.{u}} (g : A ⟶ B)
    [IsOpenImmersion g] (T : Set B) (hT : ∀ x : A, g.base x ∉ T) (E : DerivedCategory B.Modules)
    (hE : derivedSupported B.ringCatSheaf T E) : IsZero ((derivedRestrict g).obj E) :=
  isZero_of_derivedSupported_empty _
    (derivedSupported_derivedRestrict g T ∅ (fun x _ ↦ hT x) E hE)

/-- An object `E` is right orthogonal to the shifts of `K` if and only if all maps from shifts of
`K` to `E` are zero. -/
theorem rightOrthogonal_singleton_iff {C : Type*} [Category C] [Preadditive C] [HasShift C ℤ]
    (K E : C) :
    ((singleton K).shiftClosure ℤ).rightOrthogonal E ↔ ∀ (n : ℤ) (g : K⟦n⟧ ⟶ E), g = 0 := by
  refine ⟨fun h n g ↦ h g ⟨K, n, Iso.refl _, ofObj_apply _ ()⟩, ?_⟩
  rintro h Z g ⟨W, n, e, hW⟩
  rw [singleton_iff] at hW
  subst hW
  rw [← cancel_epi e.inv, comp_zero]
  exact h n _

/-! ### The generator -/

/-- Let `Y` be affine and let `C` be the set of common zeros of the global sections `f₁, …, f_r`.
A point of `Y` is not in `C` if and only if its image in `Spec Γ(Y, ⊤)` lies in `D(f₁) ∪ ⋯ ∪
D(f_r)`. -/
theorem notMem_iff_isoSpec_mem_openComplement (Y : Scheme.{u}) [IsAffine Y] (C : Set Y)
    {r : ℕ} (f : Fin r → Γ(Y, ⊤)) (hf : ∀ x : Y, x ∉ C ↔ ∃ i, x ∈ Y.basicOpen (f i)) (x : Y) :
    x ∉ C ↔ Y.isoSpec.hom.base x ∈ (openComplement (A := Γ(Y, ⊤)) f : Set _) := by
  rw [hf x]
  simp only [openComplement, TopologicalSpace.Opens.coe_iSup, Set.mem_iUnion, SetLike.mem_coe]
  refine exists_congr fun i ↦ ?_
  have h := Scheme.preimage_basicOpen_top Y.isoSpec.hom ((Scheme.ΓSpecIso Γ(Y, ⊤)).inv (f i))
  have h2 : Y.isoSpec.hom.appTop ((Scheme.ΓSpecIso Γ(Y, ⊤)).inv (f i)) = f i := by
    rw [Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop]
    exact (Scheme.ΓSpecIso Γ(Y, ⊤)).inv_hom_id_apply (f i)
  rw [h2] at h
  exact (Set.ext_iff.mp (congrArg SetLike.coe h) x).symm

/-- A closed subset of an affine scheme with quasi-compact complement is the set of common zeros of
finitely many global sections. -/
private theorem exists_notMem_iff_exists_mem_basicOpen (Y : Scheme.{u}) [IsAffine Y] (C : Set Y)
    (hC : IsClosed C) (hCc : IsCompact Cᶜ) :
    ∃ (r : ℕ) (f : Fin r → Γ(Y, ⊤)), ∀ x : Y, x ∉ C ↔ ∃ i, x ∈ Y.basicOpen (f i) := by
  classical
  obtain ⟨s, hs, hseq⟩ := (isCompact_and_isOpen_iff_finite_and_eq_biUnion_basicOpen
    (X := Y) (U := Cᶜ)).mp ⟨hCc, hC.isOpen_compl⟩
  let : Fintype s := hs.fintype
  let eS : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  refine ⟨_, fun i ↦ (eS i).val, fun x ↦ ?_⟩
  rw [← Set.mem_compl_iff, hseq]
  simp only [Set.mem_iUnion, SetLike.mem_coe]
  exact ⟨fun ⟨g, hg, hx⟩ ↦ ⟨eS.symm ⟨g, hg⟩, by simpa using hx⟩,
    fun ⟨i, hx⟩ ↦ ⟨(eS i).val, (eS i).property, hx⟩⟩

/-- For an affine scheme `Y`, the derived categories of `Y` and of `Spec Γ(Y, ⊤)` are equivalent. -/
private def isoSpecDerivedEquivalence (Y : Scheme.{u}) [IsAffine Y] :
    DerivedCategory (Spec Γ(Y, ⊤)).Modules ≌ DerivedCategory Y.Modules := by
  let φ : Y ≅ Spec Γ(Y, ⊤) := Y.isoSpec
  let EM := DCAG.DerivedQCoh.modulesRestrictionEquivalence φ.symm
  have : EM.functor.Additive := DCAG.DerivedQCoh.modulesRestrictAlong_additive φ.hom
  have : PreservesFiniteLimits EM.functor :=
    DCAG.DerivedQCoh.modulesRestrictAlong_preservesFiniteLimits φ.hom
  have : PreservesFiniteColimits EM.functor :=
    DCAG.DerivedQCoh.modulesRestrictAlong_preservesFiniteColimits φ.hom
  have : EM.inverse.Additive := DCAG.DerivedQCoh.modulesRestrictAlong_additive φ.inv
  have : PreservesFiniteLimits EM.inverse :=
    DCAG.DerivedQCoh.modulesRestrictAlong_preservesFiniteLimits φ.inv
  have : PreservesFiniteColimits EM.inverse :=
    DCAG.DerivedQCoh.modulesRestrictAlong_preservesFiniteColimits φ.inv
  exact (CategoryTheory.Equivalence.mapDerivedCategory EM : _)

section Detecting

variable (Y : Scheme.{u}) [IsAffine Y] (C : Set Y) {r : ℕ} (f : Fin r → Γ(Y, ⊤))
  (hf : ∀ x : Y, x ∉ C ↔ ∃ i, x ∈ Y.basicOpen (f i))

/-- The Koszul complex of the `fᵢ`, as a complex on `Y`. -/
private abbrev koszulComplex : DerivedCategory Y.Modules :=
  (DCAG.DerivedQCoh.modulesRestrictAlong Y.isoSpec.hom).mapDerivedCategory.obj
    (koszulObject (A := Γ(Y, ⊤)) f)

include hf in
/-- If `F` on `Y` is supported on the common zeros `C` of the `fᵢ`, then the complex that it gives
on `Spec Γ(Y, ⊤)` is zero on `D(f₁) ∪ ⋯ ∪ D(f_r)`. -/
private theorem isZero_derivedRestrict_openComplement (F : DerivedCategory Y.Modules)
    (hF : derivedSupported Y.ringCatSheaf C F) :
    IsZero ((derivedRestrict (openComplement (A := Γ(Y, ⊤)) f).ι).obj
      ((DCAG.DerivedQCoh.modulesRestrictAlong Y.isoSpec.inv).mapDerivedCategory.obj F)) := by
  let φ : Y ≅ Spec Γ(Y, ⊤) := Y.isoSpec
  let W := openComplement (A := Γ(Y, ⊤)) f
  refine isZero_derivedRestrict_of_derivedSupported W.ι (W : Set _)ᶜ (fun x hx ↦ hx x.2) _ ?_
  refine derivedSupported_derivedRestrict φ.inv C (W : Set _)ᶜ (fun y hy ↦ ?_) F hF
  simp only [Set.mem_compl_iff, not_not] at hy
  rw [notMem_iff_isoSpec_mem_openComplement Y C f hf]
  exact (Scheme.inv_hom_apply φ y).symm ▸ hy

include hf in
/-- The Koszul complex of the `fᵢ` on `Y` is supported on their common zeros. -/
private theorem derivedSupported_restrict_koszulObject :
    derivedSupported Y.ringCatSheaf C (koszulComplex Y f) := by
  let W := openComplement (A := Γ(Y, ⊤)) f
  have hKS : derivedSupported (Spec Γ(Y, ⊤)).ringCatSheaf (Set.range W.ι.base)ᶜ
      (koszulObject (A := Γ(Y, ⊤)) f) :=
    derivedSupported_compl_range_of_isZero W.ι _
      (DCAG.Koszul.OpenComplement.isZero_derivedRestrict_koszulObject f)
  intro n x hx
  refine (hKS n (Y.isoSpec.hom.base x) ?_).of_iso
    (DCAG.Duality.OpenImmersion.stalkHomologyDerivedRestrictIso Y.isoSpec.hom _ n x)
  rw [Scheme.Opens.range_ι W]
  exact fun h ↦ h ((notMem_iff_isoSpec_mem_openComplement Y C f hf x).1 hx)

include hf in
/-- A complex on `Y` with quasi-coherent cohomology supported on the common zeros of the `fᵢ` is
zero if it has no nonzero map from a shift of the Koszul complex of the `fᵢ`. -/
private theorem isZero_of_forall_hom_restrict_koszulObject_eq_zero (F : DerivedCategory Y.Modules)
    (hFq : DerivedCategoryB.derivedCategoryB (A := Y.Modules)
      (SheafOfModules.isQuasicoherent Y.ringCatSheaf) F)
    (hFs : derivedSupported Y.ringCatSheaf C F)
    (h : ∀ (n : ℤ) (g : (koszulComplex Y f)⟦n⟧ ⟶ F), g = 0) : IsZero F := by
  let ED := isoSpecDerivedEquivalence Y
  let P₁ : ObjectProperty (DerivedCategory (Spec Γ(Y, ⊤)).Modules) := fun M ↦
    DerivedCategoryB.derivedCategoryB (A := (Spec Γ(Y, ⊤)).Modules)
      (SheafOfModules.isQuasicoherent (Spec Γ(Y, ⊤)).ringCatSheaf) M ∧
        IsZero ((derivedRestrict (openComplement (A := Γ(Y, ⊤)) f).ι).obj M)
  let P₂ : ObjectProperty (DerivedCategory Y.Modules) := fun F ↦
    DerivedCategoryB.derivedCategoryB (A := Y.Modules)
      (SheafOfModules.isQuasicoherent Y.ringCatSheaf) F ∧ derivedSupported Y.ringCatSheaf C F
  refine CategoryTheory.isZero_of_forall_hom_eq_zero_of_functor
    (DCAG.DerivedQCoh.modulesRestrictAlong Y.isoSpec.hom).mapDerivedCategory
    (koszulObject (A := Γ(Y, ⊤)) f) P₁ P₂ ?_ ?_ ?_ F ⟨hFq, hFs⟩ h
  · rintro F ⟨hq, hsupp⟩
    exact ⟨(DCAG.DerivedQCoh.modulesRestrictAlong Y.isoSpec.inv).mapDerivedCategory.obj F,
      ⟨DCAG.Duality.OpenImmersion.derivedCategoryB_derivedRestrict Y.isoSpec.inv F hq,
        isZero_derivedRestrict_openComplement Y C f hf F hsupp⟩, ⟨(ED.counitIso.app F : _)⟩⟩
  · intro F₁ _ n g hg
    exact ED.functor.map_injective (hg.trans (ED.functor.map_zero _ _).symm)
  · rintro F₁ ⟨hq, hres⟩ hK
    exact isZero_of_forall_hom_koszulObject_eq_zero f F₁ hq hres hK

end Detecting

/-- **A perfect generator with supports, the affine case** ([Stacks, Tag 0A9A]).  Let `Y` be an
affine scheme and `C ⊆ Y` a closed subset with quasi-compact complement.  There is a perfect complex
`K` supported on `C` such that every complex with quasi-coherent cohomology supported on `C` without
a nonzero map from a shift of `K` is zero. -/
theorem exists_isPerfect_detecting_of_isAffine (Y : Scheme.{u}) [IsAffine Y] (C : Set Y)
    (hC : IsClosed C) (hCc : IsCompact Cᶜ) :
    ∃ K : DerivedCategory Y.Modules,
      DCAG.Cohomology.PerfectComplexes.IsPerfect (X := Y.toRingedSpace) K ∧
      derivedSupported Y.ringCatSheaf C K ∧
      ∀ F : DerivedCategory Y.Modules,
        DerivedCategoryB.derivedCategoryB (A := Y.Modules)
          (SheafOfModules.isQuasicoherent Y.ringCatSheaf) F →
        derivedSupported Y.ringCatSheaf C F → (∀ (n : ℤ) (g : K⟦n⟧ ⟶ F), g = 0) → IsZero F := by
  obtain ⟨r, f, hf⟩ := exists_notMem_iff_exists_mem_basicOpen Y C hC hCc
  exact ⟨_, DCAG.DerivedQCoh.isPerfect_derivedRestrict_of_isOpenImmersion_of_model Y.isoSpec.hom _
      (@RingedSpace.isPerfect_Q_obj_of_isStrictlyPerfect _
        (Scheme.Modules.hasDerivedCategory (Spec Γ(Y, ⊤))) _
        (DCAG.AffineTilde.isStrictlyPerfect_tildeComplex_extend_seqComplex f)),
    derivedSupported_restrict_koszulObject Y C f hf,
    isZero_of_forall_hom_restrict_koszulObject_eq_zero Y C f hf⟩

/-! ### Restriction to a quasi-compact open -/

/-- Let `U ⊆ Y` be open and `T ⊆ Y` closed.  If `E` on `U` is supported on `T ∩ U`, then `Rj_* E`
is supported on `T`, for the inclusion `j` of `U`. -/
theorem derivedSupported_derivedPushforward {Y : Scheme.{u}} (U : Y.Opens) (T : Set Y)
    (hT : IsClosed T) (E : DerivedCategory U.toScheme.Modules)
    (hE : derivedSupported U.toScheme.ringCatSheaf (Subtype.val ⁻¹' T) E) :
    derivedSupported Y.ringCatSheaf T ((DCAG.Duality.derivedPushforward U.ι).obj E) := by
  refine DCAG.DerivedModel.derivedCategoryB_derivedPushforward_of_model U.ι.toLRSHom.toShHom
    (Scheme.Modules.hasDerivedCategory U.toScheme) (Scheme.Modules.hasDerivedCategory Y)
    (HasDerivedCategory.standard _) (HasDerivedCategory.standard _)
    (supportedModules U.toScheme.ringCatSheaf (Subtype.val ⁻¹' T))
    (supportedModules_isClosedUnderIsomorphisms _ _)
    (supportedModules Y.ringCatSheaf T) (supportedModules_isClosedUnderIsomorphisms _ _) ?_ E hE
  intro E₂ hE₂
  let := HasDerivedCategory.standard U.toScheme.Modules
  let := HasDerivedCategory.standard Y.Modules
  exact DCAG.DerivedQCoh.cohomologySupportedOn_derivedPushforward U T hT _
    ((DCAG.Duality.homotopyPushforward U.ι).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso U.toScheme.Modules (ComplexShape.up ℤ))) E₂ hE₂

/-- A complex on `Y` that is zero on the open `O` and supported on `T` is supported on `T ∖ O`. -/
private theorem derivedSupported_compl_inter {Y : Scheme.{u}} (O : Y.Opens) (T : Set Y)
    (M : DerivedCategory Y.Modules) (hM : IsZero ((derivedRestrict O.ι).obj M))
    (hT : derivedSupported Y.ringCatSheaf T M) :
    derivedSupported Y.ringCatSheaf ((O : Set Y)ᶜ ∩ T) M := by
  intro n x hx
  by_cases hxO : x ∈ O
  · refine derivedSupported_compl_range_of_isZero O.ι M hM n x ?_
    rw [Scheme.Opens.range_ι]
    exact fun h ↦ h hxO
  · exact hT n x fun h ↦ hx ⟨hxO, h⟩

/-- Let `K` be supported on `T ∖ O` such that a complex with quasi-coherent cohomology supported
there is zero if it has no nonzero map from a shift of `K`.  If `G` has quasi-coherent cohomology
supported on `T` and no nonzero map from a shift of `K`, then `G ≅ Rj_*(G|_O)`. -/
private theorem isIso_unit_app_of_forall_hom_eq_zero {Y : Scheme.{u}} (O : Y.Opens)
    [QuasiCompact O.ι] {T : Set Y} (hT : IsClosed T) {K : DerivedCategory Y.Modules}
    (hKs : derivedSupported Y.ringCatSheaf ((O : Set Y)ᶜ ∩ T) K)
    (hKdet : ∀ F : DerivedCategory Y.Modules,
      DerivedCategoryB.derivedCategoryB (A := Y.Modules)
        (SheafOfModules.isQuasicoherent Y.ringCatSheaf) F →
      derivedSupported Y.ringCatSheaf ((O : Set Y)ᶜ ∩ T) F →
      (∀ (n : ℤ) (g : K⟦n⟧ ⟶ F), g = 0) → IsZero F)
    {G : DerivedCategory Y.Modules}
    (hGq : DerivedCategoryB.derivedCategoryB (A := Y.Modules)
      (SheafOfModules.isQuasicoherent Y.ringCatSheaf) G)
    (hGs : derivedSupported Y.ringCatSheaf T G) (hG : ∀ (n : ℤ) (g : K⟦n⟧ ⟶ G), g = 0) :
    IsIso ((derivedRestrictPushforwardAdjunction O.ι).unit.app G) := by
  let adj := derivedRestrictPushforwardAdjunction O.ι
  obtain ⟨M, v, w, hTr⟩ := distinguished_cocone_triangle (adj.unit.app G)
  have hKO : IsZero ((derivedRestrict O.ι).obj K) :=
    isZero_derivedRestrict_of_derivedSupported O.ι _ (fun x hx ↦ hx.1 x.2) K hKs
  have hMO : IsZero ((derivedRestrict O.ι).obj M) :=
    Triangle.isZero₃_of_isIso₁ _ ((derivedRestrict O.ι).map_distinguished _ hTr)
      (isIso_map_unit_of_isIso_counit adj G inferInstance)
  have hRs : derivedSupported Y.ringCatSheaf T ((DCAG.Duality.derivedPushforward O.ι).obj
      ((derivedRestrict O.ι).obj G)) :=
    derivedSupported_derivedPushforward O T hT _
      (derivedSupported_derivedRestrict O.ι T _ (fun _ hx ↦ hx) G hGs)
  have hMs₂ : derivedSupported Y.ringCatSheaf T M :=
    ObjectProperty.ext_of_isTriangulatedClosed₃ (derivedSupported Y.ringCatSheaf T) _ hTr hGs hRs
  have hMs := derivedSupported_compl_inter O T M hMO hMs₂
  have hMq : DerivedCategoryB.derivedCategoryB (A := Y.Modules)
      (SheafOfModules.isQuasicoherent Y.ringCatSheaf) M :=
    AlgebraicGeometry.derivedCategoryB_obj₃_of_distTriang _ hTr hGq
      (AlgebraicGeometry.derivedCategoryB_derivedPushforward_of_qcqs O.ι _
        (DCAG.Duality.OpenImmersion.derivedCategoryB_derivedRestrict O.ι G hGq))
  have hMK : ∀ (n : ℤ) (g : K⟦n⟧ ⟶ M), g = 0 :=
    (rightOrthogonal_singleton_iff K M).1
      (ObjectProperty.ext_of_isTriangulatedClosed₃ _ _ hTr
        ((rightOrthogonal_singleton_iff K G).2 hG)
        (ObjectProperty.rightOrthogonal_shiftClosure_singleton_rightAdjoint_obj adj hKO _))
  exact (Triangle.isZero₃_iff_isIso₁ _ hTr).1 (hKdet M hMq hMs hMK)

/-- If the unit of an adjunction `L ⊣ R` is an isomorphism at `G`, then `L` is bijective on the maps
to `G`. -/
private theorem bijective_map_of_isIso_unit_app {C D : Type*} [Category C] [Category D] {L : C ⥤ D}
    {R : D ⥤ C} (adj : L ⊣ R) (A G : C) [IsIso (adj.unit.app G)] :
    Function.Bijective (fun x : A ⟶ G ↦ L.map x) := by
  have h : (fun x : A ⟶ G ↦ L.map x) = ⇑(((Iso.refl A).homCongr (asIso (adj.unit.app G))).trans
      (adj.homEquiv A (L.obj G)).symm) := by
    funext x
    simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp, asIso_hom]
    rw [Equiv.eq_symm_apply, Adjunction.homEquiv_unit]
    exact (adj.unit.naturality x).symm
  rw [h]
  exact Equiv.bijective _

/-- Let `Y` be affine, `O ⊆ Y` a quasi-compact open and `T ⊆ Y` closed, and let the complement of
`T ∖ O` be quasi-compact.  There is a perfect complex `K` supported on `T ∖ O` with this property:
if `G` has quasi-coherent cohomology supported on `T` and `Hom(K[n], G) = 0` for all `n`, then the
restriction `Hom(A, G) ⟶ Hom(A|_O, G|_O)` is bijective for every `A`. -/
theorem exists_isPerfect_bijective_restrict_of_isAffine (Y : Scheme.{u}) [IsAffine Y]
    (O : Y.Opens) (hO : IsCompact (O : Set Y)) (T : Set Y) (hT : IsClosed T)
    (hc : IsCompact ((O : Set Y)ᶜ ∩ T)ᶜ) :
    ∃ K : DerivedCategory Y.Modules,
      DCAG.Cohomology.PerfectComplexes.IsPerfect (X := Y.toRingedSpace) K ∧
      derivedSupported Y.ringCatSheaf ((O : Set Y)ᶜ ∩ T) K ∧
      ∀ G : DerivedCategory Y.Modules,
        DerivedCategoryB.derivedCategoryB (A := Y.Modules)
          (SheafOfModules.isQuasicoherent Y.ringCatSheaf) G →
        derivedSupported Y.ringCatSheaf T G → (∀ (n : ℤ) (g : K⟦n⟧ ⟶ G), g = 0) →
        ∀ A : DerivedCategory Y.Modules,
          Function.Bijective (fun x : A ⟶ G ↦ (derivedRestrict O.ι).map x) := by
  obtain ⟨K, hKp, hKs, hKdet⟩ := exists_isPerfect_detecting_of_isAffine Y ((O : Set Y)ᶜ ∩ T)
    (O.isOpen.isClosed_compl.inter hT) hc
  refine ⟨K, hKp, hKs, fun G hGq hGs hG A ↦ ?_⟩
  have : QuasiCompact O.ι := quasiCompact_opens_ι hO
  have := isIso_unit_app_of_forall_hom_eq_zero O hT hKs hKdet hGq hGs hG
  exact bijective_map_of_isIso_unit_app (derivedRestrictPushforwardAdjunction O.ι) A G

end DCAG.Duality.AffineSupportedGenerator

end
