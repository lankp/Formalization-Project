/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointPushforward/FinitePseudoCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.MoreMorphisms.PseudoCoherentMorphism.FiniteMorphism
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeAffineTransport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeBridge
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SchemeSheafPseudoCoherentHomQuasicoherent
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.DerivedInternalHomSheafHom
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExactAlongAnIsomorphism
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionAssociativity
public import Preliminaries.DerivedCategories.DerivedCategory.LeftDerivedOfExactFunctor
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.TorIndependentBaseChange

/-!
# The functor `R ℰom(f₊ 𝒪_Y, -)` for a finite pseudo-coherent morphism

Let `f : Y ⟶ X` be a finite pseudo-coherent morphism of schemes.  Then the functor
`R ℰom(f₊ 𝒪_Y, -) : D(𝒪_X) ⥤ D(f₊ 𝒪_Y)` carries `D⁺_QCoh(𝒪_X)` into `D⁺_QCoh(f₊ 𝒪_Y)`.

## Main results

* `AlgebraicGeometry.isGE_derivedHomSheaf_obj`: `R ℰom(f₊ 𝒪_Y, K)` is concentrated in degrees `≥ c`
  if `K` is, for every morphism `f`.
* `AlgebraicGeometry.derivedCategoryBPlus_derivedHomSheaf_obj`: `R ℰom(f₊ 𝒪_Y, K)` lies in
  `D⁺_QCoh(f₊ 𝒪_Y)` if `K` lies in `D⁺_QCoh(𝒪_X)`.

## References

* [Stacks Project, Tag 0AX2](https://stacks.math.columbia.edu/tag/0AX2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- The object `R ℰom(f₊ 𝒪_Y, K)` is concentrated in degrees `≥ c` if `K` is. -/
theorem isGE_derivedHomSheaf_obj (K : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf))
    (c : ℤ) (hK : K.IsGE c) : ((derivedHomSheaf f).obj K).IsGE c := by
  obtain ⟨adj⟩ := derivedRestriction_adj_derivedHomSheaf f
  refine (DerivedCategory.TStructure.t.isGE_iff_orthogonal (c - 1) c (sub_add_cancel c 1) _).2
    fun Z g hZ ↦ ?_
  let := restrictScalars_additive f
  let := restrictionPreservesFiniteLimits f.toRingCatSheafHom
  let := restrictScalars_preservesFiniteColimits f
  have hZ' : DerivedCategory.IsLE Z (c - 1) := hZ
  have hRZ : ((derivedRestrictionOfScalars f).obj Z).IsLE (c - 1) :=
    DCAG.Homology.isLE_mapDerivedCategory_obj
      (SheafOfModules.restrictScalars f.toRingCatSheafHom) Z (c - 1)
  have h0 : ∀ g₁ g₂ : (derivedRestrictionOfScalars f).obj Z ⟶ K, g₁ = g₂ := fun g₁ g₂ ↦ by
    rw [DerivedCategory.TStructure.t.zero_of_isLE_of_isGE g₁ (c - 1) c (sub_one_lt c) hRZ hK,
      DerivedCategory.TStructure.t.zero_of_isLE_of_isGE g₂ (c - 1) c (sub_one_lt c) hRZ hK]
  exact (adj.homEquiv Z K).symm.injective (h0 _ _)

/-- **The functor `R ℰom(f₊ 𝒪_Y, -)` of a finite pseudo-coherent morphism `f : Y ⟶ X` carries
`D⁺_QCoh(𝒪_X)` into `D⁺_QCoh(f₊ 𝒪_Y)`.** See also [Stacks, Tag 0AX2]. -/
theorem derivedCategoryBPlus_derivedHomSheaf_obj [IsFinite f] [PseudoCoherent f]
    (K : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf))
    (hK : DerivedCategoryB.derivedCategoryBPlus (SheafOfModules.isQuasicoherent X.ringCatSheaf)
      K) :
    DerivedCategoryB.derivedCategoryBPlus
      (SheafOfModules.isQuasicoherent (pushforwardRingCatSheaf f)) ((derivedHomSheaf f).obj K) := by
  refine ⟨?_, fun n ↦ ?_⟩
  · obtain ⟨n₀, hn₀⟩ := hK.1
    have hge : K.IsGE n₀ := (DerivedCategory.isGE_iff _ _).2 fun i hi ↦ hn₀ i hi
    have := isGE_derivedHomSheaf_obj f K n₀ hge
    exact ⟨n₀, fun n hn ↦ DerivedCategory.isZero_of_isGE _ n₀ n hn⟩
  · let := restrictScalars_additive f
    let := restrictionPreservesFiniteLimits f.toRingCatSheafHom
    let := restrictScalars_preservesFiniteColimits f
    obtain ⟨e, -⟩ := derivedHomSheaf_comp_derivedRestriction_iso f
    have hE := (pseudoCoherent_iff_isPseudoCoherent_pushforward_unit f).1 inferInstance
    have hq := derivedCategoryB_derivedSheafHom_of_isPseudoCoherent X _ K hE hK n
    have e' : (DerivedCategory.homologyFunctor (SheafOfModules.{u} X.ringCatSheaf) n).obj
        ((derivedRestrictionOfScalars f).obj ((derivedHomSheaf f).obj K)) ≅
          (SheafOfModules.restrictScalars f.toRingCatSheafHom).obj
            ((DerivedCategory.homologyFunctor
                (SheafOfModules.{u} (pushforwardRingCatSheaf f)) n).obj
              ((derivedHomSheaf f).obj K)) :=
      ((SheafOfModules.restrictScalars f.toRingCatSheafHom).mapDerivedCategoryHomologyIso n).app _
    refine (DCAG.AlgebraicGeometry.QcohLimits.affine_isQuasicoherent_restrictScalars_iff f
      ((DerivedCategory.homologyFunctor (SheafOfModules.{u} (pushforwardRingCatSheaf f)) n).obj
        ((derivedHomSheaf f).obj K))).1 ?_
    refine (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (((DerivedCategory.homologyFunctor _ n).mapIso
        (e.app K ≪≫ derivedInternalHomPushforwardObjIso f K)).symm ≪≫ e') hq

end AlgebraicGeometry
