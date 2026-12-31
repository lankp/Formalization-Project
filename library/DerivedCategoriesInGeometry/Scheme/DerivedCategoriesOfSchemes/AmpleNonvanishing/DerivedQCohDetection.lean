/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleNonvanishing/DerivedQCohDetection.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDiagonalEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AmpleNonvanishing.DerivedTwistDetection
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AmpleNonvanishing.TwistedSectionChart
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SectionProduct.MulSecFormulaLeft
public import Preliminaries.MoreOnAlgebra.DerivedCategory.HomFromSingleNonzero
public import SchemeTheory.CohomologyOfSchemes.SectionEpiAffine.Basic

/-!
# The negative tensor powers of an ample module detect the zero object of `D_QCoh(𝒪_X)`

Let `X` be a scheme with affine diagonal and `L` an ample invertible `𝒪_X`-module. An object `K` of
`D(𝒪_X)` with quasi-coherent cohomology sheaves is zero if every morphism `L ^⊗ (-p)[-j] ⟶ K` with
`p ≥ 0` and `j : ℤ` vanishes. As `Hom(L ^⊗ (-p)[-j], K) = Hʲ(X, K ⊗^𝐋 L ^⊗ p)`, this is
[Stacks, Tag 0BQR].

## Main results

* `DCAG.SectionTensorFormula.whiskerRight_app_tensorSection`: the product of two sections is
  natural in the first factor.
* `DCAG.AmpleNonvanishingChart.exists_hom_tensorPowModule_neg_comp_ne_zero`: an epimorphism
  `Z ⟶ H ≠ 0` of quasi-coherent modules has a morphism `L ^⊗ (-p) ⟶ Z` with nonzero composite.
* `DCAG.AmpleNonvanishingChart.exists_iso_Q_obj_of_quasicoherent`: an object of `D_QCoh(𝒪_X)` is a
  complex of quasi-coherent modules, on a quasi-compact scheme with affine diagonal.
* `DCAG.AmpleNonvanishingChart.isZero_of_forall_hom_tensorPowModule_neg_eq_zero`: an object of
  `D_QCoh(𝒪_X)` without nonzero morphisms from the shifts of the negative powers of `L` is zero.

## References

* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 08DB](https://stacks.math.columbia.edu/tag/08DB)
* [Stacks Project, Tag 0BQR](https://stacks.math.columbia.edu/tag/0BQR)
-/

@[expose] public noncomputable section

attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category TopologicalSpace Opposite
open MonoidalCategory AlgebraicGeometry
open DCAG.SheafOfModules.TensorSheafification
open DCAG.SheafOfModules (sheafifyValIso)

universe w v u

namespace DCAG.SectionTensorFormula

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory

section Site

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {F F' : SheafOfModules.{w} (structureSheaf 𝒪 h𝒪)} (G : SheafOfModules.{w} (structureSheaf 𝒪 h𝒪))

end Site

section Scheme

attribute [local instance] DCAG.SheafInternalHom.schemeMonoidalCategory

variable {X : Scheme.{u}}

/-- The product of two sections is natural in the first factor. -/
theorem whiskerRight_app_tensorSection {F F' : X.Modules} (g : F ⟶ F') (G : X.Modules)
    {U : X.Opens} (m : Γ(F, U)) (n : Γ(G, U)) :
    (g ▷ G).app U (tensorSection F G m n) = tensorSection F' G (g.app U m) n :=
  congrArg (fun α ↦ α.app (op U) (m ⊗ₜ[Γ(X, U)] n))
    (toTensorSection_comp_whiskerRight_val X.presheaf (Scheme.ringCatIsSheaf X) G g)

end Scheme

end DCAG.SectionTensorFormula

namespace DCAG.AmpleNonvanishingChart

open DCAG.Ample DCAG.SectionTensorFormula
open DCAG.SectionExtension (resTop)

attribute [local instance] DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.SectionRingGeometric.schemeTensorRightAdditive

/-- Whiskering a morphism to the unit and then cancelling it by the right unitor commutes with a
morphism in the first variable. -/
theorem whiskerLeft_comp_rightUnitor_hom_comp {C : Type*} [Category C] [MonoidalCategory C]
    {F F' A : C} (e : A ⟶ 𝟙_ C) (π : F ⟶ F') :
    F ◁ e ≫ (ρ_ F).hom ≫ π = π ▷ A ≫ F' ◁ e ≫ (ρ_ F').hom := by
  rw [← whisker_exchange_assoc, rightUnitor_naturality]

variable {X : Scheme.{u}} (L : X.Modules) [IsInvertibleModule X L]

/-- The untwisting is natural in the target. -/
theorem homTensorPowModuleNegOfUnitHom_comp {F F' : X.Modules} (p : ℤ)
    (g : 𝟙_ X.Modules ⟶ F ⊗ tensorPowModule X L p) (π : F ⟶ F') :
    homTensorPowModuleNegOfUnitHom L F p g ≫ π =
      homTensorPowModuleNegOfUnitHom L F' p (g ≫ π ▷ tensorPowModule X L p) := by
  have key : (α_ F (tensorPowModule X L p) (tensorPowModule X L (-p))).hom ≫
      F ◁ (SheafOfModules.tensorPowMulNegIso X.presheaf
        (Scheme.ringCatIsSheaf X) L p).hom ≫ (ρ_ F).hom ≫ π =
      (π ▷ tensorPowModule X L p) ▷ tensorPowModule X L (-p) ≫
        (α_ F' (tensorPowModule X L p) (tensorPowModule X L (-p))).hom ≫
          F' ◁ (SheafOfModules.tensorPowMulNegIso X.presheaf
            (Scheme.ringCatIsSheaf X) L p).hom ≫ (ρ_ F').hom := by
    rw [associator_naturality_left_assoc]
    exact whisker_eq _ (whiskerLeft_comp_rightUnitor_hom_comp _ π)
  simp only [homTensorPowModuleNegOfUnitHom, DCAG.AmpleGlobalGeneration.twistCancelIso,
    Iso.trans_hom, Functor.map_comp, Category.assoc]
  exact congrArg (fun k ↦ (λ_ (tensorPowModule X L (-p))).inv ≫
    (MonoidalCategory.tensorRight (tensorPowModule X L (-p))).map g ≫ k) key

/-- Let `L` be an ample invertible `𝒪_X`-module and `π : Z ⟶ H` an epimorphism of quasi-coherent
`𝒪_X`-modules with `H ≠ 0`. Some morphism `L ^⊗ (-p) ⟶ Z`, `p ≥ 0`, has nonzero composite with `π`.
It is a step in the proof that the negative powers of `L` generate `D_QCoh(𝒪_X)` ([Stacks, Tag
0BQR]). -/
theorem exists_hom_tensorPowModule_neg_comp_ne_zero (hL : IsAmple X L) {Z H : X.Modules}
    [Z.IsQuasicoherent] [H.IsQuasicoherent] (π : Z ⟶ H) [Epi π] (hH : ¬ IsZero H) :
    ∃ (p : ℕ) (ψ : tensorPowModule X L (-(p : ℤ)) ⟶ Z), ψ ≫ π ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_point_not_isZero_stalk H hH
  obtain ⟨n, hn, s, haff, hxs⟩ :=
    DCAG.AmpleTheory.IsAmple.exists_affine_nonvanishingOpen X L hL x
  obtain ⟨t, ht⟩ := exists_section_ne_zero_of_isAffineOpen H _ haff x hxs hx
  obtain ⟨t', (ht' : π.app _ t' = t)⟩ :=
    DCAG.SectionEpiAffine.surjective_app_of_isAffineOpen X π _ haff t
  obtain ⟨p, σ, τ', hopen, heq⟩ :=
    DCAG.ModuleSectionExtension.exists_tensorPow_tensorSection_of_isAmple L hL Z hn s t'
  let g : 𝟙_ X.Modules ⟶ Z ⊗ tensorPowModule X L (p : ℤ) :=
    (DCAG.SectionRingGeometric.schemeGlobalSectionsAddEquiv X _).symm τ'
  refine ⟨p, homTensorPowModuleNegOfUnitHom L Z p g, ?_⟩
  rw [homTensorPowModuleNegOfUnitHom_comp]
  refine homTensorPowModuleNegOfUnitHom_ne_zero L H p _ fun h0 ↦ ht ?_
  have hτ : (π ▷ tensorPowModule X L (p : ℤ)).app ⊤ τ' = 0 := by
    have h2 : DCAG.SectionProduct.globalSection X _ g = τ' :=
      (DCAG.SectionRingGeometric.schemeGlobalSectionsAddEquiv X _).apply_symm_apply τ'
    have h1 := DCAG.SectionProduct.globalSection_comp _ _ g (π ▷ tensorPowModule X L (p : ℤ))
    rw [h0, h2] at h1
    exact h1.symm.trans (map_zero (DCAG.SectionRingGeometric.schemeGlobalSectionsAddEquiv X _))
  refine DCAG.SectionProduct.eq_zero_of_tensorSection_eq_zero H
    (tensorPowModule X L (p : ℤ)) σ (fun y hy ↦ by rwa [hopen] at hy) ?_
  have e1 := whiskerRight_app_tensorSection π (tensorPowModule X L (p : ℤ)) t'
    (resTop (DCAG.AmpleTheory.powNonvanishingOpen X L n s) σ)
  rw [← heq] at e1
  rw [← ht']
  refine e1.symm.trans ?_
  refine (PresheafOfModules.naturality_apply (π ▷ tensorPowModule X L (p : ℤ)).val
    (homOfLE (le_top : DCAG.AmpleTheory.powNonvanishingOpen X L n s ≤ ⊤)).op τ').trans ?_
  exact (congrArg _ hτ).trans (map_zero _)

/-! ### Complexes of quasi-coherent modules -/

open DCAG.AlgebraicGeometry.QuasicoherentDerived in
/-- On a quasi-compact scheme with affine diagonal, an object of `D_QCoh(𝒪_X)` is represented by a
complex of quasi-coherent modules. -/
theorem exists_iso_Q_obj_of_quasicoherent (X : Scheme.{u}) [CompactSpace X]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (K : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf))
    (hK : DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent X.ringCatSheaf) K) :
    ∃ D : CochainComplex X.Modules ℤ, (∀ i, (D.X i).IsQuasicoherent) ∧
      Nonempty (K ≅ DerivedCategory.Q.obj D) := by
  have := DCAG.DerivedQCoh.derivedQuasicoherentComparison_isEquivalence_of_affineDiagonal X
  let Φ := derivedQuasicoherentComparison.{u} X
  let Y := Φ.objPreimage ⟨K, hK⟩
  let F := DerivedCategory.Q.objPreimage Y
  let ι := (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι
  exact ⟨(ι.mapHomologicalComplex (ComplexShape.up ℤ)).obj F, fun i ↦ (F.X i).property,
    ⟨((DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι.mapIso
          (Φ.objObjPreimageIso ⟨K, hK⟩)).symm ≪≫
      ι.mapDerivedCategory.mapIso (DerivedCategory.Q.objObjPreimageIso Y).symm ≪≫
      ι.mapDerivedCategoryFactors.app F⟩⟩

/-! ### Morphisms out of the negative powers detect zero objects -/

/-- Let `X` be a scheme with affine diagonal, `L` an ample invertible `𝒪_X`-module and `K` an object
of `D(𝒪_X)` with quasi-coherent cohomology sheaves. If every morphism `L ^⊗ (-p)[-j] ⟶ K`, `p ≥ 0`,
`j : ℤ`, is zero, then `K` is zero. -/
theorem isZero_of_forall_hom_tensorPowModule_neg_eq_zero
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (hL : IsAmple X L) (K : DerivedCategory X.Modules)
    (hKQ : ∀ n : ℤ, ((DerivedCategory.homologyFunctor X.Modules n).obj K).IsQuasicoherent)
    (hvan : ∀ (p : ℕ) (j : ℤ) (φ : (DerivedCategory.singleFunctor X.Modules j).obj
      (tensorPowModule X L (-(p : ℤ))) ⟶ K), φ = 0) :
    IsZero K := by
  have : CompactSpace X := DCAG.Ample.IsAmpleForPowers.compactSpace hL
  obtain ⟨D, hD, ⟨e⟩⟩ := exists_iso_Q_obj_of_quasicoherent X K hKQ
  refine IsZero.of_iso ?_ e
  refine (DerivedCategory.isZero_iff_forall_isZero_homology _).2 fun j ↦ ?_
  by_contra hj
  have hH : ¬ IsZero (D.homology j) := fun h ↦
    hj (h.of_iso ((DerivedCategory.homologyFunctorFactors X.Modules j).app D))
  have : (D.homology j).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (((DerivedCategory.homologyFunctor X.Modules j).mapIso e) ≪≫
        (DerivedCategory.homologyFunctorFactors X.Modules j).app D) (hKQ j)
  have : (D.cycles j).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_isLimit_kernelFork
      (D.cyclesIsKernel j (j + 1) (by simp)) (hD j) (hD (j + 1))
  obtain ⟨p, ψ, hψ⟩ := exists_hom_tensorPowModule_neg_comp_ne_zero L hL (D.homologyπ j) hH
  refine DerivedCategory.homFromSingleOfCycles_ne_zero ψ hψ ?_
  exact ((Iso.comp_inv_eq e).1
    (hvan p j (DerivedCategory.homFromSingleOfCycles ψ ≫ e.inv))).trans zero_comp

end DCAG.AmpleNonvanishingChart
