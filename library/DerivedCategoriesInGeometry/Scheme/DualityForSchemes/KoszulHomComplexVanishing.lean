/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/KoszulHomComplexVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulQuotientAnnihilation
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulResolutionOfIdealSheaf
public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.InternalHomComplex
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedComposition
public import Preliminaries.CohomologyOfSheaves.InternalHom.ExtFromStrictlyPerfectResolution
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexVanishingDifferential
public import Preliminaries.DerivedCategories.ChainComplexAsCochainComplex
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.KoszulExteriorLocalBasis
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.RingedSpaceComorphism
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import SchemeTheory.Divisors.ClosedComposition
public import SchemeTheory.Divisors.FlatBaseChange
public import SchemeTheory.Divisors.KoszulRegularIdealSheaf.Algebra
public import SchemeTheory.Divisors.RegularOpenIndependence
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.MorphismsOfSchemes.DiagonalConormal.AffineDiagonal

/-!
# The Hom complex from the Koszul complex to the quotient has zero differential

Let `O♯` be a sheaf of commutative rings on a space, `φ : (O♯)ʳ ⟶ O♯` a morphism of sheaves of
modules with image `I`, and `K` its Koszul complex, read as a cochain complex. The coefficients of
the Koszul differential lie in `I`, which annihilates `O♯/I`; so the differential of `SheafHom^•(K,
O♯/I)` is zero.

## Main results

* `DCAG.RegularSequence.KoszulChainData.app_dNat_eq_zero`: a morphism from an exterior power of
  `(O♯)ʳ` to `O♯/I` kills the image of the Koszul differential.
* `DCAG.RegularSequence.KoszulChainData.app_chain_d_eq_zero`: the same in every integer degree of
  the chain complex.
* `DCAG.RegularSequence.KoszulChainData.sheafHomComplex_d_eq_zero`: the differential of
  `SheafHom^•(K, O♯/I)` is zero.

## References

* [Stacks Project, Tag 0BQY](https://stacks.math.columbia.edu/tag/0BQY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.RingedSite HomologicalComplex
open scoped ExteriorAlgebra

universe u

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {M N : _root_.SheafOfModules.{u} R}

/-- A morphism of sheaves of modules commutes with finite linear combinations of sections. -/
theorem app_sum_smul (g : M ⟶ N) (W : Cᵒᵖ) {ι : Type} [Fintype ι] (c : ι → R.obj.obj W)
    (z : ι → M.val.obj W) :
    g.val.app W (∑ k, c k • z k) = ∑ k, c k • g.val.app W (z k) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _

/-- A morphism of sheaves of modules kills a finite linear combination of sections if it kills each
term. -/
theorem app_sum_smul_eq_zero (β : M ⟶ N) (W : Cᵒᵖ) {ι : Type} [Fintype ι] (c : ι → R.obj.obj W)
    (z : ι → M.val.obj W) (h : ∀ k, c k • β.val.app W (z k) = 0) :
    β.val.app W (∑ k, c k • z k) = 0 := by
  rw [app_sum_smul]
  exact Finset.sum_eq_zero fun k _ ↦ h k

end DCAG.SheafOfModules

namespace DCAG.RegularSequence.KoszulChainData

open DCAG.SheafOfModules DCAG.ChainComplex

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}
  {r : ℕ}
  {A : SheafOfModules.TensorExteriorSymmetricAlgebras (Opens.grothendieckTopology ↥X)
    (koszulFreeSheaf Osharp r)}
  {φ : koszulFreeSheaf Osharp r ⟶
    SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X) Osharp)}
  (K : KoszulChainData.{u, u, u} A φ)

/-- A morphism to `O♯/I` kills the Koszul differential of a wedge of generators. -/
theorem app_dNat_exteriorBasisSection_eq_zero (n : ℕ) (U W : Opens ↥X) (j : W ⟶ U)
    (β : (A.exteriorPower n).over U ⟶ (koszulQuotient φ).over U)
    (i : Fin (n + 1) → Fin r) :
    β.val.app (op (Over.mk j))
      ((K.dNat n).val.app (op W) (exteriorBasisSection A W (n + 1) i)) = 0 := by
  rw [dNat_exteriorBasisSection K n W i]
  exact app_sum_smul_eq_zero β (op (Over.mk j)) _ _
    fun k ↦ mul_unitScalar_smul_koszulQuotient_eq_zero φ (op W) _ _ _

/-- A morphism to `O♯/I` kills the Koszul differential of a linear combination of wedges of
generators. -/
theorem app_dNat_sum_eq_zero (n : ℕ) (U W : Opens ↥X) (j : W ⟶ U)
    (β : (A.exteriorPower n).over U ⟶ (koszulQuotient φ).over U)
    (a : ↑(Set.powersetCard (Fin r) (n + 1)) → Osharp.obj.obj (op W)) :
    β.val.app (op (Over.mk j)) ((K.dNat n).val.app (op W)
      (∑ t, a t • exteriorBasisSection A W (n + 1) (wedgeIndex (n + 1) t))) = 0 := by
  rw [app_sum_smul (K.dNat n) (op W) a _]
  refine app_sum_smul_eq_zero β (op (Over.mk j)) a _ fun t ↦ ?_
  rw [app_dNat_exteriorBasisSection_eq_zero K n U W j β (wedgeIndex (n + 1) t)]
  exact smul_zero _

/-- A morphism to `O♯/I` kills the Koszul differential of a section on every open set on which the
section is a linear combination of wedges of generators. -/
theorem app_dNat_restrict_eq_zero (n : ℕ) (U : Opens ↥X)
    (β : (A.exteriorPower n).over U ⟶ (koszulQuotient φ).over U)
    (V : Opens ↥X) (i : V ⟶ U) (y : (A.exteriorPower (n + 1)).val.obj (op V))
    (W : Opens ↥X) (hWV : W ≤ V)
    (a : ↑(Set.powersetCard (Fin r) (n + 1)) → Osharp.obj.obj (op W))
    (ha : (A.exteriorPower (n + 1)).val.map (homOfLE hWV).op y =
      ∑ t, a t • exteriorBasisSection A W (n + 1) (wedgeIndex (n + 1) t)) :
    (koszulQuotient φ).val.map (homOfLE hWV).op
      (β.val.app (op (Over.mk i)) ((K.dNat n).val.app (op V) y)) = 0 := by
  have hnatβ : β.val.app (op (Over.mk (homOfLE hWV ≫ i)))
        ((A.exteriorPower n).val.map (homOfLE hWV).op ((K.dNat n).val.app (op V) y))
      = (koszulQuotient φ).val.map (homOfLE hWV).op
        (β.val.app (op (Over.mk i)) ((K.dNat n).val.app (op V) y)) :=
    PresheafOfModules.naturality_apply β.val
      (Over.homMk (homOfLE hWV) : Over.mk (homOfLE hWV ≫ i) ⟶ Over.mk i).op _
  have hnatd : (A.exteriorPower n).val.map (homOfLE hWV).op ((K.dNat n).val.app (op V) y)
      = (K.dNat n).val.app (op W) ((A.exteriorPower (n + 1)).val.map (homOfLE hWV).op y) :=
    (PresheafOfModules.naturality_apply (K.dNat n).val (homOfLE hWV).op y).symm
  rw [← hnatβ, hnatd, ha]
  exact app_dNat_sum_eq_zero K n U W (homOfLE hWV ≫ i) β a

/-- A morphism from an exterior power of `(O♯)ʳ` to `O♯/I` kills the image of the Koszul
differential. -/
theorem app_dNat_eq_zero (n : ℕ) (U : Opens ↥X)
    (β : (A.exteriorPower n).over U ⟶ (koszulQuotient φ).over U)
    (V : Opens ↥X) (i : V ⟶ U) (y : (A.exteriorPower (n + 1)).val.obj (op V)) :
    β.val.app (op (Over.mk i)) ((K.dNat n).val.app (op V) y) = 0 := by
  refine TopCat.Presheaf.section_ext
    (⟨(koszulQuotient φ).val.presheaf, (koszulQuotient φ).isSheaf⟩ :
      TopCat.Sheaf AddCommGrpCat.{u} X) V _ 0 fun x hx ↦ ?_
  obtain ⟨W, hWV, hxW, a, ha⟩ :=
    exists_restrict_eq_sum_smul_exteriorBasisSection A (n + 1) V hx y
  have hzero : (koszulQuotient φ).val.presheaf.map (homOfLE hWV).op
      (β.val.app (op (Over.mk i)) ((K.dNat n).val.app (op V) y)) = 0 :=
    app_dNat_restrict_eq_zero K n U β V i y W hWV a ha
  have hg := TopCat.Presheaf.germ_res_apply (koszulQuotient φ).val.presheaf (homOfLE hWV) x hxW
    (β.val.app (op (Over.mk i)) ((K.dNat n).val.app (op V) y))
  rw [hzero, map_zero] at hg
  rw [← hg]
  exact (map_zero _).symm

/-- The statement of `app_dNat_eq_zero` for modules that are equal to the exterior powers. -/
theorem app_dNat_eq_zero_transport (n : ℕ) (U : Opens ↥X)
    {M₀ M₁ : SheafOfModules.{u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp)}
    (h₀ : M₀ = A.exteriorPower n) (h₁ : M₁ = A.exteriorPower (n + 1))
    (β : M₀.over U ⟶ (koszulQuotient φ).over U) (δ : M₁ ⟶ M₀)
    (hδ : δ = eqToHom h₁ ≫ K.dNat n ≫ eqToHom h₀.symm)
    (V : Opens ↥X) (i : V ⟶ U) (y : M₁.val.obj (op V)) :
    β.val.app (op (Over.mk i)) (δ.val.app (op V) y) = 0 := by
  subst h₀
  subst h₁
  subst hδ
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact app_dNat_eq_zero K n U β V i y

/-- A morphism from a term of the Koszul chain complex to `O♯/I` kills the image of the differential
into that term. -/
theorem app_chain_d_eq_zero (U : Opens ↥X) (q q' : ℤ) (hq : q' = q + 1)
    (β : (K.chain.X q).over U ⟶ (koszulQuotient φ).over U)
    (V : Opens ↥X) (i : V ⟶ U) (y : (K.chain.X q').val.obj (op V)) :
    β.val.app (op (Over.mk i)) ((K.chain.d q' q).val.app (op V) y) = 0 := by
  rcases lt_or_ge q 0 with hneg | hpos
  · have h0 : (K.chain.d q' q).val.app (op V) y = 0 :=
      DCAG.SheafOfModules.section_eq_zero_of_isZero (K.isZero_chain_X_of_neg hneg) (op V) _
    rw [h0]
    exact map_zero _
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, q = ((m : ℕ) : ℤ) := ⟨q.toNat, by lia⟩
    obtain rfl : q' = ((m + 1 : ℕ) : ℤ) := by rw [hq]; push_cast; ring
    refine app_dNat_eq_zero_transport K m U (K.chain_X ((m : ℕ) : ℤ))
      (K.chain_X ((m + 1 : ℕ) : ℤ)) β _ ?_ V i y
    rw [← K.chain_d_natCast m]
    simp

section HomComplex

attribute [local instance] HasDerivedCategory.standard

variable [HasSheafify (Opens.grothendieckTopology ↥X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology ↥X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The differential of the internal Hom complex from the Koszul cochain complex to `O♯/I` is zero.
-/
theorem sheafHomComplex_d_eq_zero (n : ℤ) :
    (RingedSite.sheafHomComplex (DCAG.SheafOfModules.ringedSite Osharp)
        (asCochain K.chain)
        ((single (DCAG.SheafOfModules.StructureSheafModules Osharp)
          (ComplexShape.up ℤ) 0).obj (koszulQuotient.{u, u, u} φ))).obj.d n (n + 1) = 0 := by
  refine RingedSite.SheafHomComplex.d_eq_zero_of_single
    (DCAG.SheafOfModules.ringedSite Osharp) (koszulQuotient.{u, u, u} φ) _
    (fun U V i m p hp f y ↦ ?_) n
  exact app_chain_d_eq_zero K U (-(p + 1)) (-p) (by lia) _ V i y

end HomComplex

end DCAG.RegularSequence.KoszulChainData
