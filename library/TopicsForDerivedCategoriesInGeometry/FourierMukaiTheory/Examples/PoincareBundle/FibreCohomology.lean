/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GroupScheme.PoincareSheaf
public import SchemeTheory.AlgebraicCurves.GenusCurve.RationalPointDegree
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.DualNumberSpectrum
public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Regular

/-!
# The cohomology of the fibres of the Poincaré sheaf

Let `A` be an abelian variety of dimension one over a field, with unit `e`.
The invertible sheaf `𝒪(b)` of a rational point `b` has `H⁰ = k` and `H¹ = 0`. The Poincaré sheaf
is trivial only over `e`: for a morphism `t : T ⟶ A` from a test scheme, its inverse image to
`T ×_k A` is trivial only if `t` is the constant `e` [Mum70, Section 13].

## Main results

* `DCAG.Examples.finrank_cohomologyOverField_unit_of_isAbelianVariety`: `H⁰(A, 𝒪_A) = k`.
* `DCAG.Examples.finrank_cohomologyOverField_zero_invertibleSheaf_ker_point`,
  `DCAG.Examples.finrank_cohomologyOverField_one_invertibleSheaf_ker_point`: the cohomology of
  `𝒪(b)`.
* `DCAG.Examples.eq_one_of_isTrivial_pullback_poincareSheaf`: `𝒫` is trivial only over `e`.
* `DCAG.Examples.not_isTrivial_pullback_poincareSheaf_of_ne_one`,
  `DCAG.Examples.not_isTrivial_pullback_point_poincareSheaf`: the cases of a tangent vector at `e`
  and of a rational point.

## References

* [Mum70] D. Mumford, *Abelian varieties*, Section 13
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry DCAG.Groupoids DCAG.Divisors
open DCAG.SheafOfModules (schemeTensor picardClass pullbackPicardClass)
open DCAG.AlgebraicGeometry
open scoped CategoryTheory.MonObj DualNumber TensorProduct

universe u

namespace DCAG.Examples

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]
  [AlgebraicGeometry.IsAbelianVariety k A] (hA : topologicalKrullDim A.left = 1)

/-- The global functions on an abelian variety are the constants. -/
instance instIsIsoAppTopOfIsAbelianVariety :
    IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ A.hom.appTop) :=
  isIso_globalSections_of_geometricallyIntegral k A.hom

/-- **`H⁰(A, 𝒪_A) = k`** for an abelian variety `A`. -/
theorem finrank_cohomologyOverField_unit_of_isAbelianVariety :
    Module.finrank k (cohomologyOverField k A.hom (SheafOfModules.unit A.left.ringCatSheaf) 0) =
      1 :=
  finrank_cohomologyOverField_unit_zero_eq_one A.hom

variable (b : 𝟙_ (Over (Spec (.of k))) ⟶ A)

/-- A rational point of an abelian variety is a closed immersion. -/
theorem isClosedImmersion_of_point : IsClosedImmersion b.left :=
  DCAG.AlgebraicGeometry.RelativeProjSeparated.isClosedImmersion_of_section A.hom b.left (Over.w b)

/-- Multiplication by an invertible global function, as an automorphism of a module. -/
def _root_.AlgebraicGeometry.globalSmulIso
    {X : Scheme.{u}} (r : Γ(X, ⊤)) (hr : IsUnit r) (M : X.Modules) : M ≅ M where
  hom := globalSmul r M
  inv := globalSmul (↑hr.unit⁻¹) M
  hom_inv_id := by
    rw [← globalSmul_mul, hr.mul_val_inv, globalSmul_one]
  inv_hom_id := by
    rw [← globalSmul_mul, hr.val_inv_mul, globalSmul_one]

omit [GrpObj A] [AlgebraicGeometry.IsAbelianVariety k A] in
/-- If `H⁰(X, M)` is one-dimensional, every global section of `M` is a constant multiple of any
nonzero one. -/
theorem exists_smul_eq_of_finrank_eq_one (M : A.left.Modules)
    (h : Module.finrank k (cohomologyOverField k A.hom M 0) = 1) {s : Γ(M, ⊤)} (hs : s ≠ 0)
    (t : Γ(M, ⊤)) :
    ∃ c : k, ((Scheme.ΓSpecIso (.of k)).inv ≫ A.hom.appLE ⊤ ⊤ (by simp)).hom c • s = t := by
  let e := (cohomologyOverFieldZeroLinearIso k A.hom M).toLinearEquiv
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (K := k) (e.symm s)
    (e.symm.map_ne_zero_iff.2 hs)).1 h (e.symm t)
  exact ⟨c, (congrArg (c • ·) (e.apply_symm_apply s)).symm.trans
    ((map_smul e c _).symm.trans ((congrArg e hc).trans (e.apply_symm_apply t)))⟩

include hA in
/-- A rational point of a one-dimensional abelian variety is an effective Cartier divisor. -/
theorem isEffectiveCartierDivisor_ker_point : IsEffectiveCartierDivisor b.left.ker :=
  have := smoothOfRelativeDimension_one_of_isAbelianVariety A hA
  AlgebraicGeometry.isEffectiveCartierDivisor_ker_section (f := A.hom) b.left (Over.w b)

include hA in
/-- The sheaf `𝒪(b)` of a rational point `b` has degree one. -/
theorem invertibleCurveDegree_invertibleSheaf_ker_point
    [DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatSheaf.2
      (invertibleSheaf' b.left.ker)] :
    invertibleCurveDegree k A.hom hA.le (invertibleSheaf' b.left.ker) = 1 := by
  have := smoothOfRelativeDimension_one_of_isAbelianVariety A hA
  have h0 : Module.finrank k (structureSheafCohomology A.hom 0) = 1 :=
    (structureSheafCohomologyIsoCohomologyOverField k A.hom 0).toLinearEquiv.finrank_eq.trans
      (finrank_cohomologyOverField_unit_of_isAbelianVariety A)
  have : IsReduced (𝟙_ (Over (Spec (.of k)))).left :=
    inferInstanceAs (IsReduced (Spec (.of k)))
  have : Subsingleton (𝟙_ (Over (Spec (.of k)))).left :=
    inferInstanceAs (Subsingleton (Spec (.of k)))
  have hb : b.left.ker = Scheme.IdealSheafData.vanishingIdeal
      ⟨{b.left (IsLocalRing.closedPoint k)},
        isClosed_singleton_of_section A.hom b.left (Over.w b)⟩ := by
    rw [Scheme.Hom.ker_eq_vanishingIdeal_closure_range]
    congr 1
    refine TopologicalSpace.Closeds.ext ?_
    change closure (Set.range b.left) = {b.left (IsLocalRing.closedPoint k)}
    rw [(Set.subsingleton_range b.left).eq_singleton_of_mem ⟨IsLocalRing.closedPoint k, rfl⟩]
    exact (isClosed_singleton_of_section A.hom b.left (Over.w b)).closure_eq
  have h := divisorInvertibleDegree_vanishingIdeal_of_section A.hom h0 b.left (Over.w b)
  rw [← hb] at h
  exact h

attribute [local instance] schemeModulesMonoidal schemeModulesSymmetric

include hA in
/-- `𝒪(b)` is invertible for a rational point `b`. -/
theorem isInvertible_invertibleSheaf_ker_point :
    DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatSheaf.2
      (invertibleSheaf' b.left.ker) :=
  have := isEffectiveCartierDivisor_ker_point A hA b
  DCAG.Divisors.isInvertible_invertibleSheaf_picard b.left.ker

include hA in
/-- `𝒪(-b)` is invertible for a rational point `b`. -/
theorem isInvertible_negativeTwist_ker_point :
    DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatSheaf.2
      (negativeTwist' b.left.ker) :=
  DCAG.Divisors.isInvertible_negativeTwist' _ (isEffectiveCartierDivisor_ker_point A hA b)

include hA in
/-- `𝒪(b) ⊗ 𝒪(-b) ≅ 𝒪`. -/
theorem isTrivial_tensor_negativeTwist_ker_point :
    DCAG.SheafOfModules.IsTrivial A.left.presheaf A.left.ringCatIsSheaf
      (schemeTensor A.left (invertibleSheaf' b.left.ker) (negativeTwist' b.left.ker)) :=
  have := isEffectiveCartierDivisor_ker_point A hA b
  have := DCAG.Divisors.isTensorInvertible_negativeTwist b.left.ker
  ⟨DCAG.SheafOfModules.Scheme.evaluationIso A.left (negativeTwist' b.left.ker)⟩

include hA in
/-- A rational point is not all of a one-dimensional abelian variety. -/
theorem support_ker_point_ne_univ : (b.left.ker.support : Set A.left) ≠ Set.univ := by
  intro h
  have := isClosedImmersion_of_point A b
  have huniv : (Set.univ : Set A.left) = Set.range b.left := by
    rw [← h, Scheme.Hom.support_ker]
    exact b.left.isClosedEmbedding.isClosed_range.closure_eq
  have : Subsingleton (𝟙_ (Over (Spec (.of k)))).left :=
    inferInstanceAs (Subsingleton (Spec (.of k)))
  have : Subsingleton A.left := Set.subsingleton_univ_iff.1
    (huniv ▸ Set.subsingleton_range b.left)
  have : Subsingleton (TopologicalSpace.IrreducibleCloseds A.left) :=
    ⟨fun V W ↦ TopologicalSpace.IrreducibleCloseds.ext <|
      (Subsingleton.eq_univ_of_nonempty V.isIrreducible.nonempty).trans
        (Subsingleton.eq_univ_of_nonempty W.isIrreducible.nonempty).symm⟩
  have : topologicalKrullDim A.left ≤ 0 := Order.krullDim_nonpos_of_subsingleton
  rw [hA] at this
  exact absurd this (by decide)

include hA in
/-- The canonical section of `𝒪(b)` is not zero: else the zero scheme `b` of it would be all of
`A`. -/
theorem canonicalSection_ker_point_ne_zero [IsEffectiveCartierDivisor b.left.ker] :
    (canonicalSection' b.left.ker).eval (op ⊤) ≠ 0 := by
  intro h
  have := isInvertible_invertibleSheaf_ker_point A hA b
  have : DCAG.SheafOfModules.IsInvertible A.left.sheaf.obj A.left.ringCatSheaf.property
      (invertibleSheaf' b.left.ker) := isInvertible_invertibleSheaf_ker_point A hA b
  have hbot : AlgebraicGeometry.zeroScheme A.left (invertibleSheaf' b.left.ker) 0 = ⊥ := by
    refine le_bot_iff.1 fun U ↦ (Scheme.IdealSheafData.ideal_ofIdeals_le _ U).trans
      (Ideal.span_le.2 ?_)
    rintro a ⟨φ, rfl⟩
    simp
  have hD : b.left.ker = ⊥ :=
    (zeroScheme_canonicalSection b.left.ker).symm.trans
      ((congrArg (AlgebraicGeometry.zeroScheme A.left (invertibleSheaf' b.left.ker)) h).trans hbot)
  refine support_ker_point_ne_univ A hA b ?_
  rw [hD, Scheme.IdealSheafData.support_bot]
  exact TopologicalSpace.Closeds.coe_top

include hA in
/-- The sheaf `𝒪(-b)` of a rational point `b` has degree minus one. -/
theorem invertibleCurveDegree_negativeTwist_ker_point
    [DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatSheaf.2
      (negativeTwist' b.left.ker)] :
    invertibleCurveDegree k A.hom hA.le (negativeTwist' b.left.ker) = -1 := by
  have := isInvertible_invertibleSheaf_ker_point A hA b
  obtain ⟨e⟩ := isTrivial_tensor_negativeTwist_ker_point A hA b
  have : DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatSheaf.2
      (schemeTensor A.left (invertibleSheaf' b.left.ker) (negativeTwist' b.left.ker)) :=
    DCAG.SheafOfModules.isInvertible_schemeTensor _ _ _
      (isInvertible_invertibleSheaf_ker_point A hA b) (isInvertible_negativeTwist_ker_point A hA b)
  have h :=
    AlgebraicGeometry.invertibleCurveDegree_tensorSheaf_eq_add_of_topologicalKrullDim_le_one k
      A.hom hA.le (invertibleSheaf' b.left.ker) (negativeTwist' b.left.ker) (hLM := this)
  have h0 : invertibleCurveDegree k A.hom hA.le
      (schemeTensor A.left (invertibleSheaf' b.left.ker) (negativeTwist' b.left.ker)) = 0 := by
    have := Scheme.Modules.isInvertible_unit A.left
    exact (invertibleCurveDegree_eq_of_iso k A.hom hA.le
      (L' := SheafOfModules.unit A.left.ringCatSheaf) e).trans
      (invertibleCurveDegree_unit_eq_zero k A.hom hA.le)
  have h1 := invertibleCurveDegree_invertibleSheaf_ker_point A hA b
  change invertibleCurveDegree k A.hom hA.le
    (schemeTensor A.left (invertibleSheaf' b.left.ker) (negativeTwist' b.left.ker)) = _ at h
  have h2 := h.symm.trans h0
  rw [h1] at h2
  lia

/-- An invertible sheaf of negative degree has no nonzero section. -/
theorem hom_unit_eq_zero_of_degree_neg (N : A.left.Modules)
    [DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatSheaf.2 N]
    (hdeg : invertibleCurveDegree k A.hom hA.le N < 0) (φ : 𝟙_ A.left.Modules ⟶ N) : φ = 0 := by
  have := isCurve_of_isAbelianVariety A hA
  have := smooth_of_isAbelianVariety k A
  have := smoothOfRelativeDimension_one_of_isCurve k A.hom
  have := isIntegral_of_finrank_eq_one A.hom
    ((structureSheafCohomologyIsoCohomologyOverField k A.hom 0).toLinearEquiv.finrank_eq.trans
      (finrank_cohomologyOverField_unit_of_isAbelianVariety A))
  by_contra h
  have hs : ((N.unitHomEquiv φ).eval (op ⊤)) ≠ 0 := by
    intro h0
    refine h (N.unitHomEquiv.injective (PresheafOfModules.sections_ext _ _ fun U ↦ ?_))
    rw [← PresheafOfModules.sections_property _ (homOfLE (le_top : U.unop ≤ ⊤)).op]
    exact (congrArg (N.val.map (homOfLE (le_top : U.unop ≤ ⊤)).op) h0).trans (map_zero _)
  have hN : DCAG.SheafOfModules.IsInvertible A.left.sheaf.obj A.left.ringCatSheaf.property N := ‹_›
  obtain ⟨t⟩ := isTrivial_of_invertibleCurveDegree_nonpos k A.hom hA.le N _ hs hdeg.le
  have := Scheme.Modules.isInvertible_unit A.left
  have h1 := (invertibleCurveDegree_eq_of_iso k A.hom hA.le
    (L' := SheafOfModules.unit A.left.ringCatSheaf) t).trans
    (invertibleCurveDegree_unit_eq_zero k A.hom hA.le)
  exact hdeg.ne h1

include hA in
/-- There is no nonzero morphism `𝒪(b) ⟶ 𝒪`: it would give a nonzero section of `𝒪(-b)`. -/
theorem hom_invertibleSheaf_ker_point_unit_eq_zero
    (φ : (show A.left.Modules from invertibleSheaf' b.left.ker) ⟶ 𝟙_ A.left.Modules) :
    φ = 0 := by
  let L : A.left.Modules := invertibleSheaf' b.left.ker
  let N : A.left.Modules := negativeTwist' b.left.ker
  obtain ⟨i⟩ := isTrivial_tensor_negativeTwist_ker_point A hA b
  let j : (L ⊗ N : A.left.Modules) ≅ 𝟙_ A.left.Modules := i
  have hinv := isInvertible_negativeTwist_ker_point A hA b
  have hdeg := invertibleCurveDegree_negativeTwist_ker_point A hA b
  have hψ : j.inv ≫ (β_ L N).hom ≫ N ◁ φ ≫ (ρ_ N).hom = 0 :=
    hom_unit_eq_zero_of_degree_neg A hA N (hdeg.trans_lt (by decide)) _
  have hN : N ◁ φ = 0 := by
    rw [← cancel_epi (β_ L N).hom, ← cancel_epi j.inv, ← cancel_mono (ρ_ N).hom]
    simpa using hψ
  let E := CategoryTheory.Equivalence.mk (tensorLeft L) (tensorLeft N)
    ((leftUnitorNatIso _).symm ≪≫ (curriedTensor _).mapIso (j.symm ≪≫ β_ L N) ≪≫
      tensorLeftTensor N L)
    ((tensorLeftTensor L N).symm ≪≫ (curriedTensor _).mapIso j ≪≫ leftUnitorNatIso _)
  have : (tensorLeft N).IsEquivalence := E.isEquivalence_inverse
  exact (tensorLeft N).map_injective (hN.trans ((tensorLeft N).map_zero _ _).symm)

/-- **The dualizing sheaf of a one-dimensional abelian variety is trivial.** It is invertible, of
degree `2g - 2 = 0`, and has `g = 1` global sections. -/
theorem nonempty_unit_iso_dualizingSheaf (hA : topologicalKrullDim A.left = 1) :
    Nonempty (DCAG.Duality.dualizingSheafOverField A.hom ≅ 𝟙_ A.left.Modules) := by
  have := isCurve_of_isAbelianVariety A hA
  have := smooth_of_isAbelianVariety k A
  have := smoothOfRelativeDimension_one_of_isCurve k A.hom
  have h0 := LinearEquiv.finrank_eq
    (structureSheafCohomologyIsoCohomologyOverField k A.hom 0).toLinearEquiv |>.trans
    (finrank_cohomologyOverField_unit_of_isAbelianVariety A)
  have := isIntegral_of_finrank_eq_one A.hom h0
  have := connectedSpace_of_finrank_eq_one A.hom h0
  have : IsGorenstein A.left :=
    isGorenstein_of_isRegular _ (isRegular_of_smooth_over_field A.hom)
  have := AlgebraicGeometry.isInvertible_dualizingSheafOverField_of_connectedSpace k A.hom hA
  have hg := genus_eq_one_of_isAbelianVariety A hA
  have hpos : 0 < Module.finrank k
      (cohomologyOverField k A.hom (DCAG.Duality.dualizingSheafOverField A.hom) 0) := by
    rw [DCAG.Duality.finrank_cohomologyOverField_zero_dualizingSheafOverField A.hom hA.le, hg]
    exact Nat.one_pos
  have : DCAG.SheafOfModules.IsInvertible A.left.sheaf.obj A.left.ringCatSheaf.property
      (DCAG.Duality.dualizingSheafOverField A.hom) := this
  obtain ⟨s, hs⟩ := exists_section_of_finrank_pos k A.hom _ hpos
  have hdeg := AlgebraicGeometry.invertibleCurveDegree_dualizingSheafOverField_of_isInvertible
    k A.hom hA.le
  obtain ⟨t⟩ := isTrivial_of_invertibleCurveDegree_nonpos k A.hom hA.le _ s hs
    (hdeg.le.trans (by rw [hg]; decide))
  exact ⟨t⟩

include hA in
/-- **`H¹(A, 𝒪(b)) = 0`** for a rational point `b`, by Serre duality. -/
theorem finrank_cohomologyOverField_one_invertibleSheaf_ker_point :
    Module.finrank k (cohomologyOverField k A.hom (invertibleSheaf' b.left.ker) 1) = 0 := by
  let F : A.left.Modules := invertibleSheaf' b.left.ker
  change Module.finrank k (cohomologyOverField k A.hom F 1) = 0
  have : DCAG.SheafOfModules.IsInvertible A.left.sheaf.obj A.left.ringCatSheaf.property F :=
    isInvertible_invertibleSheaf_ker_point A hA b
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have hc := DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible A.left F
  obtain ⟨t⟩ := nonempty_unit_iso_dualizingSheaf A hA
  let := modulesLinearOverField k A.hom
  have e := DCAG.Duality.homDualizingSheafLinearEquiv A.hom hA.le F
    (AlgebraicGeometry.isQuasicoherent_of_isInvertible (L := F))
  have : Subsingleton (F ⟶ DCAG.Duality.dualizingSheafOverField A.hom) :=
    ⟨fun φ ψ ↦ (cancel_mono t.hom).1 <|
      (hom_invertibleSheaf_ker_point_unit_eq_zero A hA b (φ ≫ t.hom)).trans
        (hom_invertibleSheaf_ker_point_unit_eq_zero A hA b (ψ ≫ t.hom)).symm⟩
  have := finiteDimensional_cohomologyOverField_of_isProper k A.hom F 1
  have : Subsingleton (Module.Dual k (cohomologyOverField k A.hom F 1)) :=
    e.symm.toEquiv.subsingleton
  exact Subspace.dual_finrank_eq.symm.trans Module.finrank_zero_of_subsingleton

include hA in
/-- **`H⁰(A, 𝒪(b))` is one-dimensional** for a rational point `b`. -/
theorem finrank_cohomologyOverField_zero_invertibleSheaf_ker_point :
    Module.finrank k (cohomologyOverField k A.hom (invertibleSheaf' b.left.ker) 0) = 1 := by
  have := isInvertible_invertibleSheaf_ker_point A hA b
  have h := finrank_sub_finrank_eq_invertibleCurveDegree_add_genus k A.hom hA.le
    (invertibleSheaf' b.left.ker)
  rw [finrank_cohomologyOverField_one_invertibleSheaf_ker_point A hA b,
    invertibleCurveDegree_invertibleSheaf_ker_point A hA b,
    genus_eq_one_of_isAbelianVariety A hA] at h
  lia

/-! ### Triviality over a test scheme -/

/-- The spectrum of the dual numbers, over `k`. -/
abbrev dualNumberOver (k : Type u) [Field k] : Over (Spec (.of k)) := Over.mk (dualNumberHom k)

/-- If `s` generates `M` over `R`, then every element of `S ⊗_R M` has the form `r ⊗ s`. -/
theorem _root_.TensorProduct.exists_tmul_eq_of_forall_exists_smul_eq
    {R S M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] {s : M} (hs : ∀ a : M, ∃ c : R, c • s = a)
    (x : S ⊗[R] M) : ∃ r : S, r ⊗ₜ[R] s = x := by
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    obtain ⟨c, rfl⟩ := hs a
    exact ⟨c • r, TensorProduct.smul_tmul _ _ _⟩
  | add x y hx hy =>
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨r', rfl⟩ := hy
    exact ⟨r + r', TensorProduct.add_tmul _ _ _⟩

/-- The inverse image of a global section, given by the unit of the adjunction. -/
theorem _root_.AlgebraicGeometry.pullbackGlobalSections_eq_pullbackUnitSections
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Y.Modules) (s : Γ(F, ⊤)) :
    pullbackGlobalSections f F s = SectionsBaseChange.pullbackUnitSections f F ⊤ s := by
  change ((Scheme.Modules.pullback f).obj F).presheaf.map
    (eqToHom (rfl : (⊤ : X.Opens) = ⊤)).op (SectionsBaseChange.pullbackUnitSections f F ⊤ s) = _
  simp

/-- Every global section of the pullback of a module `F` with `H⁰(A, F) = k · s` to `T ×_k A`, for
`T` affine over `k`, is a multiple of the pullback of `s` by a function on `T`. -/
theorem exists_smul_pullbackGlobalSections (T : Over (Spec (.of k))) [IsAffine T.left]
    (F : A.left.Modules) [F.IsQuasicoherent]
    (hF : Module.finrank k (cohomologyOverField k A.hom F 0) = 1) {s : Γ(F, ⊤)} (hs : s ≠ 0)
    (u : Γ((Scheme.Modules.pullback (snd T A).left).obj F, ⊤)) :
    ∃ r : Γ(T.left, ⊤), u = (fst T A).left.appTop r •
      pullbackGlobalSections (snd T A).left F s := by
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : QuasiSeparatedSpace A.left := quasiSeparatedSpace_of_quasiSeparated A.hom
  have H : IsPullback (snd T A).left (fst T A).left A.hom T.hom :=
    (IsPullback.of_hasPullback T.hom A.hom).flip
  let := SectionsBaseChange.baseAlgebra T.hom
  let := SectionsBaseChange.baseModule A.hom F ⊤
  let := SectionsBaseChange.baseModule ((snd T A).left ≫ A.hom)
    ((Scheme.Modules.pullback (snd T A).left).obj F) ⊤
  let := SectionsBaseChange.baseModule (fst T A).left
    ((Scheme.Modules.pullback (snd T A).left).obj F) ⊤
  let := SectionsBaseChange.baseTower H ((Scheme.Modules.pullback (snd T A).left).obj F) ⊤
  obtain ⟨E, hE⟩ := SectionsBaseChange.exists_linearEquiv_sections_baseChange H F
  have hspan (a : Γ(F, ⊤)) : ∃ c : Γ(Spec (.of k), ⊤), c • s = a := by
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one A F hF hs a
    exact ⟨(Scheme.ΓSpecIso (.of k)).inv c, hc⟩
  obtain ⟨r, hr⟩ := TensorProduct.exists_tmul_eq_of_forall_exists_smul_eq hspan (E.symm u)
  refine ⟨r, ?_⟩
  rw [← E.apply_symm_apply u, ← hr, hE, SectionsBaseChange.pullbackSectionsHom_top,
    pullbackGlobalSections_eq_pullbackUnitSections]
  have h3 : ((fst T A).left.appLE ⊤ ⊤ le_top).hom r = (fst T A).left.appTop r :=
    congrArg (fun φ : Γ(T.left, ⊤) ⟶ Γ((T ⊗ A).left, ⊤) ↦ φ.hom r)
      ((fst T A).left.appLE_eq_app (U := ⊤))
  let y : Γ((Scheme.Modules.pullback (snd T A).left).obj F, ⊤) :=
    SectionsBaseChange.pullbackUnitSections (snd T A).left F ⊤ s
  exact congrArg (· • y) h3

/-- A section of the form `r • s` with `r` nilpotent vanishes everywhere. -/
theorem _root_.AlgebraicGeometry.mem_support_zeroScheme_smul_of_isNilpotent
    {X : Scheme.{u}} {M : X.Modules}
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M] {r : Γ(X, ⊤)}
    (hr : IsNilpotent r) (s : Γ(M, ⊤)) (x : X) :
    x ∈ (AlgebraicGeometry.zeroScheme X M (r • s)).support := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hxU,
    Scheme.mem_zeroLocus_iff]
  intro f hf hxf
  have hle : (AlgebraicGeometry.zeroScheme X M (r • s)).ideal ⟨U, hU⟩ ≤
      Ideal.span {X.presheaf.map (homOfLE le_top).op r} := by
    refine (Scheme.IdealSheafData.ideal_ofIdeals_le _ _).trans (Ideal.span_le.2 ?_)
    rintro a ⟨φ, rfl⟩
    refine Ideal.mem_span_singleton.2 ⟨φ (M.presheaf.map (homOfLE le_top).op s), ?_⟩
    rw [Scheme.Modules.map_smul, map_smul, smul_eq_mul]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (hle hf)
  have hnil : IsNilpotent f := by
    rw [hc]
    exact (Commute.all _ _).isNilpotent_mul_right (hr.map _)
  have hb : X.basicOpen f = ⊥ := X.basicOpen_eq_bot_of_isNilpotent _ _ hnil
  rw [hb] at hxf
  exact hxf

omit [GrpObj A] [AlgebraicGeometry.IsAbelianVariety k A] in
/-- The class of `(t ∘ p)^*N` vanishes for a module `N` on `A` and a tangent vector `t`: every
invertible module on the spectrum of a local ring is trivial. -/
theorem pullbackPicardClass_fst_comp_eq_zero (t : dualNumberOver k ⟶ A)
    (N : A.left.Modules)
    (hN : DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf N) :
    DCAG.SheafOfModules.pullbackPicardClass (fst (dualNumberOver k) A ≫ t).left N hN = 0 := by
  have h := DCAG.Groupoids.isInvertible_pullbackOver t N hN
  have : DCAG.SheafOfModules.IsInvertible (Spec (.of k[ε])).presheaf
      (structureSheafRing (Spec (.of k[ε])).toRingedSpace).property
      (DCAG.Groupoids.pullbackOver t N) := h
  have hi : Nonempty (DCAG.Groupoids.pullbackOver t N ≅
      SheafOfModules.unit (structureSheafRing (dualNumberOver k).left.toRingedSpace)) :=
    DCAG.PicardUFD.isTrivial_of_isInvertible_spec.{u} (k[ε] : Type u)
      (DCAG.Groupoids.pullbackOver t N)
  obtain ⟨i⟩ := hi
  have hu : DCAG.SheafOfModules.IsInvertible (dualNumberOver k).left.presheaf
      (dualNumberOver k).left.ringCatIsSheaf
      (SheafOfModules.unit (structureSheafRing (dualNumberOver k).left.toRingedSpace)) := by
    exact DCAG.SheafOfModules.isInvertible_unit _ _
  rw [Over.comp_left, DCAG.SheafOfModules.pullbackPicardClass_comp _ _ N hN h]
  exact (DCAG.SheafOfModules.pullbackPicardClass_congr _ _ _ _ hu i).trans
    (DCAG.SheafOfModules.pullbackPicardClass_unit _ _)

include hA in
/-- Let `G : T ×_k A ⟶ A` be a surjective morphism, `T` affine with every function a unit or
nilpotent, and `b` a rational point. If `G^*𝒪(b) ≅ p^*𝒪(b)` for the projection `p` to `A`, then
`G⁻¹(b) = p⁻¹(b)`. -/
theorem comap_ker_point_eq_of_iso (T : Over (Spec (.of k))) [IsAffine T.left]
    (hT : ∀ r : Γ(T.left, ⊤), IsUnit r ∨ IsNilpotent r) (G : T ⊗ A ⟶ A) [Surjective G.left]
    (e : (Scheme.Modules.pullback G.left).obj (invertibleSheaf' b.left.ker) ≅
      (Scheme.Modules.pullback (snd T A).left).obj (invertibleSheaf' b.left.ker)) :
    b.left.ker.comap G.left = b.left.ker.comap (snd T A).left := by
  have := isEffectiveCartierDivisor_ker_point A hA b
  have := isInvertible_invertibleSheaf_ker_point A hA b
  have : DCAG.SheafOfModules.IsInvertible A.left.sheaf.obj A.left.ringCatSheaf.property
      (invertibleSheaf' b.left.ker) := isInvertible_invertibleSheaf_ker_point A hA b
  let L : A.left.Modules := invertibleSheaf' b.left.ker
  have : L.IsQuasicoherent := by
    have : DCAG.SheafOfModules.IsInvertible A.left.sheaf.obj A.left.ringCatSheaf.property L :=
      isInvertible_invertibleSheaf_ker_point A hA b
    exact AlgebraicGeometry.isQuasicoherent_of_isInvertible (L := L)
  let s : Γ(L, ⊤) := (canonicalSection' b.left.ker).eval (op ⊤)
  have hs : s ≠ 0 := canonicalSection_ker_point_ne_zero A hA b
  obtain ⟨r, hr⟩ := exists_smul_pullbackGlobalSections A T L
    (finrank_cohomologyOverField_zero_invertibleSheaf_ker_point A hA b) hs
    (Scheme.Modules.Hom.app e.hom ⊤ (pullbackCanonicalSection G.left b.left.ker))
  have h1 : b.left.ker.comap G.left = AlgebraicGeometry.zeroScheme (T ⊗ A).left
      ((Scheme.Modules.pullback (snd T A).left).obj (invertibleSheaf' b.left.ker))
      ((fst T A).left.appTop r •
        pullbackGlobalSections (snd T A).left (invertibleSheaf' b.left.ker) s) := by
    rw [← zeroScheme_pullbackCanonicalSection G.left b.left.ker, ← hr]
    exact zeroScheme_eq_of_iso e rfl
  rcases hT r with h | h
  · rw [h1, ← zeroScheme_pullbackCanonicalSection (snd T A).left b.left.ker]
    exact (zeroScheme_eq_of_iso (globalSmulIso _ (h.map _) _)
      (globalSmul_app_top _ _ _)).symm
  · refine absurd (Set.eq_univ_of_forall fun y ↦ ?_) (support_ker_point_ne_univ A hA b)
    obtain ⟨x, rfl⟩ := G.left.surjective y
    have hx : x ∈ (b.left.ker.comap G.left).support := by
      rw [h1]
      exact mem_support_zeroScheme_smul_of_isNilpotent (h.map (fst T A).left.appTop.hom) _ x
    rwa [Scheme.IdealSheafData.support_comap] at hx

/-- Every global function on the spectrum of the dual numbers is a unit or nilpotent. -/
theorem isUnit_or_isNilpotent_dualNumber (r : Γ((dualNumberOver k).left, ⊤)) :
    IsUnit r ∨ IsNilpotent r := by
  have hd : ∀ d : k[ε], IsUnit d ∨ IsNilpotent d := fun d ↦ by
    rcases eq_or_ne d.fst 0 with h | h
    · exact .inr (TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst.2 (h ▸ IsNilpotent.zero))
    · exact .inl (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (isUnit_iff_ne_zero.2 h))
  let φ := (Scheme.ΓSpecIso (.of k[ε])).commRingCatIsoToRingEquiv
  have hr : r = φ.symm (φ r) := (φ.symm_apply_apply r).symm
  exact hr ▸ (hd (φ r)).imp (fun h ↦ h.map φ.symm) (fun h ↦ h.map φ.symm)

omit [AlgebraicGeometry.IsAbelianVariety k A] in
/-- The translation `B ×_k A ⟶ A` by `t : B ⟶ A` is surjective if `B` has a rational point. -/
theorem surjective_mul_left {B : Over (Spec (.of k))} (x : 𝟙_ (Over (Spec (.of k))) ⟶ B)
    (t : B ⟶ A) : Surjective ((fst B A ≫ t) * snd B A).left := by
  let h : A ⟶ B ⊗ A := lift (toUnit A ≫ x) ((toUnit A ≫ x ≫ t)⁻¹ * 𝟙 A)
  have hG : h ≫ ((fst B A ≫ t) * snd B A) = 𝟙 A := by
    rw [MonObj.comp_mul, ← Category.assoc, lift_fst, lift_snd, Category.assoc,
      mul_inv_cancel_left]
  have : Surjective (h.left ≫ ((fst B A ≫ t) * snd B A).left) := by
    rw [← Over.comp_left, hG]
    exact inferInstanceAs (Surjective (𝟙 A.left))
  exact Surjective.of_comp h.left _

/-- A morphism `t : B ⟶ A` with `t⁻¹(e) = B` is the constant one. -/
theorem eq_one_of_comap_ker_eq_bot {B : Over (Spec (.of k))} (t : B ⟶ A)
    (h : (η[A]).left.ker.comap t.left = ⊥) : t = 1 := by
  have hle : (η[A]).left.ker ≤ t.left.ker := by
    rw [← Scheme.IdealSheafData.map_bot t.left]
    exact Scheme.IdealSheafData.le_map_iff_comap_le.2 h.le
  have := isClosedImmersion_of_point A (η[A])
  have hfac := IsClosedImmersion.lift_fac (η[A]).left t.left hle
  have hbase : IsClosedImmersion.lift (η[A]).left t.left hle = B.hom := by
    have h1 := Over.w t
    rw [← hfac, Category.assoc, Over.w (η[A])] at h1
    exact (Category.comp_id _).symm.trans h1
  ext
  rw [← hfac, hbase, Hom.one_def, Over.comp_left, Over.toUnit_left]

include hA in
/-- Let `T` be affine with a rational point and with every function a unit or nilpotent. A morphism
`t : T ⟶ A` with `t_*^*𝒪(e) ≅ p^*𝒪(e)`, for the translation `t_*` by `t` and the projection `p` on
`T ×_k A`, is the constant one. -/
theorem eq_one_of_pullback_invertibleSheaf_iso (T : Over (Spec (.of k))) [IsAffine T.left]
    (hT : ∀ r : Γ(T.left, ⊤), IsUnit r ∨ IsNilpotent r) (x : 𝟙_ (Over (Spec (.of k))) ⟶ T)
    (t : T ⟶ A)
    (he : Nonempty
      (DCAG.Groupoids.pullbackOver ((fst T A ≫ t) * snd T A)
          (invertibleSheaf' (DCAG.Groupoids.unitIdeal A)) ≅
        DCAG.Groupoids.pullbackOver (snd T A)
          (invertibleSheaf' (DCAG.Groupoids.unitIdeal A)))) : t = 1 := by
  obtain ⟨e⟩ := he
  let G : T ⊗ A ⟶ A := (fst T A ≫ t) * snd T A
  have : Surjective G.left := surjective_mul_left A x t
  have hcomap := comap_ker_point_eq_of_iso A hA (η[A]) T hT G
    ((DCAG.ProjectiveBundleQuotients.pullbackIso G.left).app _ ≪≫ e ≪≫
      ((DCAG.ProjectiveBundleQuotients.pullbackIso (snd T A).left).app _).symm)
  let j : T ⟶ T ⊗ A := lift (𝟙 T) 1
  have hjG : j ≫ G = t := by
    rw [MonObj.comp_mul, ← Category.assoc, lift_fst, lift_snd, Category.id_comp, mul_one]
  have hjp : j ≫ snd T A = toUnit T ≫ η[A] := by rw [lift_snd]; rfl
  refine eq_one_of_comap_ker_eq_bot A t ?_
  have hbot : (η[A]).left.ker.comap (η[A]).left = ⊥ :=
    le_bot_iff.1 (Scheme.IdealSheafData.le_map_iff_comap_le.1 (by
      rw [Scheme.IdealSheafData.map_bot]))
  have := congrArg (fun I : (T ⊗ A).left.IdealSheafData ↦ I.comap j.left) hcomap
  simp only [← Scheme.IdealSheafData.comap_comp, ← Over.comp_left, hjG, hjp] at this
  rw [this, Over.comp_left, Scheme.IdealSheafData.comap_comp, hbot, Scheme.IdealSheafData.comap_bot]

include hA in
/-- **`{e}` is the largest subscheme over which the Poincaré sheaf is trivial**, for test schemes
`T` as above on which `𝒪(-e)` is trivial: if the inverse image of `𝒫` to `T ×_k A` under
`t : T ⟶ A` is trivial, then `t` is the constant one.

A trivialization identifies `t_*^*𝒪(e)` with `p^*𝒪(e)` for the translation `t_*` by `t`; as
`H⁰(A, 𝒪(e)) = k`, the canonical section of the first is a multiple of that of the second by a unit
on `T`, so the translated unit is the unit. -/
theorem eq_one_of_isTrivial_pullback_poincareSheaf (T : Over (Spec (.of k))) [IsAffine T.left]
    (hT : ∀ r : Γ(T.left, ⊤), IsUnit r ∨ IsNilpotent r) (x : 𝟙_ (Over (Spec (.of k))) ⟶ T)
    (t : T ⟶ A)
    (ht : ∀ hN, pullbackPicardClass (fst T A ≫ t).left (negativeTwist' (unitIdeal A)) hN = 0)
    (htriv : DCAG.SheafOfModules.IsTrivial (T ⊗ A).left.presheaf (T ⊗ A).left.ringCatIsSheaf
      (pullbackOver (lift (fst T A ≫ t) (snd T A)) (DCAG.Groupoids.poincareSheaf A))) :
    t = 1 := by
  have hL := DCAG.Groupoids.isInvertible_invertibleSheaf_unitIdeal A hA
  have hN := DCAG.Groupoids.isInvertible_negativeTwist_unitIdeal A hA
  have hLN := DCAG.Groupoids.isTrivial_invertibleSheaf_tensor_negativeTwist_unitIdeal A hA
  have hP := DCAG.Groupoids.pullbackPicardClass_mumfordSheaf A _ _ hL hN (fst T A ≫ t) (snd T A)
  have h0 : pullbackPicardClass (lift (fst T A ≫ t) (snd T A)).left
      (mumfordSheaf A (invertibleSheaf' (unitIdeal A)) (negativeTwist' (unitIdeal A)))
      (isInvertible_mumfordSheaf A _ _ hL hN) = 0 :=
    (DCAG.SheafOfModules.pullbackPicardClass_eq_zero_iff _ _ _).2 htriv
  rw [h0, ht hN, DCAG.Groupoids.pullbackPicardClass_eq_neg_of_isTrivial A _ _ hL hN hLN (snd T A),
    add_zero, ← sub_eq_add_neg, eq_comm, sub_eq_zero] at hP
  refine eq_one_of_pullback_invertibleSheaf_iso A hA T hT x t ?_
  exact (DCAG.SheafOfModules.picardClass_eq_iff _ _ _ _
    (DCAG.Groupoids.isInvertible_pullbackOver _ _ hL)
    (DCAG.Groupoids.isInvertible_pullbackOver _ _ hL)).1 hP

include hA in
/-- **A nonconstant tangent vector at the unit moves the Poincaré sheaf**: for
`t : Spec k[ε] ⟶ A` with `t ≠ e`, the pullback of `𝒫` to `Spec k[ε] ×_k A` is not trivial. -/
theorem not_isTrivial_pullback_poincareSheaf_of_ne_one (t : dualNumberOver k ⟶ A) (ht : t ≠ 1) :
    ¬ DCAG.SheafOfModules.IsTrivial (dualNumberOver k ⊗ A).left.presheaf
      (dualNumberOver k ⊗ A).left.ringCatIsSheaf
      (pullbackOver (lift (fst (dualNumberOver k) A ≫ t) (snd (dualNumberOver k) A))
        (DCAG.Groupoids.poincareSheaf A)) := by
  have : IsAffine (dualNumberOver k).left := inferInstanceAs (IsAffine (Spec (.of k[ε])))
  exact fun h ↦ ht (eq_one_of_isTrivial_pullback_poincareSheaf A hA _
    isUnit_or_isNilpotent_dualNumber (dualNumberPoint k) t
    (pullbackPicardClass_fst_comp_eq_zero A t _) h)

include hA in
/-- **The Poincaré sheaf is not trivial on the fibre over a rational point `b ≠ e`.** -/
theorem not_isTrivial_pullback_point_poincareSheaf (hb : b ≠ η[A]) :
    ¬ DCAG.SheafOfModules.IsTrivial A.left.presheaf A.left.ringCatIsSheaf
      (pullbackOver (lift (toUnit A ≫ b) (𝟙 A)) (DCAG.Groupoids.poincareSheaf A)) := by
  intro h
  let T := 𝟙_ (Over (Spec (.of k)))
  have : IsAffine T.left := inferInstanceAs (IsAffine (Spec (.of k)))
  have hT (r : Γ(T.left, ⊤)) : IsUnit r ∨ IsNilpotent r := by
    let φ := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
    have hr : r = φ.symm (φ r) := (φ.symm_apply_apply r).symm
    rcases eq_or_ne (φ r) 0 with h | h
    · exact .inr (by rw [hr, h, map_zero]; exact .zero)
    · exact .inl (hr ▸ (isUnit_iff_ne_zero.2 h).map φ.symm)
  have hb1 : fst T A ≫ b = toUnit _ ≫ b := by rw [toUnit_unique (fst T A) (toUnit _)]
  refine hb ((eq_one_of_isTrivial_pullback_poincareSheaf A hA T hT (𝟙 _) b (fun hN ↦ ?_) ?_).trans
    ?_)
  · rw [hb1]
    exact pullbackPicardClass_toUnit_comp _ hN b
  · have h2 : lift (fst T A ≫ b) (snd T A) = snd T A ≫ lift (toUnit A ≫ b) (𝟙 A) := by
      rw [comp_lift, Category.comp_id, ← Category.assoc, hb1,
        toUnit_unique (snd T A ≫ toUnit A) (toUnit _)]
    have hP := DCAG.Groupoids.isInvertible_poincareSheaf A hA
    have hPb := isInvertible_pullbackOver (lift (toUnit A ≫ b) (𝟙 A)) _ hP
    refine (DCAG.SheafOfModules.pullbackPicardClass_eq_zero_iff _ _ hP).1 ?_
    have hu := DCAG.SheafOfModules.isInvertible_unit A.left.presheaf A.left.ringCatIsSheaf
    rw [h2, Over.comp_left, DCAG.SheafOfModules.pullbackPicardClass_comp _ _ _ hP hPb]
    exact (DCAG.SheafOfModules.pullbackPicardClass_congr _ _ _ hPb hu h.some).trans
      (DCAG.SheafOfModules.pullbackPicardClass_unit _ hu)
  · rw [Hom.one_def, toUnit_unique (toUnit (𝟙_ (Over (Spec (.of k))))) (𝟙 _), Category.id_comp]

end DCAG.Examples
