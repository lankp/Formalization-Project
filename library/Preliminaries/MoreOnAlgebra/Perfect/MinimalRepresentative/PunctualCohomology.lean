/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.DualResolution
public import Preliminaries.MoreOnAlgebra.Perfect.Basic
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.LocalRing
public import Preliminaries.MoreOnAlgebra.Perfect.Saturation
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars

/-!
# Minimal complexes with cohomology of finite length in degree one

Over a local ring `R` with residue field `κ`, a perfect object is given by a complex `P` of free
modules of the ranks `dim Hⁱ(P ⊗ κ)`. If `R` is a domain with maximal ideal `(ϖ)`, the complex is
`P⁰ → P¹` with `P⁰ ≅ R`, and its cohomology is torsion, then the reductions modulo `ϖ` and `ϖ²`
decide whether `H¹(P)` is the residue field.

## Main definitions

* `CochainComplex.reductionComplex`: the complex `K ⊗_R R/I`, read over `R`.

## Main results

* `DCAG.Perfect.exists_free_complex_of_isPerfect`: the minimal complex of a perfect object.
* `CochainComplex.nonempty_homology_one_iso_residueField`: `H¹(P)` is the residue field.

## References

* [Mum70] D. Mumford, *Abelian varieties*, Section 13
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex.DerivedExtensionScalars
open scoped TensorProduct

universe u

namespace CochainComplex

section Reduction

variable {R : Type u} [CommRing R] (I : Ideal R) (K : CochainComplex (ModuleCat.{u} R) ℤ)

/-- The reduction `K ⊗_R R/I` of a complex `K`, as a complex of `R`-modules. -/
def reductionComplex : CochainComplex (ModuleCat.{u} R) ℤ :=
  ((ModuleCat.restrictScalars (Ideal.Quotient.mk I)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (((ModuleCat.extendScalars.{u, u, u} (Ideal.Quotient.mk I)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K)

/-- The reduction map `K ⟶ K ⊗_R R/I`. -/
def reductionMap : K ⟶ reductionComplex I K :=
  (NatTrans.mapHomologicalComplex
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (Ideal.Quotient.mk I)).unit
    (ComplexShape.up ℤ)).app K

/-- The kernel of the reduction map is `I K`. -/
theorem reductionMap_f_eq_zero_iff (i : ℤ) (x : K.X i) :
    (reductionMap I K).f i x = 0 ↔ x ∈ I • (⊤ : Submodule R (K.X i)) := by
  let := (Ideal.Quotient.mk I).toAlgebra
  change (1 : R ⧸ I) ⊗ₜ[R] x = 0 ↔ _
  rw [← (TensorProduct.quotTensorEquivQuotSMul (K.X i) I).map_eq_zero_iff,
    ← Submodule.Quotient.mk_eq_zero]
  exact Iff.of_eq (congrArg (· = 0)
    ((TensorProduct.quotTensorEquivQuotSMul (K.X i) I).apply_symm_apply (Submodule.Quotient.mk x)))

/-- The reduction map is surjective. -/
theorem reductionMap_f_surjective (i : ℤ) : Function.Surjective ((reductionMap I K).f i) := by
  let := (Ideal.Quotient.mk I).toAlgebra
  have h (z : (R ⧸ I) ⊗[R] (K.X i)) : ∃ x : K.X i, (1 : R ⧸ I) ⊗ₜ[R] x = z := by
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _
      (TensorProduct.quotTensorEquivQuotSMul (K.X i) I z)
    exact ⟨x, (congrArg (TensorProduct.quotTensorEquivQuotSMul (K.X i) I).symm hx).trans
      ((TensorProduct.quotTensorEquivQuotSMul (K.X i) I).symm_apply_apply z)⟩
  exact h

/-- An element reduces to zero modulo `r` if and only if it is divisible by `r`. -/
theorem reductionMap_span_f_eq_zero_iff (r : R) (i : ℤ) (x : K.X i) :
    (reductionMap (Ideal.span {r}) K).f i x = 0 ↔ ∃ y, x = r • y := by
  rw [reductionMap_f_eq_zero_iff, Submodule.ideal_span_singleton_smul]
  simp [Submodule.mem_smul_pointwise_iff_exists, eq_comm]

/-- The reduction map commutes with the differentials. -/
theorem reductionComplex_d_reductionMap (i j : ℤ) (x : K.X i) :
    (reductionComplex I K).d i j ((reductionMap I K).f i x) = (reductionMap I K).f j (K.d i j x) :=
  congrArg (fun f ↦ f.hom x) ((reductionMap I K).comm i j)

/-- The reduction of a complex vanishes where the complex does. -/
theorem isZero_reductionComplex_X {i : ℤ} (h : IsZero (K.X i)) :
    IsZero ((reductionComplex I K).X i) :=
  (ModuleCat.restrictScalars _).map_isZero ((ModuleCat.extendScalars _).map_isZero h)

end Reduction

section LowestDegree

variable {R : Type u} [CommRing R] (L : CochainComplex (ModuleCat.{u} R) ℤ)
  (hL : IsZero (L.X (-1)))

include hL in
/-- If `L⁻¹ = 0`, then `H⁰(L)` is the kernel of `L⁰ ⟶ L¹`. -/
theorem nonempty_homology_zero_linearEquiv :
    Nonempty (L.homology 0 ≃ₗ[R] LinearMap.ker (L.d 0 1).hom) := by
  let S := L.sc' (-1) 0 1
  have hf : S.f = 0 := hL.eq_of_src _ _
  have := S.isIso_homologyπ hf
  exact ⟨((ShortComplex.homologyMapIso (L.isoSc' (-1) 0 1 (by simp) (by simp))) ≪≫
    (asIso S.homologyπ).symm ≪≫ S.moduleCatCyclesIso).toLinearEquiv⟩

end LowestDegree

section LocalDomain

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] {ϖ : R}
  (P : CochainComplex (ModuleCat.{u} R) ℤ)

omit [IsLocalRing R] in
/-- A complex `P⁰ ⟶ P¹` of torsion-free modules with torsion `H⁰` has `H⁰ = 0`. -/
theorem isZero_homology_zero_of_torsion [Module.IsTorsionFree R (P.X 0)]
    (hP : IsZero (P.X (-1))) (h0 : ϖ ≠ 0)
    (htor : ∀ x : P.homology 0, ∃ n : ℕ, ϖ ^ n • x = 0) : IsZero (P.homology 0) := by
  obtain ⟨e⟩ := nonempty_homology_zero_linearEquiv P hP
  refine (ModuleCat.isZero_iff_subsingleton).2 ⟨fun x y ↦ ?_⟩
  suffices h : ∀ x : P.homology 0, x = 0 by rw [h x, h y]
  intro x
  obtain ⟨n, hn⟩ := htor x
  refine e.injective ?_
  have h := congrArg (Subtype.val ∘ e) hn
  simp only [Function.comp, map_smul, map_zero, Submodule.coe_smul, ZeroMemClass.coe_zero] at h ⊢
  exact Subtype.ext ((smul_eq_zero_iff_right (pow_ne_zero n h0)).1 h)

/-- If `P² = 0`, then `H¹(P)` is the cokernel of `P⁰ ⟶ P¹`. -/
theorem nonempty_homology_one_linearEquiv {R : Type u} [CommRing R]
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (hP : IsZero (P.X 2)) :
    Nonempty (P.homology 1 ≃ₗ[R] P.X 1 ⧸ LinearMap.range (P.d 0 1).hom) := by
  let S := P.sc' 0 1 2
  have hg : S.g = 0 := hP.eq_of_tgt _ _
  have := S.isIso_homologyι hg
  exact ⟨((ShortComplex.homologyMapIso (P.isoSc' 0 1 2 (by simp) (by simp))) ≪≫
    asIso S.homologyι ≪≫ S.opcyclesIsoCokernel ≪≫
      ModuleCat.cokernelIsoRangeQuotient _).toLinearEquiv⟩

omit [IsDomain R] in
/-- Let `P⁰ ≅ R`, over a local ring with maximal ideal `(ϖ)`. If `H⁰(P/ϖ) ≠ 0`, then the
differential of `P` is zero modulo `ϖ`. -/
theorem exists_d_eq_smul_of_nontrivial_homology
    (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ}) (hP : IsZero (P.X (-1)))
    (v : Module.Basis Unit R (P.X 0))
    (h : Nontrivial ((reductionComplex (Ideal.span {ϖ}) P).homology 0)) :
    ∃ y, (P.d 0 1).hom (v ()) = ϖ • y := by
  obtain ⟨e⟩ := nonempty_homology_zero_linearEquiv _ (isZero_reductionComplex_X (.span {ϖ}) P hP)
  have := e.symm.toEquiv.nontrivial
  obtain ⟨⟨z, hz⟩, hz0⟩ := exists_ne (0 : LinearMap.ker
    ((reductionComplex (Ideal.span {ϖ}) P).d 0 1).hom)
  obtain ⟨x, rfl⟩ := reductionMap_f_surjective _ P 0 z
  obtain ⟨y, hy⟩ := (reductionMap_span_f_eq_zero_iff P ϖ 1 _).1
    ((reductionComplex_d_reductionMap _ P 0 1 x).symm.trans hz)
  have hx : x = v.repr x () • v () := by simpa using (v.sum_repr x).symm
  have hu : IsUnit (v.repr x ()) := by
    by_contra hu
    have hc := (IsLocalRing.mem_maximalIdeal _).2 hu
    rw [hϖ, Ideal.mem_span_singleton] at hc
    obtain ⟨c, hc⟩ := hc
    exact hz0 (Subtype.ext ((reductionMap_span_f_eq_zero_iff P ϖ 0 x).2
      ⟨c • v (), by rw [smul_smul, ← hc]; exact hx⟩))
  refine ⟨(↑hu.unit⁻¹ : R) • y, ?_⟩
  change (P.d 0 1).hom x = ϖ • y at hy
  rw [hx, map_smul] at hy
  rw [smul_comm, ← hy, smul_smul, hu.val_inv_mul, one_smul]

omit [IsDomain R] [IsLocalRing R] in
/-- If `a H⁰(P/r) = 0`, then `a` carries the elements of `P⁰` with differential in `r P¹` to
`r P⁰`. -/
theorem exists_smul_eq_of_smul_homology_eq_zero (hP : IsZero (P.X (-1))) {a r : R}
    (h : ∀ y : (reductionComplex (Ideal.span {r}) P).homology 0, a • y = 0) (x : P.X 0)
    (hx : ∃ y, (P.d 0 1).hom x = r • y) : ∃ z, a • x = r • z := by
  obtain ⟨e⟩ := nonempty_homology_zero_linearEquiv _ (isZero_reductionComplex_X (.span {r}) P hP)
  have hz := (reductionComplex_d_reductionMap (Ideal.span {r}) P 0 1 x).trans
    ((reductionMap_span_f_eq_zero_iff P r 1 _).2 hx)
  have h' := h (e.symm ⟨_, hz⟩)
  rw [← map_smul, e.symm.map_eq_zero_iff] at h'
  exact (reductionMap_span_f_eq_zero_iff P r 0 _).1
    ((map_smul ((reductionMap _ P).f 0).hom a x).trans (congrArg Subtype.val h'))

/-- Let `P⁰ ⟶ P¹` be a complex of finite free modules, `P⁰ ≅ R`, over a local domain with maximal
ideal `(ϖ) ≠ 0`, with `H¹(P)` torsion. If `H⁰(P/ϖ) ≠ 0` and `ϖ H⁰(P/ϖ²) = 0`, then `H¹(P)` is the
residue field [Mum70, Section 13]. -/
theorem nonempty_homology_one_iso_residueField
    (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ}) (h0 : ϖ ≠ 0)
    (hP₁ : IsZero (P.X (-1))) (hP₂ : IsZero (P.X 2)) (v : Module.Basis Unit R (P.X 0))
    [Module.Free R (P.X 1)] [Module.Finite R (P.X 1)]
    (htor : ∀ x : P.homology 1, ∃ n : ℕ, ϖ ^ n • x = 0)
    (h₁ : Nontrivial ((reductionComplex (Ideal.span {ϖ}) P).homology 0))
    (h₂ : ∀ y : (reductionComplex (Ideal.span {ϖ ^ 2}) P).homology 0, ϖ • y = 0) :
    Nonempty (P.homology 1 ≅ ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R)) := by
  obtain ⟨e⟩ := nonempty_homology_one_linearEquiv P hP₂
  refine (LinearMap.nonempty_quotient_range_equiv_quotient_maximalIdeal hϖ h0 v (P.d 0 1).hom
    (fun y ↦ ?_) (exists_d_eq_smul_of_nontrivial_homology P hϖ hP₁ v h₁)
    (exists_smul_eq_of_smul_homology_eq_zero P hP₁ h₂)).map fun f ↦ (e.trans f).toModuleIso
  obtain ⟨n, hn⟩ := htor (e.symm (Submodule.Quotient.mk y))
  refine ⟨n, (Submodule.Quotient.mk_eq_zero _).1 (e.symm.injective ?_)⟩
  rw [Submodule.Quotient.mk_smul, map_smul, hn, map_zero]

end LocalDomain

end CochainComplex

namespace DCAG.Perfect

attribute [local instance] HasDerivedCategory.standard

/-- For a bounded above complex `P` of projective modules that represents `K`, the cohomology of
`P ⊗ κ` is that of the derived extension of scalars of `K`. -/
theorem finrank_homology_extendScalars_eq {R : Type u} [CommRing R] [IsLocalRing R]
    {K : DerivedCategory (ModuleCat.{u} R)} (P : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℤ)
    [P.IsStrictlyLE b] [∀ i, Projective (P.X i)] (e : DerivedCategory.Q.obj P ≅ K) (i : ℤ) :
    Module.finrank (IsLocalRing.ResidueField R)
      ((((ModuleCat.extendScalars.{u, u, u} (IsLocalRing.residue R)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P).homology i) =
      Module.finrank (IsLocalRing.ResidueField R)
        ((DerivedCategory.homologyFunctor (ModuleCat _) i).obj
          ((totalDerivedExtensionScalars.{u, u, u} (IsLocalRing.residue R)).functor.obj K)) := by
  let D := totalDerivedExtensionScalars.{u, u, u} (IsLocalRing.residue R)
  have := D.comparison_isIso_of_projective P b
  exact ((DerivedCategory.homologyFunctor _ i).mapIso
    (D.functor.mapIso e.symm ≪≫ asIso (D.comparison.app P)) ≪≫
      (DerivedCategory.homologyFunctorFactors _ i).app _).toLinearEquiv.finrank_eq.symm

/-- A perfect object over a local ring is given by a bounded above complex `P` of free modules, the
`i`-th of rank `dim Hⁱ(P ⊗ κ)`: the minimal complex of [stacks 0BCC]. -/
theorem exists_free_complex_of_isPerfect {R : Type u} [CommRing R] [IsLocalRing R]
    (K : DerivedCategory (ModuleCat.{u} R)) (hK : IsPerfect K) :
    ∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℤ), P.IsStrictlyLE b ∧
      (∀ i, Nonempty (P.X i ≃ₗ[R] (Fin (Module.finrank (IsLocalRing.ResidueField R)
        ((((ModuleCat.extendScalars.{u, u, u} (IsLocalRing.residue R)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P).homology i)) → R))) ∧
      Nonempty (DerivedCategory.Q.obj P ≅ K) := by
  obtain ⟨-, b, -, P, hb, ⟨hP, ⟨e⟩⟩, -⟩ :=
    exists_unique_boundedAbove_free_complex_representing.{u, u} K
      (isPseudoCoherent_of_isPerfect K hK)
  have (i : ℤ) : Projective (P.X i) := (ModuleCat.projective_of_free
    ((Pi.basisFun R _).map (ULift.moduleEquiv.symm))).of_iso (hP i).some.symm
  refine ⟨P, b, hb, fun i ↦ ?_, ⟨e⟩⟩
  rw [finrank_homology_extendScalars_eq P b e i]
  exact ⟨(hP i).some.toLinearEquiv.trans ULift.moduleEquiv⟩

end DCAG.Perfect
