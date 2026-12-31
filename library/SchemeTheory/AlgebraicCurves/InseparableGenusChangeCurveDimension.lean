/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/InseparableGenusChangeCurveDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import SchemeTheory.AlgebraicCurves.InseparableGenusChangeCurve
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.MvPolynomial.HypersurfaceDimension

/-!
# The plane cubic `T₁²T₀ - T₂³ + aT₀³ = 0` is irreducible of dimension one

`Proj` of a graded domain is irreducible if it is not empty, with the zero ideal as generic point.
This applies to the plane cubic `Z` defined by `F = T₁²T₀ - T₂³ + aT₀³`, as `F` is irreducible.  The
curve `Z` is covered by its intersections with `D₊(T₀)` and `D₊(T₁)`, which are hypersurfaces in the
affine plane; so `Z` has dimension one.

## Main results

* `AlgebraicGeometry.irreducibleSpace_proj_of_isDomain`: `Proj` of a graded domain is irreducible
  if it is not empty.
* `AlgebraicGeometry.topologicalKrullDim_coe_eq_ringKrullDim_of_isAffineOpen`: the dimension of an
  affine open is the dimension of its ring of functions.
* `DCAG.Curves.InseparableGenus.irreducibleSpace_planeCubicCurve`,
  `DCAG.Curves.InseparableGenus.topologicalKrullDim_planeCubicCurve`: the plane cubic is
  irreducible and has dimension one.

## References

* [Stacks Project, Tag 0CD1](https://stacks.math.columbia.edu/tag/0CD1)
* [Stacks Project, Tag 0B7I](https://stacks.math.columbia.edu/tag/0B7I)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj (idealOfClosedSubscheme)
open DCAG.ProjectiveChart (dehomCoeff subschemeChart chartQuotientEquiv
  isAffineOpen_subschemeChart)

universe u w

/-! ### A regular scheme is Cohen–Macaulay -/

/-- **A regular ring is Cohen–Macaulay.** Every localization at a prime is a regular local ring,
and the depth of a regular local ring at its maximal ideal is its Krull dimension, by
[Stacks, Tag 00NQ]. -/
theorem isCohenMacaulayRing_of_isRegularRing (B : Type*) [CommRing B] [IsRegularRing B] :
    IsCohenMacaulayRing B := by
  rw [isCohenMacaulayRing_iff]
  intro q _
  let R := Localization.AtPrime q
  have hne : IsLocalRing.maximalIdeal R • (⊤ : Submodule R R) ≠ ⊤ := by
    simpa using (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hd : localRingDepth R =
      Module.depth R (IsLocalRing.maximalIdeal R) R := by
    rw [localRingDepth, Module.depth, ite_eq_right hne]
    exact le_antisymm (iSup_le fun s => le_iSup₂_of_le s.val s.property le_rfl)
      (iSup_le fun rs => iSup_le fun hrs => le_iSup_of_le ⟨rs, hrs⟩ le_rfl)
  change (localRingDepth R : WithBot ℕ∞) = ringKrullDim R
  rw [hd]
  exact_mod_cast
    (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay R).2

/-- **A regular scheme is Cohen–Macaulay**, [Stacks, Tag 02IS] implies [Stacks, Tag 02IO]. Each
point has an affine open on which the ring of sections is regular, and a regular ring is
Cohen–Macaulay. -/
@[ega "IV 7.3.8", ega "IV 7.3.9" "(iv)"]
theorem AlgebraicGeometry.isCohenMacaulay_of_isRegular {X : Scheme.{u}} (hX : IsRegular X) :
    IsCohenMacaulay X := by
  rw [isCohenMacaulay_iff]
  intro x
  obtain ⟨U, hx, hreg⟩ := hX x
  exact ⟨U, hx, inferInstance, isCohenMacaulayRing_of_isRegularRing _⟩

/-! ### The dimension of an affine open, and `Proj` of a graded domain -/

/-- The dimension of an affine open is the Krull dimension of its ring of functions. -/
@[ega "IV 5.1.1" "more general"]
theorem AlgebraicGeometry.topologicalKrullDim_coe_eq_ringKrullDim_of_isAffineOpen
    {X : Scheme.{u}} (U : X.Opens) (hU : IsAffineOpen U) :
    topologicalKrullDim (U : Set X) = ringKrullDim Γ(X, U) := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact IsHomeomorph.topologicalKrullDim_eq _ hU.isoSpec.hom.homeomorph.isHomeomorph

/-- `Proj` of a graded domain is irreducible if it is not empty: the zero ideal is a generic
point. -/
theorem AlgebraicGeometry.irreducibleSpace_proj_of_isDomain {A : Type u} {σ : Type w} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [_root_.GradedRing 𝒜] [IsDomain A]
    [Nonempty (AlgebraicGeometry.Proj 𝒜)] : IrreducibleSpace (AlgebraicGeometry.Proj 𝒜) := by
  obtain ⟨x⟩ := ‹Nonempty (AlgebraicGeometry.Proj 𝒜)›
  let η : ProjectiveSpectrum 𝒜 := ⟨⊥, by simpa using (inferInstance : (⊥ : Ideal A).IsPrime),
    fun h ↦ x.not_irrelevant_le (h.trans bot_le)⟩
  have h : closure {η} = Set.univ := Set.eq_univ_of_forall fun y ↦
    (ProjectiveSpectrum.le_iff_mem_closure 𝒜 η y).mp
      (show η.asHomogeneousIdeal ≤ y.asHomogeneousIdeal from bot_le)
  refine (irreducibleSpace_def (ProjectiveSpectrum 𝒜)).mpr ?_
  rw [Set.top_eq_univ, ← h]
  exact isIrreducible_singleton.closure

namespace DCAG.Curves.InseparableGenus

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### The dimension of the charts -/

/-- For `T₀ = 1` and for `T₁ = 1` the polynomial `T₁²T₀ - T₂³ + aT₀³` is neither zero nor a unit:
substituting `0` for the first remaining variable gives a polynomial of degree three. -/
theorem dehomCoeff_planeCubic_ne_zero_and_not_isUnit (k : Type u) [Field k] (a : k) {j : Fin 3}
    (hj : j = 0 ∨ j = 1) :
    dehomCoeff k j (planeCubic k a) ≠ 0 ∧ ¬ IsUnit (dehomCoeff k j (planeCubic k a)) := by
  let φ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k := MvPolynomial.aeval ![0, Polynomial.X]
  have h : (φ (dehomCoeff k j (planeCubic k a))).natDegree = 3 := by
    rcases hj with rfl | rfl
    · rw [dehomCoeff_planeCubic_zero]
      have : φ (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3 + MvPolynomial.C a) =
          -(Polynomial.X ^ 3 - Polynomial.C a) := by
        simp [φ, sub_eq_neg_add, add_comm]
      rw [this, Polynomial.natDegree_neg, Polynomial.natDegree_X_pow_sub_C]
    · rw [dehomCoeff_planeCubic_one]
      simp [φ]
  refine ⟨fun h₀ ↦ ?_, fun hu ↦ ?_⟩
  · rw [h₀, map_zero, Polynomial.natDegree_zero] at h
    lia
  · rw [Polynomial.natDegree_eq_zero_of_isUnit (hu.map φ)] at h
    lia

/-- The intersections of the plane cubic `T₁²T₀ - T₂³ + aT₀³ = 0` with `D₊(T₀)` and `D₊(T₁)` have
dimension one. -/
private theorem topologicalKrullDim_subschemeChart_planeCubicEmbedding (k : Type u) [Field k]
    (a : k) {j : Fin 3} (hj : j = 0 ∨ j = 1) :
    topologicalKrullDim
        ((subschemeChart (planeCubicEmbedding k a) j : Set (planeCubicCurve k a))) = 1 := by
  obtain ⟨hne, hnu⟩ := dehomCoeff_planeCubic_ne_zero_and_not_isUnit k a hj
  rw [AlgebraicGeometry.topologicalKrullDim_coe_eq_ringKrullDim_of_isAffineOpen _
      (isAffineOpen_subschemeChart (planeCubicEmbedding k a) j),
    ← ringKrullDim_eq_of_ringEquiv
      (chartQuotientEquiv (planeCubicEmbedding k a) j (planeCubic k a)
        (planeCubic_mem_homogeneousSubmodule_smul k a)
        (idealOfClosedSubscheme_planeCubicEmbedding k a)),
    DCAG.MvPolynomial.ringKrullDim_quotient_span_singleton k (Fin 2) (n := 1)
      (by simp) _ hne hnu, Nat.cast_one]

/-! ### The curve is irreducible of dimension one -/

/-- The homogeneous coordinate ring of the plane cubic `T₁²T₀ - T₂³ + aT₀³ = 0` is a domain. -/
instance isDomain_planeCubicQuotient (k : Type u) [Field k] (a : k) :
    IsDomain (MvPolynomial (Fin 3) k ⧸ (planeCubicIdeal k a).toIdeal) :=
  haveI := isPrime_planeCubicIdeal k a
  Ideal.Quotient.isDomain _

/-- The plane cubic `T₁²T₀ - T₂³ + aT₀³ = 0` is irreducible. -/
instance irreducibleSpace_planeCubicCurve (k : Type u) [Field k] (a : k) :
    IrreducibleSpace (planeCubicCurve k a) :=
  haveI := nonempty_planeCubicCurve k a
  AlgebraicGeometry.irreducibleSpace_proj_of_isDomain _

/-- The plane cubic `T₁²T₀ - T₂³ + aT₀³ = 0` has dimension one. -/
theorem topologicalKrullDim_planeCubicCurve (k : Type u) [Field k] (a : k) :
    topologicalKrullDim (planeCubicCurve k a) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [TopologicalSpace.topologicalKrullDim_eq_iSup_topologicalKrullDimAt]
    refine iSup_le fun x ↦ ?_
    obtain ⟨j, hj, hx⟩ := exists_mem_subschemeChart_of_idealOfClosedSubscheme_eq_span a
      (planeCubicEmbedding k a) (idealOfClosedSubscheme_planeCubicEmbedding k a) x
    refine le_trans ?_ (topologicalKrullDim_subschemeChart_planeCubicEmbedding k a hj).le
    exact topologicalKrullDimAt_le_of_isOpen (subschemeChart (planeCubicEmbedding k a) j).2 hx
  · rw [← topologicalKrullDim_subschemeChart_planeCubicEmbedding k a (j := 0) (Or.inl rfl)]
    exact topologicalKrullDim_subspace_le (planeCubicCurve k a) _

end DCAG.Curves.InseparableGenus

end
