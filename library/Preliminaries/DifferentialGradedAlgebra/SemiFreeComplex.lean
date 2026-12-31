/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.ConeCategory
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Ideal.NatInt
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedPolynomial
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.Existence
public import Preliminaries.DifferentialGradedAlgebra.CohomologicalRegrading
public import Preliminaries.DifferentialGradedAlgebra.LeftSemiFreeTensor
public import Preliminaries.DividedPowerAlgebra.TateResolution.DegreeZero

/-!
# Tensor products with complexes of free modules

Let $P$ be a complex of free modules over a commutative ring $Q$, zero in negative degrees. If
$\theta : M \to N$ is a quasi-isomorphism of complexes, then so is $\theta \otimes_Q P$. This is
[Avr98, Proposition 1.3.2] for $Q$ in degree $0$. It is stated here in the coordinates of a
homogeneous basis of $P$, and in `GradedComplexTensor` for the tensor products.

## Main definitions

* `DifferentialGraded.IsGradedComplex`: a module with homogeneous submodules and a differential is a
  complex
* `DifferentialGraded.IsGradeQuasiIso`: a linear map of such complexes is a quasi-isomorphism
* `DifferentialGraded.gradeSign`: the map $m \mapsto (-1)^{|m|} m$
* `DifferentialGraded.complexCoordsGrade`, `DifferentialGraded.complexCoordsD`: the degrees and the
  differential of $M \otimes_Q P$ in coordinates

## Main results

* `DifferentialGraded.IsGradeQuasiIso.mapRange_complexCoords`: [Avr98, Proposition 1.3.2] over a
  ring, in coordinates

## Implementation notes

The tensor product of `DifferentialGradedModule` takes the ring, the algebra and the module in one
universe; the complexes are moved to a common universe with `ULift`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Proposition 1.3.2.

## Tags

complex, differential graded module, semi-free, tensor product, quasi-isomorphism
-/

@[expose] public section

universe u v v' w x t

open DirectSum

namespace DifferentialGraded

section Complexes

variable {Q : Type u} [CommRing Q] {M : Type v} [AddCommGroup M] [Module Q M]
  {N : Type v'} [AddCommGroup N] [Module Q N]

/-- A module with homogeneous submodules $M_n$, $n\ge0$, and an endomorphism `d` is a complex if
$d(M_{n+1})\subseteq M_n$, $d(M_0)=0$ and $d^2=0$. -/
structure IsGradedComplex (ℳ : ℕ → Submodule Q M) (dM : M →ₗ[Q] M) : Prop where
  /-- The differential has degree $-1$. -/
  map_mem (n : ℕ) (m : M) (hm : m ∈ ℳ (n + 1)) : dM m ∈ ℳ n
  /-- The differential vanishes in degree $0$. -/
  map_grade_zero (m : M) (hm : m ∈ ℳ 0) : dM m = 0
  /-- The square of the differential is zero. -/
  map_map (m : M) : dM (dM m) = 0

/-- A linear map between complexes given by homogeneous submodules is a quasi-isomorphism if it
preserves degrees, commutes with the differentials and induces bijections on the homology. -/
structure IsGradeQuasiIso (ℳ : ℕ → Submodule Q M) (dM : M →ₗ[Q] M) (𝒩 : ℕ → Submodule Q N)
    (dN : N →ₗ[Q] N) (θ : M →ₗ[Q] N) : Prop where
  /-- The map preserves the degrees. -/
  map_mem_grade (n : ℕ) (m : M) (hm : m ∈ ℳ n) : θ m ∈ 𝒩 n
  /-- The map commutes with the differentials. -/
  map_differential (m : M) : θ (dM m) = dN (θ m)
  /-- A cycle whose image is a boundary is a boundary. -/
  exists_differential_eq (n : ℕ) (m : M) (hm : m ∈ ℳ n) (hdm : dM m = 0) (y : N)
    (hy : y ∈ 𝒩 (n + 1)) (hdy : dN y = θ m) : ∃ m' ∈ ℳ (n + 1), dM m' = m
  /-- Every cycle of the target differs by a boundary from the image of a cycle. -/
  exists_map_add_differential (n : ℕ) (y : N) (hy : y ∈ 𝒩 n) (hdy : dN y = 0) :
    ∃ m ∈ ℳ n, dM m = 0 ∧ ∃ y' ∈ 𝒩 (n + 1), dN y' = y - θ m

/-- A map of complexes in degrees `≥ 0` is a quasi-isomorphism if additive bijections identify it
with a map that satisfies the conditions of `CochainComplex.quasiIso_ofEndomorphismMap_iff` in the
opposite degrees. -/
private theorem isGradeQuasiIso_of_addEquiv {ℳ : ℕ → Submodule Q M} {dM : M →ₗ[Q] M}
    {𝒩 : ℕ → Submodule Q N} {dN : N →ₗ[Q] N} {θ : M →ₗ[Q] N} {W W' : Type*} [AddCommGroup W]
    [AddCommGroup W'] (L : M ≃+ W) (L' : N ≃+ W') {S T : Type*} [SetLike S W] [SetLike T W']
    {X : ℤ → S} {Y : ℤ → T} {D : W → W} {D' : W' → W'} {f : W → W'}
    (hL : ∀ (n : ℕ) c, L c ∈ X (-(n : ℤ)) ↔ c ∈ ℳ n)
    (hL' : ∀ (n : ℕ) c, L' c ∈ Y (-(n : ℤ)) ↔ c ∈ 𝒩 n) (hd : ∀ c, L (dM c) = D (L c))
    (hd' : ∀ c, L' (dN c) = D' (L' c)) (hθ : ∀ c, L' (θ c) = f (L c))
    (hf : ∀ n, ∀ c ∈ X n, f c ∈ Y n) (hfD : ∀ c, f (D c) = D' (f c))
    (h₁ : ∀ n, ∀ x ∈ X (n + 1), D x = 0 → ∀ y ∈ Y n, D' y = f x → ∃ z ∈ X n, D z = x)
    (h₂ : ∀ n, ∀ y ∈ Y (n + 1), D' y = 0 →
      ∃ x ∈ X (n + 1), D x = 0 ∧ ∃ z ∈ Y n, D' z = y - f x) :
    IsGradeQuasiIso ℳ dM 𝒩 dN θ := by
  have hn (n : ℕ) : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
  refine ⟨fun n c hc ↦ ?_, fun c ↦ L'.injective ?_, fun n c hc hdc y hy hdy ↦ ?_,
    fun n y hy hdy ↦ ?_⟩
  · exact (hL' n _).1 (hθ c ▸ hf _ _ ((hL n c).2 hc))
  · rw [hθ, hd, hd', hθ, hfD]
  · obtain ⟨z, hz, hzc⟩ := h₁ (-((n + 1 : ℕ) : ℤ)) (L c) (hn n ▸ (hL n c).2 hc)
      (by rw [← hd, hdc, map_zero]) (L' y) ((hL' (n + 1) y).2 hy) (by rw [← hd', hdy, hθ])
    obtain ⟨z, rfl⟩ := L.surjective z
    exact ⟨z, (hL (n + 1) z).1 hz, L.injective ((hd z).trans hzc)⟩
  · obtain ⟨c, hc, hdc, z, hz, hzy⟩ := h₂ (-((n + 1 : ℕ) : ℤ)) (L' y) (hn n ▸ (hL' n y).2 hy)
      (by rw [← hd', hdy, map_zero])
    obtain ⟨c, rfl⟩ := L.surjective c
    obtain ⟨z, rfl⟩ := L'.surjective z
    refine ⟨c, (hL n c).1 (hn n ▸ hc), L.injective (by rw [hd, hdc, map_zero]), z,
      (hL' (n + 1) z).1 hz, L'.injective ?_⟩
    rw [hd', hzy, map_sub, hθ]

variable (ℳ : ℕ → Submodule Q M) [Decomposition ℳ]

/-- The sign $m\mapsto(-1)^{|m|}m$. -/
noncomputable def gradeSign : M →ₗ[Q] M :=
  DirectSum.toModule Q ℕ M (fun i ↦ (-1 : Q) ^ i • (ℳ i).subtype) ∘ₗ
    (decomposeLinearEquiv ℳ).toLinearMap

/-- On an element `m` of degree `i` the sign map is $m\mapsto(-1)^im$. -/
theorem gradeSign_of_mem {i : ℕ} {m : M} (hm : m ∈ ℳ i) : gradeSign ℳ m = (-1 : Q) ^ i • m := by
  rw [gradeSign, LinearMap.comp_apply, LinearEquiv.coe_coe, decomposeLinearEquiv_apply,
    decompose_of_mem _ hm]
  exact toModule_lof Q i _

/-- The sign $m\mapsto(-1)^{|m|}m$ is an involution. -/
theorem gradeSign_involutive : Function.Involutive (gradeSign ℳ) := fun m ↦ by
  induction m using DirectSum.Decomposition.inductionOn ℳ with
  | zero => simp only [map_zero]
  | add m m' hm hm' => simp only [map_add, hm, hm']
  | @homogeneous i m =>
    rw [gradeSign_of_mem ℳ m.2, map_smul, gradeSign_of_mem ℳ m.2, smul_smul, ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_smul]

end Complexes

section Lift

variable {Q : Type u} [CommRing Q] {M : Type v} [AddCommGroup M] [Module Q M]

/-- The component of degree `n` of a complex, for the cohomological degree $n=-k$, in a larger
universe. -/
def liftGrade (ℳ : ℕ → Submodule Q M) (n : ℤ) : Submodule (ULift.{t} Q) (ULift.{t} M) where
  carrier := {x | x.down ∈ if n ≤ 0 then ℳ (-n).toNat else ⊥}
  zero_mem' := Submodule.zero_mem (if n ≤ 0 then ℳ (-n).toNat else ⊥)
  add_mem' hx hy := Submodule.add_mem (if n ≤ 0 then ℳ (-n).toNat else ⊥) hx hy
  smul_mem' r _ hx := Submodule.smul_mem (if n ≤ 0 then ℳ (-n).toNat else ⊥) r.down hx

variable {ℳ : ℕ → Submodule Q M}

/-- An element of the module in the larger universe has cohomological degree $-k$ if and only if the
underlying element has degree `k`. -/
theorem mem_liftGrade_neg {k : ℕ} {x : ULift.{t} M} :
    x ∈ liftGrade.{u, v, t} ℳ (-(k : ℤ)) ↔ x.down ∈ ℳ k := by
  change (x.down ∈ if -(k : ℤ) ≤ 0 then ℳ (-(-(k : ℤ))).toNat else ⊥) ↔ _
  simp

/-- A complex has no nonzero elements of positive cohomological degree. -/
theorem eq_zero_of_mem_liftGrade {n : ℤ} (hn : 0 < n) {x : ULift.{t} M}
    (hx : x ∈ liftGrade.{u, v, t} ℳ n) : x = 0 := by
  change (x.down ∈ if n ≤ 0 then ℳ (-n).toNat else ⊥) at hx
  rw [ite_eq_right hn.not_ge, Submodule.mem_bot] at hx
  exact ULift.down_injective hx

variable (ℳ) [Decomposition ℳ]

/-- The homogeneous components in a larger universe. -/
noncomputable def liftDecompose : ULift.{t} M →+ ⨁ n : ℤ, liftGrade.{u, v, t} ℳ n :=
  (DirectSum.toAddMonoid fun k : ℕ ↦
    (DirectSum.of (fun n ↦ liftGrade.{u, v, t} ℳ n) (-(k : ℤ))).comp
    { toFun := fun m : ℳ k ↦ ⟨ULift.up m.1, mem_liftGrade_neg.2 m.2⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }).comp
    ((decomposeAddEquiv ℳ).toAddMonoidHom.comp AddEquiv.ulift.toAddMonoidHom)

/-- The decomposition into homogeneous components sends an element of degree `k` to itself, in the
component of cohomological degree $-k$. -/
theorem liftDecompose_of_mem {k : ℕ} {x : ULift.{t} M} (hx : x.down ∈ ℳ k) :
    liftDecompose ℳ x = DirectSum.of (fun n ↦ liftGrade.{u, v, t} ℳ n) (-(k : ℤ))
      ⟨x, mem_liftGrade_neg.2 hx⟩ := by
  change DirectSum.toAddMonoid _ (decompose ℳ x.down) = _
  rw [decompose_of_mem _ hx]
  exact DirectSum.toAddMonoid_of ..

/-- The lifted module is the direct sum of the submodules `liftGrade ℳ n`. -/
noncomputable instance instDecompositionLiftGrade : Decomposition (liftGrade.{u, v, t} ℳ) :=
  Decomposition.ofAddHom _ (liftDecompose ℳ)
    (AddMonoidHom.ext fun x ↦ by
      obtain ⟨x⟩ := x
      induction x using Decomposition.inductionOn ℳ with
      | zero => exact (map_zero _)
      | add x y hx hy =>
        exact (map_add _ (ULift.up x) (ULift.up y)).trans (congrArg₂ (· + ·) hx hy)
      | homogeneous x =>
        rw [AddMonoidHom.comp_apply, liftDecompose_of_mem ℳ (x := ULift.up x.1) x.2,
          coeAddMonoidHom_of]
        rfl)
    (DirectSum.addHom_ext fun n x ↦ by
      rw [AddMonoidHom.comp_apply, coeAddMonoidHom_of, AddMonoidHom.id_apply]
      rcases lt_or_ge 0 n with hn | hn
      · rw [show x = 0 from Subtype.ext (eq_zero_of_mem_liftGrade hn x.2)]
        simp
      · obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat hn
        exact liftDecompose_of_mem ℳ (mem_liftGrade_neg.1 x.2))

end Lift

section Module

open DividedPowers.TateResolution

variable (Q : Type u) [CommRing Q]

/-- A commutative ring in degree zero, as a differential graded algebra. -/
noncomputable def degreeZeroAlgebra : DifferentialGradedAlgebra.{u, u} Q :=
  regradedDifferentialGradedAlgebra (degreeZeroGrade Q Q) 0

/-- The component of degree `n` of a commutative ring in degree zero, as a differential graded
algebra, is that of its grading concentrated in degree zero, regraded cohomologically. -/
theorem degreeZeroAlgebra_grading (n : ℤ) :
    (degreeZeroAlgebra Q).grading n = cohomologicalGrade (degreeZeroGrade Q Q) n :=
  rfl

/-- A commutative ring in degree zero, as a differential graded algebra, is zero in every nonzero
degree. -/
theorem degreeZeroAlgebra_grading_eq_bot {n : ℤ} (hn : n ≠ 0) :
    (degreeZeroAlgebra Q).grading n = ⊥ := by
  refine (degreeZeroAlgebra_grading Q n).trans ?_
  rcases lt_or_ge 0 n with h | h
  · exact cohomologicalGrade_of_pos _ h
  · exact (cohomologicalGrade_of_nonpos _ h).trans (degreeZeroGrade_eq_bot _ _ (by lia))

/-- A homogeneous element of degree `m` of a commutative ring in degree zero is zero unless
`m = 0`. -/
theorem eq_zero_or_eq_zero_of_mem_degreeZeroAlgebra {m : ℤ} {a : Q}
    (ha : a ∈ (degreeZeroAlgebra Q).grading m) : m = 0 ∨ a = 0 := by
  refine or_iff_not_imp_left.2 fun hm ↦ ?_
  rw [degreeZeroAlgebra_grading_eq_bot Q hm] at ha
  exact (Submodule.mem_bot Q).1 ha

/-- For any family $(\mathcal G_n)_{n\in\mathbb Z}$ of submodules of a `Q`-module, an element of
degree `m` of the ring `Q` in degree zero maps $\mathcal G_n$ into $\mathcal G_{n+m}$. -/
theorem smul_mem_of_mem_degreeZeroAlgebra {M : Type w} [AddCommGroup M] [Module Q M]
    (𝒢 : ℤ → Submodule Q M) {m n : ℤ} {a : Q} (ha : a ∈ (degreeZeroAlgebra Q).grading m) {x : M}
    (hx : x ∈ 𝒢 n) : a • x ∈ 𝒢 (n + m) := by
  rcases eq_zero_or_eq_zero_of_mem_degreeZeroAlgebra Q ha with rfl | rfl
  · rw [add_zero]
    exact Submodule.smul_mem _ _ hx
  · rw [zero_smul]
    exact zero_mem _

variable {Q} {M : Type v} [AddCommGroup M] [Module Q M] (ℳ : ℕ → Submodule Q M) [Decomposition ℳ]
  (dM : M →ₗ[Q] M)

/-- The differential in a larger universe. -/
def liftDifferential : ULift.{t} M →ₗ[ULift.{t} Q] ULift.{t} M where
  toFun x := ULift.up (dM x.down)
  map_add' _ _ := congrArg ULift.up (map_add dM _ _)
  map_smul' _ _ := congrArg ULift.up (map_smul dM _ _)

variable {ℳ dM}

omit [Decomposition ℳ] in
/-- The differential of a complex, in the larger universe, maps the elements of cohomological degree
`n` to elements of degree `n + 1`. -/
theorem liftDifferential_mem (h : IsGradedComplex ℳ dM) (n : ℤ) (x : ULift.{t} M)
    (hx : x ∈ liftGrade.{u, v, t} ℳ n) :
    liftDifferential dM x ∈ liftGrade.{u, v, t} ℳ (n + 1) := by
  rcases lt_or_ge 0 n with hn | hn
  · rw [eq_zero_of_mem_liftGrade hn hx, map_zero]
    exact zero_mem _
  · obtain ⟨_ | k, rfl⟩ := Int.exists_eq_neg_ofNat hn
    · rw [show liftDifferential dM x = 0 from
        congrArg ULift.up (h.map_grade_zero _ (mem_liftGrade_neg.1 hx))]
      exact zero_mem _
    · rw [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring]
      exact mem_liftGrade_neg.2 (h.map_mem k _ (mem_liftGrade_neg.1 hx))

/-- A complex, as a right differential graded module over the ground ring. -/
noncomputable def rightComplexModule (h : IsGradedComplex ℳ dM) :
    DifferentialGradedModule.{max u t, max u t, max v t} (degreeZeroAlgebra (ULift.{t} Q)) where
  M := ULift.{t} M
  rmodule := (Module.compHom _ (RingEquiv.toOpposite (ULift.{t} Q)).symm.toRingHom :
    Module (MulOpposite (ULift.{t} Q)) (ULift.{t} M))
  isScalarTower :=
    letI : Module (MulOpposite (ULift.{t} Q)) (ULift.{t} M) :=
      Module.compHom _ (RingEquiv.toOpposite (ULift.{t} Q)).symm.toRingHom
    (⟨fun r a x ↦ mul_smul r (MulOpposite.unop a) x⟩ :
      IsScalarTower (ULift.{t} Q) (MulOpposite (ULift.{t} Q)) (ULift.{t} M))
  grading := liftGrade ℳ
  smul_mem _ _ _ _ hx ha := smul_mem_of_mem_degreeZeroAlgebra _ (liftGrade ℳ) ha hx
  d := liftDifferential dM
  d_comp_d := LinearMap.ext fun x ↦ congrArg ULift.up (h.map_map x.down)
  d_mem := liftDifferential_mem h
  leibniz n _ x a _ _ := by
    let a : ULift.{t} Q := a
    change liftDifferential dM (a • x) = a • liftDifferential dM x +
      (n.negOnePow : ℤ) • ((0 : ULift.{t} Q) • x)
    rw [zero_smul, smul_zero, add_zero, map_smul]

/-- A complex, as a left differential graded module over the ground ring. -/
noncomputable def leftComplexModule {P : Type w} [AddCommGroup P] [Module Q P]
    {𝒢 : ℕ → Submodule Q P} [Decomposition 𝒢] {dP : P →ₗ[Q] P} (h : IsGradedComplex 𝒢 dP) :
    LeftModule.{max u w t} (degreeZeroAlgebra (ULift.{max u w t} Q)) where
  M := ULift.{max u w t} P
  amodule := (inferInstance : Module (ULift.{max u w t} Q) (ULift.{max u w t} P))
  isScalarTower := (inferInstance :
    IsScalarTower (ULift.{max u w t} Q) (ULift.{max u w t} Q) (ULift.{max u w t} P))
  grading := liftGrade 𝒢
  smul_mem m n _ _ ha hx := add_comm n m ▸ smul_mem_of_mem_degreeZeroAlgebra _ (liftGrade 𝒢) ha hx
  d := liftDifferential dP
  d_comp_d := LinearMap.ext fun x ↦ congrArg ULift.up (h.map_map x.down)
  d_mem := liftDifferential_mem h
  leibniz m _ a x ha _ := by
    let a : ULift.{max u w t} Q := a
    change liftDifferential dP (a • x) = (0 : ULift.{max u w t} Q) • x +
      (m.negOnePow : ℤ) • (a • liftDifferential dP x)
    rw [zero_smul, zero_add, map_smul]
    rcases eq_zero_or_eq_zero_of_mem_degreeZeroAlgebra (ULift.{max u w t} Q) (a := a) ha with
      rfl | h0
    · simp
    · rw [h0, zero_smul, smul_zero]

end Module

section Coordinates

variable {Q : Type u} [CommRing Q] {Λ : Type x} {P : Type w} [AddCommGroup P] [Module Q P]
  (b : Module.Basis Λ Q P) (dP : P →ₗ[Q] P) (deg : Λ → ℕ)

/-- The elements of degree `n` of $M\otimes_QP$, in the coordinates given by a basis of `P` with
elements $e_\lambda$ of degree $|e_\lambda|$. -/
def complexCoordsGrade {M : Type v} [AddCommGroup M] [Module Q M] (ℳ : ℕ → Submodule Q M) (n : ℕ) :
    Submodule Q (Λ →₀ M) where
  carrier := {c | ∀ l, c l ∈ if deg l ≤ n then ℳ (n - deg l) else ⊥}
  add_mem' hc hc' l := add_mem (hc l) (hc' l)
  zero_mem' _ := zero_mem _
  smul_mem' r _ hc l := Submodule.smul_mem _ r (hc l)

/-- The coordinates $(q_\lambda m)_\lambda$ of $m\otimes f$, for
$f=\sum_\lambda q_\lambda e_\lambda$. -/
noncomputable def complexCoords (M : Type v) [AddCommGroup M] [Module Q M] (f : P) :
    M →ₗ[Q] (Λ →₀ M) where
  toFun m := (b.repr f).mapRange (· • m) (zero_smul Q m)
  map_add' _ _ := Finsupp.ext fun _ ↦ smul_add _ _ _
  map_smul' _ _ := Finsupp.ext fun _ ↦ smul_comm _ _ _

/-- The coordinate of $m\otimes f$ at $e_\lambda$ is $q_\lambda m$, where $q_\lambda$ is the
coefficient of `f` at $e_\lambda$. -/
@[simp]
theorem complexCoords_apply {M : Type v} [AddCommGroup M] [Module Q M] (f : P) (m : M) (l : Λ) :
    complexCoords b M f m l = b.repr f l • m :=
  rfl

/-- The differential $dm\otimes e_\lambda+(-1)^{|m|}m\otimes de_\lambda$ of $M\otimes_QP$ in
coordinates. -/
noncomputable def complexCoordsD {M : Type v} [AddCommGroup M] [Module Q M]
    (ℳ : ℕ → Submodule Q M) [Decomposition ℳ] (dM : M →ₗ[Q] M) : (Λ →₀ M) →ₗ[Q] (Λ →₀ M) :=
  Finsupp.lsum Q fun l ↦ Finsupp.lsingle l ∘ₗ dM + complexCoords b M (dP (b l)) ∘ₗ gradeSign ℳ

/-- The differential of $m\otimes e_\lambda$ is $dm\otimes e_\lambda+(-1)^{|m|}m\otimes de_\lambda$,
in coordinates; here $(-1)^{|m|}m$ stands for the value at `m` of the sign map `gradeSign`. -/
theorem complexCoordsD_single {M : Type v} [AddCommGroup M] [Module Q M]
    (ℳ : ℕ → Submodule Q M) [Decomposition ℳ] (dM : M →ₗ[Q] M) (l : Λ) (m : M) :
    complexCoordsD b dP ℳ dM (Finsupp.single l m) =
      Finsupp.single l (dM m) + complexCoords b M (dP (b l)) (gradeSign ℳ m) := by
  rw [complexCoordsD]
  exact Finsupp.lsum_single ..

/-- The coordinates in a larger universe. -/
noncomputable def liftCoords (Λ : Type x) (M : Type v) [AddCommGroup M] :
    (Λ →₀ M) ≃+ (ULift.{t} Λ →₀ ULift.{t} M) :=
  (Finsupp.mapRange.addEquiv AddEquiv.ulift.symm).trans (Finsupp.domCongr Equiv.ulift.symm)

/-- The coordinates in the larger universe are the given ones, moved to that universe. -/
@[simp]
theorem liftCoords_apply {M : Type v} [AddCommGroup M] (c : Λ →₀ M) (l : ULift.{t} Λ) :
    liftCoords.{v, x, t} Λ M c l = ULift.up (c l.down) :=
  rfl

/-- The family with the only entry `m`, at $\lambda$, corresponds in the larger universe to the
family with the only entry `m`, at $\lambda$. -/
theorem liftCoords_single {M : Type v} [AddCommGroup M] (l : Λ) (m : M) :
    liftCoords.{v, x, t} Λ M (Finsupp.single l m) = Finsupp.single ⟨l⟩ ⟨m⟩ := by
  classical
  refine Finsupp.ext fun l' ↦ ?_
  rw [liftCoords_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [ULift.ext_iff]
  split_ifs <;> rfl

/-- The basis in a larger universe. -/
noncomputable def liftBasis : Module.Basis (ULift.{t} Λ) (ULift.{t} Q) (ULift.{t} P) :=
  .ofRepr
    { (AddEquiv.ulift.trans b.repr.toAddEquiv).trans (liftCoords Λ Q) with
      map_smul' := fun r y ↦ Finsupp.ext fun l ↦ congrArg ULift.up
        (DFunLike.congr_fun (b.repr.map_smul r.down y.down) l.down) }

/-- The coefficients of an element for the basis in the larger universe are those of the underlying
element for the given basis. -/
theorem liftBasis_repr_apply (y : ULift.{t} P) (l : ULift.{t} Λ) :
    (liftBasis b).repr y l = ULift.up (b.repr y.down l.down) :=
  rfl

/-- The elements of the basis in the larger universe are those of the given basis. -/
theorem liftBasis_apply (l : ULift.{t} Λ) : liftBasis b l = ULift.up (b l.down) := by
  classical
  refine (liftBasis b).repr.injective (Finsupp.ext fun l' ↦ ?_)
  rw [Module.Basis.repr_self, liftBasis_repr_apply, b.repr_self, Finsupp.single_apply,
    Finsupp.single_apply]
  simp only [ULift.down_inj]
  split_ifs <;> rfl

end Coordinates

section QuasiIso

variable {Q : Type u} [CommRing Q] {M : Type v} [AddCommGroup M] [Module Q M]
  {ℳ : ℕ → Submodule Q M} [Decomposition ℳ] {dM : M →ₗ[Q] M} (hℳ : IsGradedComplex ℳ dM)
  {N : Type v'} [AddCommGroup N] [Module Q N]
  {𝒩 : ℕ → Submodule Q N} [Decomposition 𝒩] {dN : N →ₗ[Q] N} (h𝒩 : IsGradedComplex 𝒩 dN)

/-- A linear map in a larger universe. -/
def liftLinearMap (θ : M →ₗ[Q] N) : ULift.{t} M →ₗ[ULift.{t} Q] ULift.{t} N where
  toFun x := ULift.up (θ x.down)
  map_add' _ _ := congrArg ULift.up (map_add θ _ _)
  map_smul' _ _ := congrArg ULift.up (map_smul θ _ _)

/-- A quasi-isomorphism of complexes, as a homomorphism of right differential graded modules over
the ground ring. -/
noncomputable def rightComplexHom {θ : M →ₗ[Q] N} (hθ : IsGradeQuasiIso ℳ dM 𝒩 dN θ) :
    (rightComplexModule.{u, v, max u v v' t} hℳ).Hom
      (rightComplexModule.{u, v', max u v v' t} h𝒩) where
  toFun := liftLinearMap θ
  map_smul a x := congrArg ULift.up (map_smul θ _ _)
  map_grading n x hx := by
    rcases lt_or_ge 0 n with hn | hn
    · obtain rfl := eq_zero_of_mem_liftGrade hn hx
      exact (map_zero (liftLinearMap θ)).symm ▸ zero_mem _
    · obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat hn
      exact mem_liftGrade_neg.2 (hθ.map_mem_grade k _ (mem_liftGrade_neg.1 hx))
  map_d := LinearMap.ext fun x ↦ congrArg ULift.up (hθ.map_differential x.down)

/-- A quasi-isomorphism of complexes $\theta\colon M\to N$ is a quasi-isomorphism of right
differential graded modules over the ground ring in degree zero. -/
theorem isQuasiIsomorphism_rightComplexHom {θ : M →ₗ[Q] N} (hθ : IsGradeQuasiIso ℳ dM 𝒩 dN θ) :
    DifferentialGradedModule.IsQuasiIsomorphism (rightComplexHom.{u, v, v', t} hℳ h𝒩 hθ) := by
  intro n
  rcases lt_or_ge 0 n with hn | hn
  · refine ⟨fun y hy _ ↦ ⟨0, zero_mem _, map_zero _, 0, zero_mem _, ?_⟩, fun x hx _ _ ↦
      ⟨0, zero_mem _, ?_⟩⟩
    · obtain rfl := eq_zero_of_mem_liftGrade hn hy
      exact (map_zero (rightComplexModule h𝒩).d).trans ((congrArg (0 - ·)
        (map_zero (rightComplexHom.{u, v, v', t} hℳ h𝒩 hθ).toFun)).trans (sub_self 0)).symm
    · exact (map_zero _).trans (eq_zero_of_mem_liftGrade hn hx).symm
  · obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat hn
    rw [show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring]
    refine ⟨fun y hy hdy ↦ ?_, fun x hx hdx ⟨z, hz, hzx⟩ ↦ ?_⟩
    · obtain ⟨m, hm, hdm, y', hy', hyy'⟩ := hθ.exists_map_add_differential k _
        (mem_liftGrade_neg.1 hy) (congrArg ULift.down hdy)
      exact ⟨ULift.up m, mem_liftGrade_neg.2 hm, congrArg ULift.up hdm, ULift.up y',
        mem_liftGrade_neg.2 hy', congrArg ULift.up hyy'⟩
    · obtain ⟨m, hm, hmx⟩ := hθ.exists_differential_eq k _ (mem_liftGrade_neg.1 hx)
        (congrArg ULift.down hdx) _ (mem_liftGrade_neg.1 hz) (congrArg ULift.down hzx)
      exact ⟨ULift.up m, mem_liftGrade_neg.2 hm, congrArg ULift.up hmx⟩

variable {Λ : Type x} {P : Type w} [AddCommGroup P] [Module Q P] (b : Module.Basis Λ Q P)
  {𝒢 : ℕ → Submodule Q P} [Decomposition 𝒢] {dP : P →ₗ[Q] P} (h𝒢 : IsGradedComplex 𝒢 dP)
  (deg : Λ → ℕ)

/-- The basis in a larger universe, as a basis of the left differential graded module. -/
noncomputable def leftComplexBasis :
    Module.Basis (ULift.{max u w x t} Λ) (degreeZeroAlgebra (ULift.{max u w x t} Q)).A
      (leftComplexModule.{u, w, max x t} h𝒢).M :=
  (liftBasis b : Module.Basis (ULift.{max u w x t} Λ) (ULift.{max u w x t} Q)
    (ULift.{max u w x t} P))

/-- If $e_\lambda$ has degree `deg λ` in the complex, it has cohomological degree $-\deg\lambda$ in
the associated left differential graded module. -/
theorem leftComplexBasis_mem (hb : ∀ l, b l ∈ 𝒢 (deg l)) (l : ULift.{max u w x t} Λ) :
    leftComplexBasis.{u, w, x, t} b h𝒢 l ∈
      (leftComplexModule.{u, w, max x t} h𝒢).grading (-(deg l.down : ℤ)) := by
  have : liftBasis b l ∈ liftGrade 𝒢 (-(deg l.down : ℤ)) := by
    rw [liftBasis_apply]
    exact mem_liftGrade_neg.2 (hb _)
  exact this

/-- A family of coordinates is of degree `n` in $M\otimes_QP$ if and only if the family in the
larger universe is of cohomological degree $-n$ in the tensor product of the associated differential
graded modules. -/
theorem liftCoords_mem_iff (n : ℕ) (c : Λ →₀ M) :
    liftCoords.{v, x, max u v x t} Λ M c ∈ LeftModule.coordsGrading
        (rightComplexModule.{u, v, max u v x t} hℳ)
        (fun l : ULift.{max u v x t} Λ ↦ -(deg l.down : ℤ)) (-(n : ℤ)) ↔
      c ∈ complexCoordsGrade deg ℳ n := by
  have key (l : Λ) : ULift.up (c l) ∈ liftGrade.{u, v, max u v x t} ℳ (-(n : ℤ) - -(deg l : ℤ)) ↔
      c l ∈ if deg l ≤ n then ℳ (n - deg l) else ⊥ := by
    by_cases h : deg l ≤ n
    · rw [ite_eq_left h, show -(n : ℤ) - -(deg l : ℤ) = -((n - deg l : ℕ) : ℤ) by lia]
      exact mem_liftGrade_neg
    · rw [ite_eq_right h]
      refine ⟨fun hc ↦ congrArg ULift.down (eq_zero_of_mem_liftGrade (by lia) hc), fun hc ↦ ?_⟩
      rw [(Submodule.mem_bot Q).1 hc]
      exact zero_mem _
  exact LeftModule.mem_coordsGrading_iff.trans
    ⟨fun h l ↦ (key l).1 (h ⟨l⟩), fun h l ↦ (key l.down).2 (h l.down)⟩

/-- The differential of $M\otimes_QP$ in coordinates corresponds in the larger universe to the
differential of the tensor product of the associated differential graded modules. -/
theorem liftCoords_complexCoordsD (c : Λ →₀ M) :
    liftCoords.{v, x, max u v w x t} Λ M (complexCoordsD b dP ℳ dM c) =
      LeftModule.coordsD (leftComplexBasis.{u, w, x, max v t} b h𝒢)
        (rightComplexModule.{u, v, max u v w x t} hℳ)
        (liftCoords.{v, x, max u v w x t} Λ M c) := by
  induction c using Finsupp.induction_linear with
  | zero =>
    exact (congrArg _ (map_zero _)).trans ((map_zero _).trans
      ((congrArg _ (map_zero _)).trans (map_zero _)).symm)
  | add c c' hc hc' =>
    rw [map_add, map_add, hc, hc', map_add]
    exact (map_add _ _ _).symm
  | single l m =>
    induction m using Decomposition.inductionOn ℳ with
    | zero =>
      rw [Finsupp.single_zero]
      exact (congrArg _ (map_zero _)).trans ((map_zero _).trans
        ((congrArg _ (map_zero _)).trans (map_zero _)).symm)
    | add m m' hm hm' =>
      rw [Finsupp.single_add, map_add, map_add, hm, hm', map_add]
      exact (map_add _ _ _).symm
    | @homogeneous i m =>
      have hm : ULift.up m.1 ∈ liftGrade.{u, v, max u v w x t} ℳ (-(i : ℤ)) :=
        mem_liftGrade_neg.2 m.2
      rw [complexCoordsD_single, liftCoords_single, map_add, liftCoords_single,
        gradeSign_of_mem ℳ m.2]
      refine Eq.trans ?_ (LeftModule.coordsD_single (leftComplexBasis.{u, w, x, max v t} b h𝒢)
        (rightComplexModule.{u, v, max u v w x t} hℳ) ⟨l⟩ hm).symm
      refine congrArg (_ + ·) (Finsupp.ext fun l' ↦ ?_)
      have hb : leftComplexBasis.{u, w, x, max v t} b h𝒢 ⟨l⟩ = ULift.up (b l) := liftBasis_apply b _
      rw [hb]
      refine congrArg ULift.up (?_ : b.repr (dP (b l)) l'.down • ((-1 : Q) ^ i • m.1) =
        ((-(i : ℤ)).negOnePow : ℤ) • (b.repr (dP (b l)) l'.down • m.1))
      rw [smul_comm, Int.negOnePow_neg, Int.negOnePow_def, zpow_natCast]
      rcases Nat.even_or_odd i with hi | hi <;> simp [hi.neg_one_pow]

include hℳ h𝒩 h𝒢 in
/-- If $P$ is a complex with a basis of homogeneous elements and $\theta : M \to N$ a
quasi-isomorphism of complexes, then $\theta \otimes_Q P$, in coordinates, is a quasi-isomorphism
[Avr98, Proposition 1.3.2]. -/
theorem IsGradeQuasiIso.mapRange_complexCoords (hb : ∀ l, b l ∈ 𝒢 (deg l)) {θ : M →ₗ[Q] N}
    (hθ : IsGradeQuasiIso ℳ dM 𝒩 dN θ) :
    IsGradeQuasiIso (complexCoordsGrade deg ℳ) (complexCoordsD b dP ℳ dM)
      (complexCoordsGrade deg 𝒩) (complexCoordsD b dP 𝒩 dN) (Finsupp.mapRange.linearMap θ) := by
  let V := rightComplexModule.{u, v, max u v v' w x} hℳ
  let V' := rightComplexModule.{u, v', max u v v' w x} h𝒩
  let B := leftComplexBasis.{u, w, x, max v v'} b h𝒢
  let β : V ⟶ V' := rightComplexHom.{u, v, v', max w x} hℳ h𝒩 hθ
  let L := liftCoords.{v, x, max u v v' w x} Λ M
  let L' := liftCoords.{v', x, max u v v' w x} Λ N
  have hB := leftComplexBasis_mem.{u, w, x, max v v'} b h𝒢 deg hb
  have hL (n : ℕ) (c : Λ →₀ M) := liftCoords_mem_iff.{u, v, x, max v' w} hℳ deg n c
  have hL' (n : ℕ) (c : Λ →₀ N) := liftCoords_mem_iff.{u, v', x, max v w} h𝒩 deg n c
  have hd (c : Λ →₀ M) : L (complexCoordsD b dP ℳ dM c) = LeftModule.coordsD B V (L c) :=
    liftCoords_complexCoordsD.{u, v, w, x, v'} hℳ b h𝒢 c
  have hd' (c : Λ →₀ N) : L' (complexCoordsD b dP 𝒩 dN c) = LeftModule.coordsD B V' (L' c) :=
    liftCoords_complexCoordsD.{u, v', w, x, v} h𝒩 b h𝒢 c
  have hθL (c : Λ →₀ M) : L' (Finsupp.mapRange.linearMap θ c) = LeftModule.coordsMap _ β (L c) :=
    Finsupp.ext fun _ ↦ rfl
  obtain ⟨h₁, h₂⟩ := CochainComplex.quasiIso_ofEndomorphismMap_iff.1
    (LeftModule.quasiIso_coordsComplexMap B
      (fun k hk ↦ degreeZeroAlgebra_grading_eq_bot _ hk.ne') hB (N := 0)
      (fun k hk ↦ (Submodule.eq_bot_iff _).2 fun y hy ↦ eq_zero_of_mem_liftGrade hk hy)
      (isQuasiIsomorphism_rightComplexHom.{u, v, v', max w x} hℳ h𝒩 hθ))
  exact isGradeQuasiIso_of_addEquiv L L' (X := LeftModule.coordsGrading V _)
    (Y := LeftModule.coordsGrading V' _) (D := LeftModule.coordsD B V)
    (D' := LeftModule.coordsD B V') (f := LeftModule.coordsMap _ β) hL hL' hd hd' hθL
    (fun _ _ ↦ LeftModule.coordsMap_mem_grading β) (LeftModule.coordsMap_coordsD B hB β) h₁ h₂

end QuasiIso

end DifferentialGraded
