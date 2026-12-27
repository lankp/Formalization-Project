/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.DivisorFunctions.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.DivisorSheaf.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Regular
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.WeilDivisor.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.RegularCodimensionOne
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPullback
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.Basic
import StacksFrontier.AlgebraicGeometry.Properties.NormalCodimensionOne
import StacksFrontier.AlgebraicGeometry.Properties.NormalStalkDvr

/-!
# The module of a divisor on an affine scheme

Let `X` be the spectrum of a normal Noetherian domain `S` and `D` a Weil divisor.  The sections of
$\mathcal{O}_X(D)$ form a nonzero finite submodule of the fraction field, and they generate, over
the local ring at a prime divisor `P`, the elements `f` with
$\operatorname{ord}_P(f) \geq -\operatorname{coeff}_P(D)$.

## Main results

* `AlgebraicGeometry.divisorSheafSectionsEquiv`: the comparison with the sheaf $\mathcal{O}_X(D)$.
* `AlgebraicGeometry.divisorFunctions_ne_bot_and_fg`: the module is nonzero and finite.
* `AlgebraicGeometry.mem_span_stalk_divisorFunctions_iff`: the module over the local ring at a prime
  divisor.
* `AlgebraicGeometry.divisorFunctions_eq_one_div`: the module of `D` consists of the functions which
  multiply that of `-D` into `S`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.30.
-/

public section

open CategoryTheory TopologicalSpace Order

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

namespace Scheme

/-! ### Orders on integral schemes -/

theorem ord_inv {f : X.functionField} (hf : f ≠ 0) (x : X) : X.ord f⁻¹ x = -X.ord f x := by
  have h := ord_mul (x := x) hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, ord_one] at h
  lia

variable [IsNormal X]

/-- An element of the local ring at a point of codimension one has nonnegative order. -/
theorem ord_algebraMap_stalk_nonneg {x : X} (a : X.presheaf.stalk x) :
    0 ≤ X.ord (algebraMap (X.presheaf.stalk x) X.functionField a) x := by
  by_cases hx : coheight x = 1
  swap
  · rw [ord_eq_zero_of_coheight_neq_one hx]
  by_cases ha : algebraMap (X.presheaf.stalk x) X.functionField a = 0
  · simp [ha]
  · exact (mem_range_algebraMap_stalk_iff_zero_le_ord hx ha).1 ⟨a, rfl⟩

/-- A global function has no poles. -/
theorem ord_germToFunctionField_nonneg (t : Γ(X, ⊤)) (x : X) :
    0 ≤ X.ord (X.germToFunctionField ⊤ t) x :=
  algebraMap_germ_eq_germToFunctionField X (U := ⊤) (x := x) trivial t ▸
    ord_algebraMap_stalk_nonneg _

/-- An element of the local ring at a point of codimension one which is not a unit has positive
order. -/
theorem ord_algebraMap_stalk_pos {x : X} (hx : coheight x = 1) {a : X.presheaf.stalk x} (ha : a ≠ 0)
    (hu : ¬IsUnit a) : 0 < X.ord (algebraMap (X.presheaf.stalk x) X.functionField a) x := by
  have h0 : algebraMap (X.presheaf.stalk x) X.functionField a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ha
  refine lt_of_le_of_ne (ord_algebraMap_stalk_nonneg a) fun h ↦ hu ?_
  obtain ⟨b, hb⟩ := (mem_range_algebraMap_stalk_iff_zero_le_ord hx (inv_ne_zero h0)).2
    (by rw [ord_inv h0, ← h, neg_zero])
  refine IsUnit.of_mul_eq_one b (IsFractionRing.injective (X.presheaf.stalk x) X.functionField ?_)
  rw [map_mul, hb, mul_inv_cancel₀ h0, map_one]

/-- A function on an affine scheme which does not vanish at `y` and has arbitrarily large orders at
finitely many points of codimension one which do not specialize to `y`. -/
theorem exists_mem_basicOpen_forall_le_ord [IsAffine X] {T : Set X} (hT : T.Finite)
    (h1 : ∀ x ∈ T, coheight x = 1) {y : X} (hy : ∀ x ∈ T, ¬x ⤳ y) (m : X → ℕ) :
    ∃ t : Γ(X, ⊤), y ∈ X.basicOpen t ∧ ∀ x ∈ T, m x ≤ X.ord (X.germToFunctionField ⊤ t) x := by
  have key (x : X) (hx : x ∈ T) : ∃ a : Γ(X, ⊤), y ∈ X.basicOpen a ∧ x ∉ X.basicOpen a := by
    obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, hya, ha⟩ := (isBasis_basicOpen X).mem_nhds_iff.1
      ((isClosed_closure (s := {x})).isOpen_compl.mem_nhds
        fun h ↦ hy x hx (specializes_iff_mem_closure.2 h))
    exact ⟨a, hya, fun h ↦ ha h (subset_closure rfl)⟩
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | @insert x T hxT hT ih =>
    obtain ⟨t, hyt, ht⟩ := ih (fun z hz ↦ h1 z (.inr hz)) (fun z hz ↦ hy z (.inr hz))
      fun z hz ↦ key z (.inr hz)
    obtain ⟨a, hya, hxa⟩ := key x (.inl rfl)
    have hne {b : Γ(X, ⊤)} (hb : y ∈ X.basicOpen b) : X.germToFunctionField ⊤ b ≠ 0 := by
      refine (map_ne_zero_iff _ (X.germToFunctionField_injective ⊤)).2 ?_
      rintro rfl
      simp at hb
    have hpos : 1 ≤ X.ord (X.germToFunctionField ⊤ a) x := by
      rw [← algebraMap_germ_eq_germToFunctionField X (U := ⊤) (x := x) trivial a]
      refine ord_algebraMap_stalk_pos (h1 x (.inl rfl)) (fun h ↦ hne hya ?_)
        fun h ↦ hxa ((X.mem_basicOpen a x trivial).2 h)
      rw [← algebraMap_germ_eq_germToFunctionField X (U := ⊤) (x := x) trivial a]
      exact (congrArg _ h).trans (map_zero _)
    refine ⟨a ^ m x * t, ?_, fun z hz ↦ ?_⟩
    · rw [X.mem_basicOpen (U := ⊤) _ y trivial] at hya hyt ⊢
      rw [map_mul, map_pow]
      exact (hya.pow _).mul hyt
    · rw [map_mul, map_pow, ord_mul (pow_ne_zero _ (hne hya)) (hne hyt), ord_pow (hne hya)]
      obtain rfl | hz := hz
      · nlinarith [ord_germToFunctionField_nonneg t z, Int.natCast_nonneg (m z)]
      · nlinarith [ord_germToFunctionField_nonneg a z, ht z hz, Int.natCast_nonneg (m x)]

omit [IsNormal X] in
theorem ord_smul (t : Γ(X, ⊤)) (f : X.functionField) (h : t • f ≠ 0) (z : X) :
    X.ord (t • f) z = X.ord (X.germToFunctionField ⊤ t) z + X.ord f z := by
  have e : t • f = X.germToFunctionField ⊤ t * f := Algebra.smul_def t f
  rw [e] at h ⊢
  exact ord_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)

/-- An element of the function field of order `n` at a point of codimension one. -/
theorem exists_ord_eq {x : X} (hx : coheight x = 1) (n : ℤ) :
    ∃ f : X.functionField, f ≠ 0 ∧ X.ord f x = n := by
  obtain ⟨f, hf⟩ := exists_orderAt_eq hx n
  exact ⟨_, (f.isUnit.map X.genericFunctionsEquiv).ne_zero, (orderAt_eq_ord _ x).symm.trans hf⟩

/-- A function which does not vanish at `x` has order zero there. -/
theorem ord_eq_zero_of_mem_basicOpen {t : Γ(X, ⊤)} {x : X} (hx : x ∈ X.basicOpen t) :
    X.ord (X.germToFunctionField ⊤ t) x = 0 := by
  obtain ⟨b, hb⟩ := ((X.mem_basicOpen (U := ⊤) t x trivial).1 hx).exists_right_inv
  rw [← algebraMap_germ_eq_germToFunctionField X (U := ⊤) (x := x) trivial t]
  have h := congrArg (algebraMap (X.presheaf.stalk x) X.functionField) hb
  rw [map_mul, map_one] at h
  have h' := ord_mul (x := x) (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h)
  rw [h, ord_one] at h'
  linarith [ord_algebraMap_stalk_nonneg (X.presheaf.germ ⊤ x trivial t),
    ord_algebraMap_stalk_nonneg b]

/-- A rational function is a global section if and only if it has no poles. -/
theorem mem_one_iff_forall_ord_nonneg {f : X.functionField} :
    f ∈ (1 : Submodule Γ(X, ⊤) X.functionField) ↔ ∀ x : X, coheight x = 1 → 0 ≤ X.ord f x := by
  rw [Submodule.mem_one]
  constructor
  · rintro ⟨a, rfl⟩ x -
    exact ord_germToFunctionField_nonneg a x
  · intro h
    by_cases h0 : f = 0
    · exact ⟨0, by rw [map_zero, h0]⟩
    · exact exists_globalSection_of_forall_mem_range_stalk fun x ↦
        mem_range_algebraMap_stalk_of_forall_zero_le_ord x h0 fun y hy _ ↦ h y hy

end Scheme

variable [IsNormal X]

/-! ### The sections of the sheaf of a divisor -/

section Sections

variable {D : AlgebraicCycle X ℤ} {U : X.Opens} [Nonempty U]

theorem mem_divisorFunctions_iff {f : X.functionField} :
    f ∈ divisorFunctions D U ↔ f ≠ 0 → ∀ x ∈ U, coheight x = 1 → 0 ≤ X.ord f x + D x := Iff.rfl

theorem genericFunctionsEquiv_mem_divisorFunctions_iff {f : X.GenericFunctions} :
    X.genericFunctionsEquiv f ∈ divisorFunctions D U ↔ IsDivisorSection D U f := by
  have h (x : X) : f (X.componentGenericPoint x) ≠ 0 ↔ X.genericFunctionsEquiv f ≠ 0 := by
    rw [← Scheme.eq_componentGenericPoint (η := ⟨genericPoint X, X.genericPoint_mem_genericPoints⟩)
      ((genericPoint_spec X).specializes (Set.mem_univ x))]
    exact Iff.rfl
  simp only [mem_divisorFunctions_iff, IsDivisorSection, h, Scheme.orderAt_eq_ord]
  tauto

/-- **The sections of the sheaf $\mathcal{O}_X(D)$ over `U`** are the elements of the function field
which satisfy the condition of Definition 9.2 (1). -/
@[expose]
noncomputable def divisorSheafSectionsEquiv (D : AlgebraicCycle X ℤ) (U : X.Opens) [Nonempty U] :
    Γ(divisorSheaf D, U) ≃ₗ[Γ(X, U)] divisorFunctions D U :=
  have hU : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 (by simpa using ‹Nonempty U›)
  LinearEquiv.ofBijective
    { toFun := fun s ↦ ⟨X.genericFunctionsEquiv (divisorSheafValues D U s),
        genericFunctionsEquiv_mem_divisorFunctions_iff.2 (isDivisorSection_divisorSheafValues s)⟩
      map_add' := fun s t ↦ Subtype.ext (by simp only [map_add, Submodule.coe_add])
      map_smul' := fun r s ↦ Subtype.ext (divisorSheafValues_smul r s hU) }
    ⟨fun s t h ↦ divisorSheaf_section_ext fun η _ ↦ congrFun
        (X.genericFunctionsEquiv.injective (Subtype.ext_iff.1 h)) η, fun f ↦ by
      obtain ⟨g, hg⟩ := X.genericFunctionsEquiv.surjective f.1
      obtain ⟨s, hs⟩ := exists_divisorSheafValues_eq
        (genericFunctionsEquiv_mem_divisorFunctions_iff.1 (hg ▸ f.2))
      exact ⟨s, Subtype.ext ((hs ⟨_, X.genericPoint_mem_genericPoints⟩ hU).trans hg)⟩⟩

@[simp]
theorem coe_divisorSheafSectionsEquiv (s : Γ(divisorSheaf D, U)) :
    (divisorSheafSectionsEquiv D U s : X.functionField) =
      X.genericFunctionsEquiv (divisorSheafValues D U s) := rfl

end Sections

/-! ### The module of a divisor on an affine scheme -/

variable [IsAffine X] (D : AlgebraicCycle X ℤ)

/-- **Lemma 9.30 (1)** (`lem:vanishing-divisorial-base-change-finite`).

Source statement: "Let $S$ be a normal Noetherian domain with fraction field $L$ and $D$ a Weil
divisor on $\operatorname{Spec}(S)$.  [...]  The $S$-module
$\Gamma(\operatorname{Spec}(S),\mathcal{O}_{\operatorname{Spec}(S)}(D))$ is nonzero and finite."

The affine scheme `X` stands for $\operatorname{Spec}(S)$.  The module of sections is the submodule
`AlgebraicGeometry.divisorFunctions D ⊤` of the function field, by
`AlgebraicGeometry.divisorSheafSectionsEquiv`. -/
@[paper Lan26m "lem:vanishing-divisorial-base-change-finite"]
theorem divisorFunctions_ne_bot_and_fg :
    divisorFunctions D (⊤ : X.Opens) ≠ ⊥ ∧ (divisorFunctions D (⊤ : X.Opens)).FG := by
  have : IsNoetherianRing Γ(X, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top X⟩
  obtain ⟨c, hc, hc'⟩ := Scheme.exists_mem_basicOpen_forall_le_ord
    (D.finite_support_of_compactSpace.inter_of_left {x | coheight x = 1}) (fun x hx ↦ hx.2)
    (y := genericPoint X) (fun x hx h ↦ by
      have h0 := mem_genericPoints_iff_coheight_eq_zero.1 X.genericPoint_mem_genericPoints
      have e : x = genericPoint X :=
        h.antisymm ((genericPoint_spec X).specializes (Set.mem_univ x)) |>.eq
      exact one_ne_zero ((hx.2.symm.trans (congrArg _ e)).trans h0))
    fun x ↦ (D x).natAbs
  have hc0 : X.germToFunctionField ⊤ c ≠ 0 :=
    ((X.mem_basicOpen (U := ⊤) c _ trivial).1 hc).ne_zero
  have key (x : X) (hx : coheight x = 1) : |D x| ≤ X.ord (X.germToFunctionField ⊤ c) x := by
    by_cases h : D x = 0
    · rw [h, abs_zero]
      exact Scheme.ord_germToFunctionField_nonneg c x
    · exact Int.natCast_natAbs (D x) ▸ hc' x ⟨h, hx⟩
  constructor
  · refine (Submodule.ne_bot_iff _).2 ⟨_, fun _ x _ hx ↦ ?_, hc0⟩
    linarith [key x hx, neg_abs_le (D x)]
  · let φ : X.functionField →ₗ[Γ(X, ⊤)] X.functionField := LinearMap.lsmul _ _ c
    have hφ : Function.Injective φ := fun a b h ↦ mul_left_cancel₀ hc0 h
    refine Submodule.fg_of_fg_map_injective φ hφ ?_
    have h1 : (1 : Submodule Γ(X, ⊤) X.functionField).FG := by
      rw [Submodule.one_eq_span]
      exact Submodule.fg_span_singleton _
    refine h1.of_le (Submodule.map_le_iff_le_comap.2 fun f hf ↦ ?_)
    refine Scheme.mem_one_iff_forall_ord_nonneg.2 fun x hx ↦ ?_
    change 0 ≤ X.ord (c • f) x
    by_cases h : c • f = 0
    · simp [h]
    · rw [Scheme.ord_smul c f h]
      linarith [hf (right_ne_zero_of_smul h) x trivial hx, key x hx, le_abs_self (D x)]

/-- An element of the function field which satisfies the condition at `x` satisfies it everywhere
after multiplication by a function which does not vanish at `x`. -/
theorem exists_mem_basicOpen_smul_mem_divisorFunctions {x : X} (hx : coheight x = 1)
    {f : X.functionField} (h : 0 ≤ X.ord f x + D x) :
    ∃ t : Γ(X, ⊤), x ∈ X.basicOpen t ∧ t • f ∈ divisorFunctions D ⊤ := by
  let T : Set X := {z | coheight z = 1 ∧ X.ord f z + D z < 0}
  have hT : T.Finite := by
    refine (D.finite_support_of_compactSpace.union (Stacks.Chow.finite_support_ord f)).subset
      fun z hz ↦ ?_
    by_contra hn
    rw [Set.mem_union, not_or, Function.notMem_support, Function.notMem_support] at hn
    exact absurd hz.2 (by rw [hn.2, show D z = 0 from hn.1]; decide)
  obtain ⟨t, hxt, ht⟩ := Scheme.exists_mem_basicOpen_forall_le_ord hT (fun z hz ↦ hz.1) (y := x)
    (fun z hz hzx ↦ by
      obtain rfl := eq_of_specializes_of_coheight_le_one hzx hz.1.ge hx.le
      exact absurd h (not_le.2 hz.2)) fun z ↦ (X.ord f z + D z).natAbs
  refine ⟨t, hxt, fun h0 z _ hz ↦ ?_⟩
  rw [Scheme.ord_smul t f h0]
  by_cases hzT : X.ord f z + D z < 0
  · have := ht z ⟨hz, hzT⟩
    lia
  · linarith [Scheme.ord_germToFunctionField_nonneg t z]

/-- The module of `D` contains an element of the smallest order allowed at a prime divisor. -/
theorem exists_mem_divisorFunctions_ord_eq {x : X} (hx : coheight x = 1) :
    ∃ f ∈ divisorFunctions D ⊤, f ≠ 0 ∧ X.ord f x = -D x := by
  obtain ⟨f, hf, h⟩ := Scheme.exists_ord_eq hx (-D x)
  obtain ⟨t, hxt, ht⟩ := exists_mem_basicOpen_smul_mem_divisorFunctions D hx
    (by rw [h, neg_add_cancel])
  have h0 : t • f ≠ 0 := (Algebra.smul_def t f).trans_ne (mul_ne_zero
    (((X.mem_basicOpen (U := ⊤) t x trivial).1 hxt).map
      (algebraMap (X.presheaf.stalk x) X.functionField) |>.ne_zero |>
        (Scheme.algebraMap_germ_eq_germToFunctionField X (U := ⊤) (x := x) trivial t).symm.trans_ne)
    hf)
  exact ⟨_, ht, h0, by rw [Scheme.ord_smul t f h0, Scheme.ord_eq_zero_of_mem_basicOpen hxt, h,
    zero_add]⟩

/-- **Lemma 9.30 (2)** (`lem:vanishing-divisorial-base-change-stalk`).

Source statement: "Let $P$ be a prime divisor of $\operatorname{Spec}(S)$ with generic point $\xi$.
Then the $\mathcal{O}_{\operatorname{Spec}(S),\xi}$-submodule of $L$ generated by
$\Gamma(\operatorname{Spec}(S),\mathcal{O}_{\operatorname{Spec}(S)}(D))$ consists of zero and the
nonzero $f \in L$ with $\operatorname{ord}_P(f) \geq -\operatorname{coeff}_P(D)$."

A prime divisor is given by its generic point `x`, a point of codimension one. -/
@[paper Lan26m "lem:vanishing-divisorial-base-change-stalk"]
theorem mem_span_stalk_divisorFunctions_iff {x : X} (hx : coheight x = 1) {f : X.functionField} :
    f ∈ Submodule.span (X.presheaf.stalk x)
        (divisorFunctions D (⊤ : X.Opens) : Set X.functionField) ↔ f = 0 ∨ -D x ≤ X.ord f x := by
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem f hf => exact or_iff_not_imp_left.2 fun h ↦ by linarith [hf h x trivial hx]
    | zero => exact .inl rfl
    | add f g _ _ hf hg =>
      by_cases h : f + g = 0
      · exact .inl h
      obtain rfl | hf := hf
      · rwa [zero_add]
      obtain rfl | hg := hg
      · rw [add_zero]
        exact .inr hf
      have := isDiscreteValuationRing_stalk_of_coheight_eq_one hx
      exact .inr ((le_min hf hg).trans (Scheme.ord_add h))
    | smul a f _ hf =>
      rw [Algebra.smul_def]
      by_cases h : algebraMap (X.presheaf.stalk x) X.functionField a * f = 0
      · exact .inl h
      right
      rw [Scheme.ord_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
      linarith [hf.resolve_left (right_ne_zero_of_mul h), Scheme.ord_algebraMap_stalk_nonneg a]
  · intro hf
    by_cases h0 : f = 0
    · exact h0 ▸ zero_mem _
    obtain ⟨t, hxt, ht⟩ := exists_mem_basicOpen_smul_mem_divisorFunctions D hx
      (by linarith [hf.resolve_left h0])
    obtain ⟨b, hb⟩ := ((X.mem_basicOpen (U := ⊤) t x trivial).1 hxt).exists_left_inv
    have e : b • t • f = f := by
      rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc]
      refine (congrArg (· * f) ?_).trans (one_mul f)
      refine (congrArg (_ * ·) (Scheme.algebraMap_germ_eq_germToFunctionField X (U := ⊤) (x := x)
        trivial t).symm).trans ?_
      rw [← map_mul, hb, map_one]
    exact e ▸ Submodule.smul_mem _ b (Submodule.subset_span ht)

/-- The module of `D` consists of the elements of the function field which multiply the module of
`-D` into the ring. -/
theorem divisorFunctions_eq_one_div :
    divisorFunctions D (⊤ : X.Opens) = 1 / divisorFunctions (-D) ⊤ := by
  ext f
  rw [Submodule.mem_div_iff_forall_mul_mem]
  constructor
  · refine fun hf g hg ↦ Scheme.mem_one_iff_forall_ord_nonneg.2 fun x hx ↦ ?_
    by_cases h : f * g = 0
    · simp [h]
    have h₁ := hf (left_ne_zero_of_mul h) x trivial hx
    have h₂ : 0 ≤ X.ord g x + -D x := hg (right_ne_zero_of_mul h) x trivial hx
    rw [Scheme.ord_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
    linarith
  · intro h hf x _ hx
    obtain ⟨g, hg, hg0, e⟩ := exists_mem_divisorFunctions_ord_eq (-D) hx
    have h' := Scheme.mem_one_iff_forall_ord_nonneg.1 (h g hg) x hx
    rw [Scheme.ord_mul hf hg0, e] at h'
    exact h'.trans_eq (congrArg _ (neg_neg (D x)))

end AlgebraicGeometry
