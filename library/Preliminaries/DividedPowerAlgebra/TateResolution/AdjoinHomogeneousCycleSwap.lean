/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.AdjoinHomogeneousCycleEquiv

/-!
# The order of the variables

The complex underlying $A\langle X \mid \partial(X) = z\rangle$, for a finite sequence `z` of
homogeneous cycles, does not depend on the order in which the variables are adjoined.  For two
variables the isomorphism $C\langle x\rangle\langle y\rangle \cong C\langle y\rangle\langle
x\rangle$ exchanges the coefficients, with a sign on that of $xy$ if both variables are exterior.

## Main definitions

In the namespace `DividedPowers.TateResolution.StrictCommDGAlgebra.Under`:

* `swapDivDiv`, `swapDivExt`, `swapExtExt`: the isomorphisms for two variables, according to
  their kinds.

## Main results

In the namespace `DividedPowers.TateResolution.StrictCommDGAlgebra.Under`:

* `nonempty_chainEquiv_adjoinList_of_perm`: the isomorphism for a permutation of the cycles.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Construction 6.1.1.

## Tags

Tate resolution, divided power variable, exterior variable, permutation
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v

open EvenVariableAlgebra

section Graded

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A}

/-- Two successive shifts of the degrees. -/
theorem mem_ite_ite_iff {a b n : ℕ} {x : A} :
    (if a ≤ n then (x ∈ if b ≤ n - a then 𝒜 (n - a - b) else ⊥) else x = 0) ↔
      x ∈ if a + b ≤ n then 𝒜 (n - (a + b)) else ⊥ := by
  by_cases ha : a ≤ n
  · by_cases hb : b ≤ n - a
    · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left (by lia), Nat.sub_sub]
    · rw [ite_eq_left ha, ite_eq_right hb, ite_eq_right (by lia)]
  · rw [ite_eq_right ha, ite_eq_right (by lia), Submodule.mem_bot]

/-- The shifted degrees of an element of $A\langle x\rangle$ in coefficients, for a divided power
variable. -/
theorem mem_ite_evenGrade_iff {D k n : ℕ} {x : EvenVariableAlgebra A} :
    (x ∈ if k ≤ n then EvenVariableAlgebra.grade 𝒜 D (n - k) else ⊥) ↔
      ∀ i, x.coeff i ∈ if k + i * D ≤ n then 𝒜 (n - (k + i * D)) else ⊥ := by
  simp only [← mem_ite_ite_iff]
  split_ifs with h
  · exact Iff.rfl
  · exact ⟨fun h i ↦ by rw [(Submodule.mem_bot R).1 h]; simp, fun h ↦ (Submodule.mem_bot R).2
      (EvenVariableAlgebra.ext (Finsupp.ext h))⟩

/-- The shifted degrees of an element of $A\langle x\rangle$ in coefficients, for an exterior
variable. -/
theorem mem_ite_oddGrade_iff [GradedAlgebra 𝒜] {D k n : ℕ} {x : OddVariableExtension 𝒜 D} :
    (x ∈ if k ≤ n then OddVariableExtension.grade 𝒜 D (n - k) else ⊥) ↔
      ((OddVariableExtension.coefficients 𝒜 D x).1 ∈ if k ≤ n then 𝒜 (n - k) else ⊥) ∧
        (OddVariableExtension.coefficients 𝒜 D x).2 ∈
          if k + D ≤ n then 𝒜 (n - (k + D)) else ⊥ := by
  rw [← mem_ite_ite_iff]
  by_cases h : k ≤ n
  · simp only [ite_eq_left h]
    exact OddVariableExtension.mem_grade_coefficients_iff 𝒜 D _ x
  · simp only [ite_eq_right h]
    rw [Submodule.mem_bot, Submodule.mem_bot, ← Prod.mk_eq_zero,
      ← (OddVariableExtension.coefficients 𝒜 D).map_eq_zero_iff]

/-- The degrees of the coefficients of an element of $A\langle x\rangle\langle y\rangle$, for
divided power variables. -/
theorem mem_grade_grade_iff {D D' n : ℕ} {w : EvenVariableAlgebra (EvenVariableAlgebra A)} :
    w ∈ EvenVariableAlgebra.grade (EvenVariableAlgebra.grade 𝒜 D) D' n ↔
      ∀ j i, (w.coeff j).coeff i ∈ if j * D' + i * D ≤ n then 𝒜 (n - (j * D' + i * D)) else ⊥ :=
  forall_congr' fun _ ↦ mem_ite_evenGrade_iff

end Graded

namespace EvenVariableAlgebra

variable {B O : Type v} [Ring B] [Ring O]

/-- The coefficients of a constant of $B\langle x\rangle\langle y\rangle$. -/
theorem coeff_coeff_coeffEmbedding (b : B) (i j : ℕ) :
    ((coeffEmbedding (coeffEmbedding b)).coeff i).coeff j = if i = 0 ∧ j = 0 then b else 0 := by
  rcases eq_or_ne i 0 with rfl | hi
  · rcases eq_or_ne j 0 with rfl | hj
    · simp [Finsupp.single_eq_same]
    · simp [Finsupp.single_eq_of_ne, hj]
  · simp [Finsupp.single_eq_of_ne, hi]

/-- The isomorphism of $B\langle x\rangle\times B\langle x\rangle$ and of the $\sum c_ix^{(i)}$ with
coefficients in an algebra `O` isomorphic to $B\times B$ as a group. -/
noncomputable def pairAddEquiv (c : O ≃+ B × B) :
    EvenVariableAlgebra B × EvenVariableAlgebra B ≃+ EvenVariableAlgebra O where
  toFun p := ⟨Finsupp.zipWith (fun a b ↦ c.symm (a, b)) (map_zero c.symm) p.1.coeff p.2.coeff⟩
  invFun x := (⟨x.coeff.mapRange (fun t ↦ (c t).1) (by simp)⟩,
    ⟨x.coeff.mapRange (fun t ↦ (c t).2) (by simp)⟩)
  left_inv p := by ext i <;> simp
  right_inv x := by ext i; simp
  map_add' p q := by
    ext i
    simp [← map_add]

private theorem apply_coeff_pairAddEquiv (c : O ≃+ B × B)
    (p : EvenVariableAlgebra B × EvenVariableAlgebra B) (i : ℕ) :
    c ((pairAddEquiv c p).coeff i) = (p.1.coeff i, p.2.coeff i) := by
  simp [pairAddEquiv]

end EvenVariableAlgebra

namespace StrictCommDGAlgebra.Under

variable {R : Type u} [CommRing R] {A : StrictCommDGAlgebra.{u, v} R}

/-- The inverse of an isomorphism over the identity of `A`. -/
def ChainEquiv.symm {C C' : A.Under} (e : ChainEquiv id C C') : ChainEquiv id C' C where
  toAddEquiv := e.toAddEquiv.symm
  mem_grade_iff n x := by rw [← e.mem_grade_iff, AddEquiv.apply_symm_apply]
  map_differential x := e.toAddEquiv.injective <| by
    rw [e.map_differential, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  map_hom_mul a x := e.toAddEquiv.injective <| by
    rw [id, e.map_hom_mul, id, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  map_hom a := e.toAddEquiv.injective <| by rw [e.map_hom, AddEquiv.apply_symm_apply]; rfl

variable (C : A.Under) (z z' : A.HomogeneousCycle)

/-- The algebra $C\langle x \mid \partial x = z\rangle$ for `z` of even degree. -/
noncomputable def adjoinExt (h : Even z.degree) : A.Under :=
  C.comp (C.algebra.adjoinExteriorVariable (C.mapCycle z) h)

/-- The algebra $C\langle x \mid \partial x = z\rangle$ for `z` of odd degree. -/
noncomputable def adjoinDiv (h : Odd z.degree) : A.Under :=
  C.comp (C.algebra.adjoinDividedPowerVariable (C.mapCycle z) h)

/-- If `z` has even degree, $C\langle x\mid\partial x=z\rangle$ is the algebra with an exterior
variable `x`. -/
theorem adjoin_of_even (h : Even z.degree) : C.adjoin z = C.adjoinExt z h :=
  congrArg C.comp (adjoinCycle_of_even (z := C.mapCycle z) h)

/-- If `z` has odd degree, $C\langle x\mid\partial x=z\rangle$ is the algebra with a divided power
variable `x`. -/
theorem adjoin_of_odd (h : Odd z.degree) : C.adjoin z = C.adjoinDiv z h :=
  congrArg C.comp (adjoinCycle_of_odd (z := C.mapCycle z) h)

variable {z z'}

/-- The differential of $C\langle x\rangle\langle y\rangle$ in coefficients, for divided power
variables. -/
theorem coeff_coeff_differential (h : Odd z.degree) (h' : Odd z'.degree)
    (w : EvenVariableAlgebra (EvenVariableAlgebra C.algebra.carrier)) (i j : ℕ) :
    ((((C.adjoinDiv z h).adjoinDiv z' h').algebra.differential w : EvenVariableAlgebra
        (EvenVariableAlgebra C.algebra.carrier)).coeff j).coeff i =
      C.algebra.differential ((w.coeff j).coeff i) + C.hom z.val * (w.coeff j).coeff (i + 1) +
        C.hom z'.val * (w.coeff (j + 1)).coeff i := by
  refine (congrArg (fun t : EvenVariableAlgebra C.algebra.carrier ↦ t.coeff i)
    ((C.adjoinDiv z h).algebra.coeff_evenPolynomialDifferential_of_odd
      ((C.adjoinDiv z h).mapCycle z') h' w j)).trans ?_
  exact congrArg₂ (· + ·) (C.algebra.coeff_evenPolynomialDifferential_of_odd (C.mapCycle z) h
    (w.coeff j) i) (coeff_coeffEmbedding_mul (C.hom z'.val) (w.coeff (j + 1)) i)

/-- $C\langle x\rangle\langle y\rangle \cong C\langle y\rangle\langle x\rangle$ for two divided
power variables. -/
noncomputable def swapDivDiv (h : Odd z.degree) (h' : Odd z'.degree) :
    ChainEquiv id ((C.adjoinDiv z h).adjoinDiv z' h') ((C.adjoinDiv z' h').adjoinDiv z h) where
  toAddEquiv := EvenVariableAlgebra.swap
  mem_grade_iff n w := by
    refine mem_grade_grade_iff.trans (Iff.trans ?_ mem_grade_grade_iff.symm)
    refine forall_comm.trans (forall_congr' fun j ↦ forall_congr' fun i ↦ ?_)
    rw [add_comm (i * _)]
    exact iff_of_eq (congrArg (· ∈ _) (coeff_swap w i j))
  map_differential w := by
    refine EvenVariableAlgebra.ext (Finsupp.ext fun i ↦ EvenVariableAlgebra.ext
      (Finsupp.ext fun j ↦ ?_))
    refine (coeff_swap _ i j).trans ((C.coeff_coeff_differential h h' w i j).trans
      (Eq.trans ?_ (C.coeff_coeff_differential h' h (EvenVariableAlgebra.swap w) j i).symm))
    exact (add_right_comm _ _ _).trans (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg C.algebra.differential (coeff_swap w i j).symm)
      (congrArg (C.hom z'.val * ·) (coeff_swap w i (j + 1)).symm))
      (congrArg (C.hom z.val * ·) (coeff_swap w (i + 1) j).symm))
  map_hom_mul a w := by
    refine EvenVariableAlgebra.ext (Finsupp.ext fun i ↦ EvenVariableAlgebra.ext
      (Finsupp.ext fun j ↦ ?_))
    have key (w : EvenVariableAlgebra (EvenVariableAlgebra C.algebra.carrier)) (i j : ℕ) :
        ((coeffEmbedding (coeffEmbedding (C.hom a)) * w).coeff i).coeff j =
          C.hom a * (w.coeff i).coeff j := by
      rw [coeff_coeffEmbedding_mul, coeff_coeffEmbedding_mul]
    exact (coeff_swap _ i j).trans ((key w j i).trans ((congrArg _ (coeff_swap w i j).symm).trans
      (key (EvenVariableAlgebra.swap w) i j).symm))
  map_hom a := by
    refine EvenVariableAlgebra.ext (Finsupp.ext fun i ↦ EvenVariableAlgebra.ext
      (Finsupp.ext fun j ↦ ?_))
    refine (coeff_swap _ i j).trans ((coeff_coeff_coeffEmbedding (C.hom a) j i).trans
      (Eq.trans ?_ (coeff_coeff_coeffEmbedding (C.hom a) i j).symm))
    simp only [and_comm]

/-- The isomorphism of groups underlying
$C\langle x\rangle\langle y\rangle \cong C\langle y\rangle\langle x\rangle$, for a divided power
variable `x` and an exterior variable `y`. -/
noncomputable def swapDivExtAddEquiv (h : Odd z.degree) (h' : Even z'.degree) :
    ((C.adjoinDiv z h).adjoinExt z' h').algebra.carrier ≃+
      ((C.adjoinExt z' h').adjoinDiv z h).algebra.carrier :=
  (OddVariableExtension.coefficients (C.adjoinDiv z h).algebra.grade
    (z'.degree + 1)).toAddEquiv.trans
      (pairAddEquiv (OddVariableExtension.coefficients C.algebra.grade (z'.degree + 1)).toAddEquiv)

/-- The coefficients of an element of $C\langle y\rangle\langle x\rangle$, for a divided power
variable `x` and an exterior variable `y`. -/
noncomputable def extCoeff (h : Odd z.degree) (h' : Even z'.degree)
    (w : ((C.adjoinExt z' h').adjoinDiv z h).algebra.carrier) (i : ℕ) :
    C.algebra.carrier × C.algebra.carrier :=
  OddVariableExtension.coefficients C.algebra.grade (z'.degree + 1)
    (EvenVariableAlgebra.coeff (A := OddVariableExtension C.algebra.grade (z'.degree + 1)) w i)

/-- An element of $C\langle y\rangle\langle x\rangle$, for an exterior variable `y` and a divided
power variable `x`, is determined by its coefficients. -/
theorem ext_extCoeff {h : Odd z.degree} {h' : Even z'.degree}
    {w w' : ((C.adjoinExt z' h').adjoinDiv z h).algebra.carrier}
    (hw : ∀ i, C.extCoeff h h' w i = C.extCoeff h h' w' i) : w = w' :=
  EvenVariableAlgebra.ext (Finsupp.ext fun i ↦
    (OddVariableExtension.coefficients C.algebra.grade (z'.degree + 1)).injective (hw i))

/-- The coefficients of an element of $C\langle x\rangle\langle y\rangle$, for an exterior variable
`y`. -/
noncomputable def divCoeff (h : Odd z.degree) (h' : Even z'.degree)
    (w : ((C.adjoinDiv z h).adjoinExt z' h').algebra.carrier) :
    EvenVariableAlgebra C.algebra.carrier × EvenVariableAlgebra C.algebra.carrier :=
  OddVariableExtension.coefficients (C.adjoinDiv z h).algebra.grade (z'.degree + 1) w

/-- The isomorphism of groups $C\langle x\rangle\langle y\rangle\cong C\langle y\rangle\langle
x\rangle$, for a divided power variable `x` and an exterior variable `y`, preserves the coefficients
of $x^{(i)}$ and of $x^{(i)}y$. -/
theorem extCoeff_swapDivExtAddEquiv (h : Odd z.degree) (h' : Even z'.degree)
    (w : ((C.adjoinDiv z h).adjoinExt z' h').algebra.carrier) (i : ℕ) :
    C.extCoeff h h' (C.swapDivExtAddEquiv h h' w) i =
      ((C.divCoeff h h' w).1.coeff i, (C.divCoeff h h' w).2.coeff i) :=
  apply_coeff_pairAddEquiv
    (OddVariableExtension.coefficients C.algebra.grade (z'.degree + 1)).toAddEquiv
    (C.divCoeff h h' w) i

private theorem divCoeff_differential (h : Odd z.degree) (h' : Even z'.degree)
    (w : ((C.adjoinDiv z h).adjoinExt z' h').algebra.carrier) (i : ℕ) :
    ((C.divCoeff h h' (((C.adjoinDiv z h).adjoinExt z' h').algebra.differential w)).1.coeff i,
        (C.divCoeff h h' (((C.adjoinDiv z h).adjoinExt z' h').algebra.differential w)).2.coeff i) =
      (C.algebra.differential ((C.divCoeff h h' w).1.coeff i) +
          C.hom z.val * (C.divCoeff h h' w).1.coeff (i + 1) +
          C.hom z'.val * signRingHom C.algebra.grade (z'.degree + 1)
            ((C.divCoeff h h' w).2.coeff i),
        C.algebra.differential ((C.divCoeff h h' w).2.coeff i) +
          C.hom z.val * (C.divCoeff h h' w).2.coeff (i + 1)) := by
  have key := (C.adjoinDiv z h).algebra.coefficients_oddExtensionDifferential
    ((C.adjoinDiv z h).mapCycle z') h' w
  have hd := C.algebra.coeff_evenPolynomialDifferential_of_odd (C.mapCycle z) h
  refine Prod.ext ((congrArg (fun t : EvenVariableAlgebra C.algebra.carrier × _ ↦
    t.1.coeff i) key).trans ?_) ((congrArg (fun t : _ × EvenVariableAlgebra C.algebra.carrier ↦
    t.2.coeff i) key).trans (hd _ i))
  exact congrArg₂ (· + ·) (hd _ i) ((coeff_coeffEmbedding_mul (C.hom z'.val) _ i).trans
    (congrArg _ (coeff_signRingHom h.add_one _ _ i)))

private theorem extCoeff_differential (h : Odd z.degree) (h' : Even z'.degree)
    (w : ((C.adjoinExt z' h').adjoinDiv z h).algebra.carrier) (i : ℕ) :
    C.extCoeff h h' (((C.adjoinExt z' h').adjoinDiv z h).algebra.differential w) i =
      (C.algebra.differential (C.extCoeff h h' w i).1 +
          C.hom z'.val * signRingHom C.algebra.grade (z'.degree + 1) (C.extCoeff h h' w i).2 +
          C.hom z.val * (C.extCoeff h h' w (i + 1)).1,
        C.algebra.differential (C.extCoeff h h' w i).2 +
          C.hom z.val * (C.extCoeff h h' w (i + 1)).2) := by
  refine (congrArg (OddVariableExtension.coefficients C.algebra.grade (z'.degree + 1))
    ((C.adjoinExt z' h').algebra.coeff_evenPolynomialDifferential_of_odd
      ((C.adjoinExt z' h').mapCycle z) h w i)).trans ?_
  refine (map_add (OddVariableExtension.coefficients C.algebra.grade (z'.degree + 1)) _ _).trans ?_
  exact congrArg₂ (· + ·)
    (C.algebra.coefficients_oddExtensionDifferential (C.mapCycle z') h' _)
    (coefficients_inclusion_mul (𝒜 := C.algebra.grade) (C.hom z.val) _)

private theorem swapDivExtAddEquiv_hom_mul (h : Odd z.degree) (h' : Even z'.degree) (a : A.carrier)
    (w : ((C.adjoinDiv z h).adjoinExt z' h').algebra.carrier) :
    C.swapDivExtAddEquiv h h' (((C.adjoinDiv z h).adjoinExt z' h').hom a * w) =
      ((C.adjoinExt z' h').adjoinDiv z h).hom a * C.swapDivExtAddEquiv h h' w := by
  refine C.ext_extCoeff fun i ↦ (C.extCoeff_swapDivExtAddEquiv h h' _ i).trans ?_
  have h1 : C.divCoeff h h' (((C.adjoinDiv z h).adjoinExt z' h').hom a * w) =
      (coeffEmbedding (C.hom a) * (C.divCoeff h h' w).1,
        coeffEmbedding (C.hom a) * (C.divCoeff h h' w).2) :=
    coefficients_inclusion_mul (𝒜 := (C.adjoinDiv z h).algebra.grade) _ w
  have h2 (w : ((C.adjoinExt z' h').adjoinDiv z h).algebra.carrier) :
      C.extCoeff h h' (((C.adjoinExt z' h').adjoinDiv z h).hom a * w) i =
        (C.hom a * (C.extCoeff h h' w i).1, C.hom a * (C.extCoeff h h' w i).2) :=
    (congrArg (OddVariableExtension.coefficients C.algebra.grade (z'.degree + 1))
      (coeff_coeffEmbedding_mul _ _ i)).trans
      (coefficients_inclusion_mul (𝒜 := C.algebra.grade) (C.hom a) _)
  rw [h1, coeff_coeffEmbedding_mul, coeff_coeffEmbedding_mul]
  refine Eq.trans ?_ (h2 _).symm
  rw [extCoeff_swapDivExtAddEquiv]

private theorem swapDivExtAddEquiv_hom (h : Odd z.degree) (h' : Even z'.degree) (a : A.carrier) :
    C.swapDivExtAddEquiv h h' (((C.adjoinDiv z h).adjoinExt z' h').hom a) =
      ((C.adjoinExt z' h').adjoinDiv z h).hom a := by
  refine C.ext_extCoeff fun i ↦ (C.extCoeff_swapDivExtAddEquiv h h' _ i).trans ?_
  change (Finsupp.single 0 (C.hom a) i, (0 : C.algebra.carrier)) =
    OddVariableExtension.coefficients C.algebra.grade (z'.degree + 1)
      (Finsupp.single 0 (OddVariableExtension.inclusion _ _ (C.hom a)) i)
  rcases eq_or_ne i 0 with rfl | hi
  · rw [Finsupp.single_eq_same, Finsupp.single_eq_same,
      OddVariableExtension.coefficients_inclusion]
  · rw [Finsupp.single_eq_of_ne hi, Finsupp.single_eq_of_ne hi, map_zero, Prod.mk_zero_zero]

/-- $C\langle x\rangle\langle y\rangle \cong C\langle y\rangle\langle x\rangle$ for a divided
power variable `x` and an exterior variable `y`. -/
noncomputable def swapDivExt (h : Odd z.degree) (h' : Even z'.degree) :
    ChainEquiv id ((C.adjoinDiv z h).adjoinExt z' h') ((C.adjoinExt z' h').adjoinDiv z h) where
  toAddEquiv := C.swapDivExtAddEquiv h h'
  mem_grade_iff n w := by
    have h1 : C.swapDivExtAddEquiv h h' w ∈ ((C.adjoinExt z' h').adjoinDiv z h).algebra.grade n ↔
        ∀ i, ((C.divCoeff h h' w).1.coeff i ∈ if i * (z.degree + 1) ≤ n then
          C.algebra.grade (n - i * (z.degree + 1)) else ⊥) ∧
        ((C.divCoeff h h' w).2.coeff i ∈ if i * (z.degree + 1) + (z'.degree + 1) ≤ n then
          C.algebra.grade (n - (i * (z.degree + 1) + (z'.degree + 1))) else ⊥) := by
      refine forall_congr' fun i ↦ mem_ite_oddGrade_iff.trans ?_
      have := C.extCoeff_swapDivExtAddEquiv h h' w i
      exact and_congr (iff_of_eq (congrArg (· ∈ _) (congrArg Prod.fst this)))
        (iff_of_eq (congrArg (· ∈ _) (congrArg Prod.snd this)))
    refine h1.trans (forall_and.trans (Iff.trans ?_ (OddVariableExtension.mem_grade_coefficients_iff
      (C.adjoinDiv z h).algebra.grade (z'.degree + 1) n w).symm))
    refine and_congr Iff.rfl (Iff.trans ?_ mem_ite_evenGrade_iff.symm)
    exact forall_congr' fun i ↦ iff_of_eq (congrArg (fun m ↦ (C.divCoeff h h' w).2.coeff i ∈
      if m ≤ n then C.algebra.grade (n - m) else ⊥) (add_comm _ _))
  map_differential w := by
    refine C.ext_extCoeff fun i ↦ (C.extCoeff_swapDivExtAddEquiv h h' _ i).trans
      ((C.divCoeff_differential h h' w i).trans
        (Eq.trans ?_ (C.extCoeff_differential h h' _ i).symm))
    rw [extCoeff_swapDivExtAddEquiv, extCoeff_swapDivExtAddEquiv, add_right_comm]
  map_hom_mul := by
    exact C.swapDivExtAddEquiv_hom_mul h h'
  map_hom := by
    exact C.swapDivExtAddEquiv_hom h h'

/-- The coefficients $((a,b),(c,e))$ of an element $a+bx+cy+exy$ of
$C\langle x\rangle\langle y\rangle$, for exterior variables. -/
noncomputable def extExtCoeff (h : Even z.degree) (h' : Even z'.degree) :
    ((C.adjoinExt z h).adjoinExt z' h').algebra.carrier ≃+
      (C.algebra.carrier × C.algebra.carrier) × (C.algebra.carrier × C.algebra.carrier) :=
  (OddVariableExtension.coefficients (C.adjoinExt z h).algebra.grade
    (z'.degree + 1)).toAddEquiv.trans
      ((OddVariableExtension.coefficients C.algebra.grade (z.degree + 1)).toAddEquiv.prodCongr
        (OddVariableExtension.coefficients C.algebra.grade (z.degree + 1)).toAddEquiv)

/-- For exterior variables `x` and `y`, an element $a+bx+cy+exy$ of
$C\langle x\rangle\langle y\rangle$ has degree `n` if and only if `a`, `b`, `c` and `e` have the
degrees `n`, $n-|x|$, $n-|y|$ and $n-|x|-|y|$; a coefficient whose degree would be negative is
zero. -/
theorem mem_grade_iff_extExtCoeff (h : Even z.degree) (h' : Even z'.degree) (n : ℕ)
    (w : ((C.adjoinExt z h).adjoinExt z' h').algebra.carrier) :
    w ∈ ((C.adjoinExt z h).adjoinExt z' h').algebra.grade n ↔
      ((C.extExtCoeff h h' w).1.1 ∈ C.algebra.grade n ∧
        (C.extExtCoeff h h' w).1.2 ∈ if z.degree + 1 ≤ n then
          C.algebra.grade (n - (z.degree + 1)) else ⊥) ∧
      ((C.extExtCoeff h h' w).2.1 ∈ if z'.degree + 1 ≤ n then
          C.algebra.grade (n - (z'.degree + 1)) else ⊥) ∧
        (C.extExtCoeff h h' w).2.2 ∈ if z'.degree + 1 + (z.degree + 1) ≤ n then
          C.algebra.grade (n - (z'.degree + 1 + (z.degree + 1))) else ⊥ :=
  (OddVariableExtension.mem_grade_coefficients_iff (C.adjoinExt z h).algebra.grade
    (z'.degree + 1) n w).trans
    (and_congr (OddVariableExtension.mem_grade_coefficients_iff C.algebra.grade _ n _)
      mem_ite_oddGrade_iff)

/-- For exterior variables `x` and `y` with $\partial x=z$ and $\partial y=z'$, the coefficients of
the differential of $a+bx+cy+exy$ in $C\langle x\rangle\langle y\rangle$ are
$\partial a+z\,\sigma(b)+z'\sigma'(c)$, $\partial b-z'\sigma'(e)$, $\partial c+z\,\sigma(e)$ and
$\partial e$. Here $\sigma$ and $\sigma'$ are the sign homomorphisms `signRingHom` for the degrees
of `x` and `y`. -/
theorem extExtCoeff_differential (h : Even z.degree) (h' : Even z'.degree)
    (w : ((C.adjoinExt z h).adjoinExt z' h').algebra.carrier) :
    C.extExtCoeff h h' (((C.adjoinExt z h).adjoinExt z' h').algebra.differential w) =
      ((C.algebra.differential (C.extExtCoeff h h' w).1.1 +
            C.hom z.val * signRingHom C.algebra.grade (z.degree + 1) (C.extExtCoeff h h' w).1.2 +
            C.hom z'.val * signRingHom C.algebra.grade (z'.degree + 1) (C.extExtCoeff h h' w).2.1,
          C.algebra.differential (C.extExtCoeff h h' w).1.2 + C.hom z'.val *
            -signRingHom C.algebra.grade (z'.degree + 1) (C.extExtCoeff h h' w).2.2),
        (C.algebra.differential (C.extExtCoeff h h' w).2.1 +
            C.hom z.val * signRingHom C.algebra.grade (z.degree + 1) (C.extExtCoeff h h' w).2.2,
          C.algebra.differential (C.extExtCoeff h h' w).2.2)) := by
  let c := OddVariableExtension.coefficients C.algebra.grade (z.degree + 1)
  have key := (C.adjoinExt z h).algebra.coefficients_oddExtensionDifferential
    ((C.adjoinExt z h).mapCycle z') h' w
  have hd := C.algebra.coefficients_oddExtensionDifferential (C.mapCycle z) h
  refine (congrArg (Prod.map c c) key).trans (Prod.ext ((map_add c _ _).trans ?_) (hd _))
  exact congrArg₂ (· + ·) (hd _) ((coefficients_inclusion_mul (𝒜 := C.algebra.grade)
    (C.hom z'.val) _).trans (congrArg (fun t : _ × _ ↦ (C.hom z'.val * t.1, C.hom z'.val * t.2))
      (coefficients_signRingHom h.add_one h'.add_one _)))

/-- For exterior variables, the multiplication of an element of $C\langle x\rangle\langle y\rangle$
by an element of `A` multiplies each of its four coefficients by that element. -/
theorem extExtCoeff_hom_mul (h : Even z.degree) (h' : Even z'.degree) (a : A.carrier)
    (w : ((C.adjoinExt z h).adjoinExt z' h').algebra.carrier) :
    C.extExtCoeff h h' (((C.adjoinExt z h).adjoinExt z' h').hom a * w) =
      ((C.hom a * (C.extExtCoeff h h' w).1.1, C.hom a * (C.extExtCoeff h h' w).1.2),
        (C.hom a * (C.extExtCoeff h h' w).2.1, C.hom a * (C.extExtCoeff h h' w).2.2)) := by
  let c := OddVariableExtension.coefficients C.algebra.grade (z.degree + 1)
  have hd := coefficients_inclusion_mul (𝒜 := C.algebra.grade) (D := z.degree + 1) (C.hom a)
  exact (congrArg (Prod.map c c) (coefficients_inclusion_mul
    (𝒜 := (C.adjoinExt z h).algebra.grade) _ w)).trans (Prod.ext (hd _) (hd _))

/-- For exterior variables, the image of an element `a` of `A` in
$C\langle x\rangle\langle y\rangle$ has the image of `a` in `C` as its constant coefficient, and its
other coefficients are zero. -/
theorem extExtCoeff_hom (h : Even z.degree) (h' : Even z'.degree) (a : A.carrier) :
    C.extExtCoeff h h' (((C.adjoinExt z h).adjoinExt z' h').hom a) = ((C.hom a, 0), (0, 0)) :=
  rfl

/-- The map $((a,b),(c,e))\mapsto((a,c),(b,-e))$: since $xy=-yx$, these are the coefficients of
$a+bx+cy+exy$ in $C\langle y\rangle\langle x\rangle$. -/
def swapSignAddEquiv (B : Type*) [AddCommGroup B] : (B × B) × (B × B) ≃+ (B × B) × (B × B) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, -p.2.2))
  invFun p := ((p.1.1, p.2.1), (p.1.2, -p.2.2))
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by simp [add_comm]

/-- The value of the map $((a,b),(c,e))\mapsto((a,c),(b,-e))$. -/
theorem swapSignAddEquiv_apply {B : Type*} [AddCommGroup B] (p : (B × B) × (B × B)) :
    swapSignAddEquiv B p = ((p.1.1, p.2.1), (p.1.2, -p.2.2)) :=
  rfl

/-- The isomorphism of groups underlying
$C\langle x\rangle\langle y\rangle \cong C\langle y\rangle\langle x\rangle$, for two exterior
variables. -/
noncomputable def swapExtExtAddEquiv (h : Even z.degree) (h' : Even z'.degree) :
    ((C.adjoinExt z h).adjoinExt z' h').algebra.carrier ≃+
      ((C.adjoinExt z' h').adjoinExt z h).algebra.carrier :=
  ((C.extExtCoeff h h').trans (swapSignAddEquiv _)).trans (C.extExtCoeff h' h).symm

/-- The isomorphism of groups $C\langle x\rangle\langle y\rangle\cong C\langle y\rangle\langle
x\rangle$ for two exterior variables sends the element with the coefficients $((a,b),(c,e))$ to the
element with the coefficients $((a,c),(b,-e))$. -/
theorem extExtCoeff_swapExtExtAddEquiv (h : Even z.degree) (h' : Even z'.degree)
    (w : ((C.adjoinExt z h).adjoinExt z' h').algebra.carrier) :
    C.extExtCoeff h' h (C.swapExtExtAddEquiv h h' w) =
      (((C.extExtCoeff h h' w).1.1, (C.extExtCoeff h h' w).2.1),
        ((C.extExtCoeff h h' w).1.2, -(C.extExtCoeff h h' w).2.2)) :=
  (C.extExtCoeff h' h).apply_symm_apply _

/-- $C\langle x\rangle\langle y\rangle \cong C\langle y\rangle\langle x\rangle$ for two exterior
variables. -/
noncomputable def swapExtExt (h : Even z.degree) (h' : Even z'.degree) :
    ChainEquiv id ((C.adjoinExt z h).adjoinExt z' h') ((C.adjoinExt z' h').adjoinExt z h) where
  toAddEquiv := C.swapExtExtAddEquiv h h'
  mem_grade_iff n w := by
    rw [mem_grade_iff_extExtCoeff, mem_grade_iff_extExtCoeff, extExtCoeff_swapExtExtAddEquiv,
      add_comm (z.degree + 1), Submodule.neg_mem_iff]
    exact and_and_and_comm
  map_differential w := by
    refine (C.extExtCoeff h' h).injective ?_
    rw [extExtCoeff_differential, extExtCoeff_swapExtExtAddEquiv, extExtCoeff_swapExtExtAddEquiv,
      extExtCoeff_differential]
    refine Prod.ext (Prod.ext (add_right_comm _ _ _) ?_) (Prod.ext ?_ (map_neg _ _).symm)
    · simp only [map_neg, neg_neg]
    · simp only [map_neg]
  map_hom_mul a w := by
    refine (C.extExtCoeff h' h).injective ?_
    rw [extExtCoeff_hom_mul, extExtCoeff_swapExtExtAddEquiv, extExtCoeff_swapExtExtAddEquiv,
      extExtCoeff_hom_mul]
    exact Prod.ext rfl (Prod.ext rfl (mul_neg _ _).symm)
  map_hom a := by
    refine (C.extExtCoeff h' h).injective ?_
    rw [extExtCoeff_swapExtExtAddEquiv, extExtCoeff_hom, extExtCoeff_hom, neg_zero, id]

/-! ### Permutations -/

variable (z z') in
/-- The complexes underlying $C\langle x,y\rangle$ and $C\langle y,x\rangle$ are isomorphic over
`A`. -/
theorem nonempty_chainEquiv_adjoin_adjoin :
    Nonempty (ChainEquiv id ((C.adjoin z).adjoin z') ((C.adjoin z').adjoin z)) := by
  rcases Nat.even_or_odd z.degree with h | h <;> rcases Nat.even_or_odd z'.degree with h' | h'
  · rw [adjoin_of_even _ _ h, adjoin_of_even _ _ h', adjoin_of_even _ _ h', adjoin_of_even _ _ h]
    exact ⟨C.swapExtExt h h'⟩
  · rw [adjoin_of_even _ _ h, adjoin_of_odd _ _ h', adjoin_of_odd _ _ h', adjoin_of_even _ _ h]
    exact ⟨(C.swapDivExt h' h).symm⟩
  · rw [adjoin_of_odd _ _ h, adjoin_of_even _ _ h', adjoin_of_even _ _ h', adjoin_of_odd _ _ h]
    exact ⟨C.swapDivExt h h'⟩
  · rw [adjoin_of_odd _ _ h, adjoin_of_odd _ _ h', adjoin_of_odd _ _ h', adjoin_of_odd _ _ h]
    exact ⟨C.swapDivDiv h h'⟩

/-- If two finite sequences of cycles are permutations of each other, the complexes underlying the
two algebras $C\langle X\rangle$ are isomorphic over `A`. -/
theorem nonempty_chainEquiv_adjoinList_of_perm {l l' : List A.HomogeneousCycle} (hl : l.Perm l')
    (C : A.Under) : Nonempty (ChainEquiv id (C.adjoinList l) (C.adjoinList l')) := by
  induction hl generalizing C with
  | nil => exact ⟨ChainEquiv.refl C⟩
  | cons z _ ih => exact ih (C.adjoin z)
  | swap z z' l =>
    obtain ⟨e⟩ := C.nonempty_chainEquiv_adjoin_adjoin z' z
    simpa using e.nonempty_adjoinList id (fun _ ↦ rfl) (fun _ ↦ rfl) l
  | trans _ _ ih ih' =>
    obtain ⟨e⟩ := ih C
    obtain ⟨e'⟩ := ih' C
    exact ⟨e.trans e'⟩

end StrictCommDGAlgebra.Under

end DividedPowers.TateResolution
