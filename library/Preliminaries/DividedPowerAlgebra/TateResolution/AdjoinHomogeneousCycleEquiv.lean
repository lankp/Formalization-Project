/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.LinearAlgebra.FreeProduct.Basic
public import Preliminaries.Categories.EqToHomAbsorption
public import Preliminaries.DividedPowerAlgebra.TateResolution.AdjoinHomogeneousCycles
public import Preliminaries.MoreOnAlgebra.ComparisonCellFiltration

/-!
# Isomorphisms of extensions by variables

An isomorphism $C \cong C'$ of the complexes underlying two algebras over $A$ and $A'$, compatible
with the multiplications by the elements of $A$, induces an isomorphism $C\langle X\rangle \cong
C'\langle X\rangle$ of the same kind, for a sequence of cycles of `A`.  The ground rings of $A$ and
$A'$ can be different.

## Main definitions

* `DividedPowers.TateResolution.StrictCommDGAlgebra.Under.ChainEquiv`: the isomorphisms.

## Main results

In the namespace `DividedPowers.TateResolution.StrictCommDGAlgebra.Under.ChainEquiv`:

* `nonempty_adjoin`, `nonempty_adjoinList`: the isomorphisms of the extensions.

In the namespace `DividedPowers.TateResolution`:

* `coeff_signRingHom`, `coefficients_signRingHom`: the sign of the grading of $A\langle x\rangle$ in
  coefficients.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Construction 6.1.1.

## Tags

Tate resolution, divided power variable, exterior variable
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v u' v'

open EvenVariableAlgebra

/-! ### Signs and commutation -/

section Signs

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜]

/-- An additive isomorphism which preserves the degrees commutes with the signs. -/
theorem signRingHom_addEquiv {R' : Type u'} {A' : Type v'} [CommRing R'] [Ring A'] [Algebra R' A']
    {𝒜' : ℕ → Submodule R' A'} [GradedAlgebra 𝒜'] (e : A ≃+ A')
    (he : ∀ n, ∀ x ∈ 𝒜 n, e x ∈ 𝒜' n) (q : ℕ) (x : A) :
    e (signRingHom 𝒜 q x) = signRingHom 𝒜' q (e x) := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | @homogeneous n x =>
    rw [signRingHom_of_mem 𝒜 q n x.2, signRingHom_of_mem 𝒜' q n (he n _ x.2)]
    rcases Nat.even_or_odd (q * n) with h | h
    · rw [h.neg_one_pow, h.neg_one_pow, one_smul, one_smul]
    · rw [h.neg_one_pow, h.neg_one_pow, neg_one_smul, neg_one_smul, map_neg]

/-- The sign on $A\langle x\rangle$, for `x` of even degree, is the sign of the coefficients. -/
theorem coeff_signRingHom {D : ℕ} (hD : Even D) (q : ℕ) (w : EvenVariableAlgebra A) (i : ℕ) :
    (signRingHom (EvenVariableAlgebra.grade 𝒜 D) q w).coeff i = signRingHom 𝒜 q (w.coeff i) := by
  induction w using DirectSum.Decomposition.inductionOn (EvenVariableAlgebra.grade 𝒜 D) with
  | zero => simp
  | add x y hx hy => simp only [map_add, coeff_add, Finsupp.add_apply, hx, hy]
  | @homogeneous n x =>
    have h := x.2 i
    rw [signRingHom_of_mem _ q n x.2, coeff_smul, Finsupp.smul_apply]
    split_ifs at h with hn
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
      have hsign : (-1 : R) ^ (q * n) = (-1 : R) ^ (q * k) := by
        rw [hk, Nat.mul_add, pow_add, ((hD.mul_left i).mul_left q).neg_one_pow, one_mul]
      rw [show n - i * D = k by lia] at h
      rw [signRingHom_of_mem 𝒜 q k h, hsign]
    · rw [Submodule.mem_bot] at h
      rw [h, map_zero, smul_zero]

/-- The sign on $A\langle x\rangle$, for `x` of odd degree. -/
theorem coefficients_signRingHom {D : ℕ} (hD : Odd D) {q : ℕ} (hq : Odd q)
    (w : OddVariableExtension 𝒜 D) :
    OddVariableExtension.coefficients 𝒜 D (signRingHom (OddVariableExtension.grade 𝒜 D) q w) =
      (signRingHom 𝒜 q (OddVariableExtension.coefficients 𝒜 D w).1,
        -signRingHom 𝒜 q (OddVariableExtension.coefficients 𝒜 D w).2) := by
  induction w using DirectSum.Decomposition.inductionOn (OddVariableExtension.grade 𝒜 D) with
  | zero => simp only [map_zero, Prod.fst_zero, Prod.snd_zero, neg_zero, Prod.mk_zero_zero]
  | add x y hx hy =>
    simp only [map_add, hx, hy, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, neg_add]
  | @homogeneous n x =>
    obtain ⟨h1, h2⟩ := (OddVariableExtension.mem_grade_coefficients_iff 𝒜 D n _).1 x.2
    rw [signRingHom_of_mem _ q n x.2, map_smul, signRingHom_of_mem 𝒜 q n h1]
    refine Prod.ext rfl ?_
    split_ifs at h2 with hn
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [Nat.add_sub_cancel_left] at h2
      rw [signRingHom_of_mem 𝒜 q k h2, Nat.mul_add, pow_add, (hq.mul hD).neg_one_pow, neg_one_mul]
      exact neg_smul _ _
    · rw [Submodule.mem_bot] at h2
      rw [Prod.smul_snd, h2, map_zero, smul_zero, neg_zero]

/-- The coefficients of $a(b+cx)$. -/
theorem coefficients_inclusion_mul {D : ℕ} (a : A) (w : OddVariableExtension 𝒜 D) :
    OddVariableExtension.coefficients 𝒜 D (OddVariableExtension.inclusion 𝒜 D a * w) =
      (a * (OddVariableExtension.coefficients 𝒜 D w).1,
        a * (OddVariableExtension.coefficients 𝒜 D w).2) := by
  rw [OddVariableExtension.coefficients_mul, OddVariableExtension.coefficients_inclusion, zero_mul,
    add_zero]

end Signs

/-! ### Coefficientwise maps -/

namespace EvenVariableAlgebra

variable {A : Type v} {A' : Type v'} [Ring A] [Ring A']

/-- The isomorphism $A\langle x\rangle \cong A'\langle x\rangle$ given by an isomorphism of the
coefficients. -/
noncomputable def mapAddEquiv (e : A ≃+ A') : EvenVariableAlgebra A ≃+ EvenVariableAlgebra A' where
  toFun x := ⟨x.coeff.mapRange e (map_zero e)⟩
  invFun x := ⟨x.coeff.mapRange e.symm (map_zero e.symm)⟩
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  map_add' x y := by ext i; simp

/-- The isomorphism $A\langle x\rangle\cong A'\langle x\rangle$ given by $e\colon A\cong A'$ is `e`
on the coefficients. -/
@[simp]
theorem coeff_mapAddEquiv (e : A ≃+ A') (x : EvenVariableAlgebra A) (i : ℕ) :
    (mapAddEquiv e x).coeff i = e (x.coeff i) :=
  Finsupp.mapRange_apply (hf := map_zero e)

/-- The exchange of the coefficients of $A\langle x\rangle\langle y\rangle$ and
$A\langle y\rangle\langle x\rangle$, for variables of even degrees. -/
noncomputable def swapFun (w : EvenVariableAlgebra (EvenVariableAlgebra A)) :
    EvenVariableAlgebra (EvenVariableAlgebra A) :=
  ⟨(Finsupp.curry ((Finsupp.uncurry (w.coeff.mapRange coeff rfl)).equivMapDomain
    (Equiv.prodComm ℕ ℕ))).mapRange mk rfl⟩

/-- The exchange of the variables preserves the coefficient of $x^{(i)}y^{(j)}$: it exchanges the
two indices of the coefficients. -/
theorem coeff_swapFun (w : EvenVariableAlgebra (EvenVariableAlgebra A)) (i j : ℕ) :
    ((swapFun w).coeff i).coeff j = (w.coeff j).coeff i := by
  rw [swapFun]
  exact congrArg (fun t ↦ (coeff t) j) (Finsupp.mapRange_apply (hf := rfl))

/-- The isomorphism $A\langle x\rangle\langle y\rangle \cong A\langle y\rangle\langle x\rangle$
for variables of even degrees. -/
noncomputable def swap : EvenVariableAlgebra (EvenVariableAlgebra A) ≃+
    EvenVariableAlgebra (EvenVariableAlgebra A) where
  toFun := swapFun
  invFun := swapFun
  left_inv w := by ext i j; rw [coeff_swapFun, coeff_swapFun]
  right_inv w := by ext i j; rw [coeff_swapFun, coeff_swapFun]
  map_add' w w' := by
    ext i j
    simp only [coeff_swapFun, coeff_add, Finsupp.add_apply]

/-- The isomorphism $A\langle x\rangle\langle y\rangle\cong A\langle y\rangle\langle x\rangle$
preserves the coefficient of $x^{(i)}y^{(j)}$: it exchanges the two indices of the coefficients. -/
@[simp]
theorem coeff_swap (w : EvenVariableAlgebra (EvenVariableAlgebra A)) (i j : ℕ) :
    ((swap w).coeff i).coeff j = (w.coeff j).coeff i :=
  coeff_swapFun w i j

end EvenVariableAlgebra

namespace StrictCommDGAlgebra

variable {R : Type u} [CommRing R] {R' : Type u'} [CommRing R']

/-! ### The differentials in coefficients -/

section Coefficients

variable (A : StrictCommDGAlgebra.{u, v} R) (z : A.HomogeneousCycle)

/-- The differential of $a + bx$, for an exterior variable `x`. -/
theorem coefficients_oddExtensionDifferential (h : Even z.degree)
    (w : OddVariableExtension A.grade (z.degree + 1)) :
    OddVariableExtension.coefficients A.grade (z.degree + 1)
        (oddExtensionDifferential A.grade A.differential (z.degree + 1) z.val w) =
      (A.differential (OddVariableExtension.coefficients A.grade (z.degree + 1) w).1 +
          z.val * signRingHom A.grade (z.degree + 1)
            (OddVariableExtension.coefficients A.grade (z.degree + 1) w).2,
        A.differential (OddVariableExtension.coefficients A.grade (z.degree + 1) w).2) := by
  obtain ⟨k, hk⟩ := h.two_dvd
  have hz : z.val ∈ evenPart A.grade := Submodule.mem_iSup_of_mem k (hk ▸ z.mem_grade)
  rw [oddExtensionDifferential_coefficients, evenPart_mul_comm A.grade hz]

/-- The differential of $\sum a_ix^{(i)}$, for a divided power variable `x`. -/
theorem coeff_evenPolynomialDifferential_of_odd (h : Odd z.degree)
    (w : EvenVariableAlgebra A.carrier) (i : ℕ) :
    (evenPolynomialDifferential A.grade A.differential z.val w).coeff i =
      A.differential (w.coeff i) + z.val * w.coeff (i + 1) :=
  EvenVariableAlgebra.coeff_evenPolynomialDifferential (z := z.val) A.grade A.differential
    z.mem_grade h w i

end Coefficients

/-! ### Isomorphisms of complexes over an algebra -/

namespace Under

variable {A : StrictCommDGAlgebra.{u, v} R} {A' : StrictCommDGAlgebra.{u', v'} R'}

/-- An isomorphism of the complexes underlying algebras `C` over `A` and `C'` over `A'`, along a map
$\varphi$ from `A` to `A'`: it preserves the degrees, commutes with the differentials and with the
multiplications by the elements of `A`, and is $\varphi$ on the images of `A` and `A'`. The ground
rings of `A` and `A'` can be different. -/
structure ChainEquiv (φ : A.carrier → A'.carrier) (C : A.Under) (C' : A'.Under) where
  /-- The isomorphism of additive groups. -/
  toAddEquiv : C.algebra.carrier ≃+ C'.algebra.carrier
  /-- The isomorphism preserves the degrees. -/
  mem_grade_iff (n : ℕ) (x : C.algebra.carrier) :
    toAddEquiv x ∈ C'.algebra.grade n ↔ x ∈ C.algebra.grade n
  /-- The isomorphism commutes with the differentials. -/
  map_differential (x : C.algebra.carrier) :
    toAddEquiv (C.algebra.differential x) = C'.algebra.differential (toAddEquiv x)
  /-- The isomorphism commutes with the multiplications by the elements of `A`. -/
  map_hom_mul (a : A.carrier) (x : C.algebra.carrier) :
    toAddEquiv (C.hom a * x) = C'.hom (φ a) * toAddEquiv x
  /-- The isomorphism is $\varphi$ on `A`. -/
  map_hom (a : A.carrier) : toAddEquiv (C.hom a) = C'.hom (φ a)

namespace ChainEquiv

/-- The identity. -/
def refl (C : A.Under) : ChainEquiv id C C where
  toAddEquiv := AddEquiv.refl _
  mem_grade_iff _ _ := Iff.rfl
  map_differential _ := rfl
  map_hom_mul _ _ := rfl
  map_hom _ := rfl

/-- The composite of two isomorphisms, the second over the identity of `A'`. -/
def trans {φ : A.carrier → A'.carrier} {C : A.Under} {C' C'' : A'.Under} (e : ChainEquiv φ C C')
    (e' : ChainEquiv id C' C'') : ChainEquiv φ C C'' where
  toAddEquiv := e.toAddEquiv.trans e'.toAddEquiv
  mem_grade_iff n x := (e'.mem_grade_iff n _).trans (e.mem_grade_iff n x)
  map_differential x := (congrArg _ (e.map_differential x)).trans (e'.map_differential _)
  map_hom_mul a x := (congrArg _ (e.map_hom_mul a x)).trans (e'.map_hom_mul _ _)
  map_hom a := (congrArg _ (e.map_hom a)).trans (e'.map_hom _)

variable {φ : A.carrier → A'.carrier} {C : A.Under} {C' : A'.Under}

/-- An isomorphism $C\cong C'$ preserves the property of having degree $n-k$ if $k\le n$, and of
being zero otherwise. -/
theorem map_mem_grade_ite (e : ChainEquiv φ C C') (n k : ℕ) (x : C.algebra.carrier) :
    (e.toAddEquiv x ∈ if k ≤ n then C'.algebra.grade (n - k) else ⊥) ↔
      x ∈ if k ≤ n then C.algebra.grade (n - k) else ⊥ := by
  split_ifs
  · exact e.mem_grade_iff _ x
  · rw [Submodule.mem_bot, Submodule.mem_bot, EmbeddingLike.map_eq_zero_iff]

/-- An isomorphism $C\cong C'$ commutes with the sign homomorphisms `signRingHom` of the gradings,
for the same natural number `q`. -/
theorem map_signRingHom (e : ChainEquiv φ C C') (q : ℕ) (x : C.algebra.carrier) :
    e.toAddEquiv (signRingHom C.algebra.grade q x) =
      signRingHom C'.algebra.grade q (e.toAddEquiv x) :=
  signRingHom_addEquiv e.toAddEquiv (fun n x ↦ (e.mem_grade_iff n x).2) q x

/-- The isomorphism $C\langle x\rangle \cong C'\langle x\rangle$ for exterior variables. -/
noncomputable def adjoinExteriorVariable (e : ChainEquiv φ C C') {d : ℕ} {a : A.carrier}
    {a' : A'.carrier} (ha : a ∈ A.grade d) (hda : A.differential a = 0) (ha' : a' ∈ A'.grade d)
    (hda' : A'.differential a' = 0) (hφ : a' = φ a) (h : Even d) :
    ChainEquiv φ
      (C.comp (C.algebra.adjoinExteriorVariable (C.mapCycle ⟨d, a, ha, hda⟩) h))
      (C'.comp (C'.algebra.adjoinExteriorVariable (C'.mapCycle ⟨d, a', ha', hda'⟩) h)) where
  toAddEquiv := ((OddVariableExtension.coefficients C.algebra.grade (d + 1)).toAddEquiv.trans
    (e.toAddEquiv.prodCongr e.toAddEquiv)).trans
      (OddVariableExtension.coefficients C'.algebra.grade (d + 1)).symm.toAddEquiv
  mem_grade_iff n x := by
    refine (OddVariableExtension.mem_grade_coefficients_iff C'.algebra.grade (d + 1) n _).trans
      (Iff.trans ?_
        (OddVariableExtension.mem_grade_coefficients_iff C.algebra.grade (d + 1) n x).symm)
    exact and_congr (e.mem_grade_iff n _) (e.map_mem_grade_ite n (d + 1) _)
  map_differential x := by
    refine (OddVariableExtension.coefficients C'.algebra.grade (d + 1)).injective ?_
    refine Eq.trans ?_ (C'.algebra.coefficients_oddExtensionDifferential
      (C'.mapCycle ⟨d, a', ha', hda'⟩) h _).symm
    refine (congrArg (Prod.map e.toAddEquiv e.toAddEquiv)
      (C.algebra.coefficients_oddExtensionDifferential (C.mapCycle ⟨d, a, ha, hda⟩) h x)).trans ?_
    subst hφ
    refine Prod.ext ?_ (e.map_differential _)
    refine (map_add e.toAddEquiv _ _).trans (congrArg₂ _ (e.map_differential _) ?_)
    exact (e.map_hom_mul a _).trans (congrArg _ (e.map_signRingHom _ _))
  map_hom_mul b x := by
    refine (OddVariableExtension.coefficients C'.algebra.grade (d + 1)).injective ?_
    refine Eq.trans ?_ (coefficients_inclusion_mul (C'.hom (φ b)) _).symm
    refine (congrArg (Prod.map e.toAddEquiv e.toAddEquiv)
      (coefficients_inclusion_mul (C.hom b) x)).trans ?_
    exact Prod.ext (e.map_hom_mul b _) (e.map_hom_mul b _)
  map_hom b := by
    refine (OddVariableExtension.coefficients C'.algebra.grade (d + 1)).injective ?_
    exact Prod.ext (e.map_hom b) (map_zero e.toAddEquiv)

/-- The isomorphism $C\langle x\rangle \cong C'\langle x\rangle$ for divided power variables. -/
noncomputable def adjoinDividedPowerVariable (e : ChainEquiv φ C C') {d : ℕ} {a : A.carrier}
    {a' : A'.carrier} (ha : a ∈ A.grade d) (hda : A.differential a = 0) (ha' : a' ∈ A'.grade d)
    (hda' : A'.differential a' = 0) (hφ : a' = φ a) (h : Odd d) :
    ChainEquiv φ
      (C.comp (C.algebra.adjoinDividedPowerVariable (C.mapCycle ⟨d, a, ha, hda⟩) h))
      (C'.comp (C'.algebra.adjoinDividedPowerVariable (C'.mapCycle ⟨d, a', ha', hda'⟩) h)) where
  toAddEquiv := mapAddEquiv e.toAddEquiv
  mem_grade_iff n x := forall_congr' fun i ↦ (iff_of_eq (congrArg (· ∈ _)
    (coeff_mapAddEquiv e.toAddEquiv x i))).trans (e.map_mem_grade_ite n _ _)
  map_differential x := by
    refine EvenVariableAlgebra.ext (Finsupp.ext fun i ↦ ?_)
    refine (coeff_mapAddEquiv e.toAddEquiv _ i).trans (Eq.trans ?_
      (C'.algebra.coeff_evenPolynomialDifferential_of_odd (C'.mapCycle ⟨d, a', ha', hda'⟩) h _
        i).symm)
    refine (congrArg e.toAddEquiv (C.algebra.coeff_evenPolynomialDifferential_of_odd
      (C.mapCycle ⟨d, a, ha, hda⟩) h x i)).trans ?_
    subst hφ
    refine (map_add e.toAddEquiv _ _).trans (congrArg₂ _ ((e.map_differential _).trans
      (congrArg _ (coeff_mapAddEquiv e.toAddEquiv x i).symm)) ((e.map_hom_mul a _).trans
      (congrArg _ (coeff_mapAddEquiv e.toAddEquiv x (i + 1)).symm)))
  map_hom_mul b x := by
    refine EvenVariableAlgebra.ext (Finsupp.ext fun i ↦ ?_)
    refine (coeff_mapAddEquiv e.toAddEquiv _ i).trans
      ((congrArg e.toAddEquiv (coeff_coeffEmbedding_mul (C.hom b) x i)).trans
        ((e.map_hom_mul b _).trans ?_))
    refine Eq.trans ?_ (coeff_coeffEmbedding_mul (C'.hom (φ b)) _ i).symm
    exact congrArg _ (coeff_mapAddEquiv e.toAddEquiv x i).symm
  map_hom b := by
    refine EvenVariableAlgebra.ext (Finsupp.ext fun i ↦ ?_)
    refine (coeff_mapAddEquiv e.toAddEquiv _ i).trans ?_
    change e.toAddEquiv (Finsupp.single 0 (C.hom b) i) = Finsupp.single 0 (C'.hom (φ b)) i
    rcases eq_or_ne i 0 with rfl | hi
    · rw [Finsupp.single_eq_same, Finsupp.single_eq_same, e.map_hom]
    · rw [Finsupp.single_eq_of_ne hi, Finsupp.single_eq_of_ne hi, map_zero]

/-- The isomorphism $C\langle x \mid \partial x = z\rangle \cong
C'\langle x \mid \partial x = z'\rangle$, where the cycle $z'$ is the image of `z`. -/
theorem nonempty_adjoin (e : ChainEquiv φ C C') {z : A.HomogeneousCycle} {z' : A'.HomogeneousCycle}
    (hd : z'.degree = z.degree) (hφ : z'.val = φ z.val) :
    Nonempty (ChainEquiv φ (C.adjoin z) (C'.adjoin z')) := by
  obtain ⟨d, a, ha, hda⟩ := z
  obtain ⟨d', a', ha', hda'⟩ := z'
  obtain rfl : d' = d := hd
  rcases Nat.even_or_odd d' with h | h
  · rw [Under.adjoin, Under.adjoin, adjoinCycle_of_even (z := C.mapCycle ⟨d', a, ha, hda⟩) h,
      adjoinCycle_of_even (z := C'.mapCycle ⟨d', a', ha', hda'⟩) h]
    exact ⟨e.adjoinExteriorVariable ha hda ha' hda' hφ h⟩
  · rw [Under.adjoin, Under.adjoin, adjoinCycle_of_odd (z := C.mapCycle ⟨d', a, ha, hda⟩) h,
      adjoinCycle_of_odd (z := C'.mapCycle ⟨d', a', ha', hda'⟩) h]
    exact ⟨e.adjoinDividedPowerVariable ha hda ha' hda' hφ h⟩

/-- The isomorphism $C\langle X \mid \partial(X) = z\rangle \cong
C'\langle X \mid \partial(X) = z'\rangle$, where the finite sequence $z'$ is the image of `z`. -/
theorem nonempty_adjoinList (e : ChainEquiv φ C C') (ψ : A.HomogeneousCycle → A'.HomogeneousCycle)
    (hd : ∀ z, (ψ z).degree = z.degree) (hφ : ∀ z, (ψ z).val = φ z.val)
    (l : List A.HomogeneousCycle) :
    Nonempty (ChainEquiv φ (C.adjoinList l) (C'.adjoinList (l.map ψ))) := by
  induction l generalizing C C' with
  | nil => exact ⟨e⟩
  | cons z l ih =>
    obtain ⟨e⟩ := e.nonempty_adjoin (hd z) (hφ z)
    exact ih e

end ChainEquiv

end Under

end StrictCommDGAlgebra

end DividedPowers.TateResolution
