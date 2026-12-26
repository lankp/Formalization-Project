/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.AdjoinDegreeZeroCycle
public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.AdjoinEvenVariables

/-!
# Divided power variables and isomorphisms of differential graded algebras

An isomorphism $F : A \to A'$ of differential graded algebras induces an isomorphism
$A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle \cong
  A'\langle x_1, \dots, x_r \mid \partial x_i = F(z_i)\rangle$.

## Main definitions

* `DividedPowers.TateResolution.EvenVariableAlgebra.mapAlgHom`: the map
  $A\langle x\rangle \to A'\langle x\rangle$ induced by a map $A \to A'$ on the coefficients.

## Main results

* `DividedPowers.TateResolution.StrictCommDGAlgebra.exists_algHom_adjoinEvenVariables`: the
  isomorphism above.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Construction 6.1.1.

## Tags

divided power variable, differential graded algebra
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w

/-! ### The map on the coefficients -/

namespace EvenVariableAlgebra

variable {R A A' : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring A'] [Algebra R A']

/-- The additive map $\sum_n a_n x^{(n)} \mapsto \sum_n F(a_n) x^{(n)}$ underlying `mapAlgHom`. -/
noncomputable def mapAddHom (F : A →ₐ[R] A') :
    EvenVariableAlgebra A →+ EvenVariableAlgebra A' where
  toFun x := ⟨x.coeff.mapRange F (map_zero F)⟩
  map_zero' := EvenVariableAlgebra.ext (Finsupp.mapRange_zero (hf := map_zero F))
  map_add' x y := EvenVariableAlgebra.ext
    (Finsupp.mapRange_add (hf := map_zero F) (map_add F) x.coeff y.coeff)

/-- The coefficients of the image are the images of the coefficients. -/
@[simp]
theorem coeff_mapAddHom (F : A →ₐ[R] A') (x : EvenVariableAlgebra A) (n : ℕ) :
    (mapAddHom F x).coeff n = F (x.coeff n) :=
  Finsupp.mapRange_apply (hf := map_zero F)

/-- The image of $a x^{(n)}$ is $F(a) x^{(n)}$. -/
@[simp]
theorem mapAddHom_monomial (F : A →ₐ[R] A') (n : ℕ) (a : A) :
    mapAddHom F (monomial n a) = monomial n (F a) :=
  EvenVariableAlgebra.ext (Finsupp.mapRange_single (hf := map_zero F))

/-- The map `mapAddHom` is multiplicative. -/
theorem mapAddHom_mul (F : A →ₐ[R] A') (x y : EvenVariableAlgebra A) :
    mapAddHom F (x * y) = mapAddHom F x * mapAddHom F y := by
  have h (n : ℕ) (a : A) : mapAddHom F (monomial n a * y) =
      mapAddHom F (monomial n a) * mapAddHom F y := by
    induction y using EvenVariableAlgebra.induction_on with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add m b y hy =>
      rw [mul_add, map_add, map_add, mul_add, hy, monomial_mul_monomial, mapAddHom_monomial,
        mapAddHom_monomial, mapAddHom_monomial, monomial_mul_monomial, map_nsmul, map_mul]
  induction x using EvenVariableAlgebra.induction_on with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add n a x hx => rw [add_mul, map_add, map_add, add_mul, hx, h]

/-- The map $A\langle x\rangle \to A'\langle x\rangle$, $\sum_n a_n x^{(n)} \mapsto
\sum_n F(a_n) x^{(n)}$, induced by a map $F : A \to A'$. -/
noncomputable def mapAlgHom (F : A →ₐ[R] A') :
    EvenVariableAlgebra A →ₐ[R] EvenVariableAlgebra A' :=
  { mapAddHom F with
    map_one' := (mapAddHom_monomial F 0 1).trans (by rw [map_one]; rfl)
    map_mul' := mapAddHom_mul F
    commutes' := fun r ↦ (mapAddHom_monomial F 0 _).trans (by rw [AlgHom.commutes]; rfl) }

/-- The coefficients of the image are the images of the coefficients. -/
@[simp]
theorem coeff_mapAlgHom (F : A →ₐ[R] A') (x : EvenVariableAlgebra A) (n : ℕ) :
    (mapAlgHom F x).coeff n = F (x.coeff n) :=
  coeff_mapAddHom F x n

/-- The image of $a x^{(n)}$ is $F(a) x^{(n)}$. -/
@[simp]
theorem mapAlgHom_monomial (F : A →ₐ[R] A') (n : ℕ) (a : A) :
    mapAlgHom F (monomial n a) = monomial n (F a) :=
  mapAddHom_monomial F n a

/-- If $F : A \to A'$ is bijective, then so is $A\langle x\rangle \to A'\langle x\rangle$. -/
theorem mapAlgHom_bijective {F : A →ₐ[R] A'} (hF : Function.Bijective F) :
    Function.Bijective (mapAlgHom F) := by
  refine ⟨fun x y h ↦ EvenVariableAlgebra.ext (Finsupp.ext fun n ↦ hF.1 ?_), fun y ↦ ?_⟩
  · rw [← coeff_mapAlgHom, ← coeff_mapAlgHom, h]
  · induction y using EvenVariableAlgebra.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add n b y hy =>
      obtain ⟨⟨x, rfl⟩, a, rfl⟩ := hy, hF.2 b
      exact ⟨monomial n a + x, by rw [map_add, mapAlgHom_monomial]⟩

variable {𝒜 : ℕ → Submodule R A} {𝒜' : ℕ → Submodule R A'}

/-- If $F : A \to A'$ is injective and preserves and reflects the degrees, then so does
$A\langle x\rangle \to A'\langle x\rangle$. -/
theorem mapAlgHom_mem_grade_iff {F : A →ₐ[R] A'} (hF : Function.Injective F)
    (hg : ∀ n a, F a ∈ 𝒜' n ↔ a ∈ 𝒜 n) (d n : ℕ) (x : EvenVariableAlgebra A) :
    mapAlgHom F x ∈ grade 𝒜' d n ↔ x ∈ grade 𝒜 d n := by
  rw [mem_grade_iff, mem_grade_iff]
  refine forall_congr' fun m ↦ ?_
  rw [coeff_mapAlgHom]
  split_ifs
  · exact hg _ _
  · rw [Submodule.mem_bot, Submodule.mem_bot, map_eq_zero_iff F hF]

/-- If $F : A \to A'$ preserves the degrees and commutes with the differentials, then
$A\langle x \mid \partial x = z\rangle \to A'\langle x \mid \partial x = F(z)\rangle$ commutes with
the differentials. -/
theorem mapAlgHom_evenPolynomialDifferential [GradedAlgebra 𝒜] [GradedAlgebra 𝒜']
    {F : A →ₐ[R] A'} (hg : ∀ n, ∀ a ∈ 𝒜 n, F a ∈ 𝒜' n) {dA : A →ₗ[R] A} {dA' : A' →ₗ[R] A'}
    (hd : ∀ a, F (dA a) = dA' (F a)) (z : A) (x : EvenVariableAlgebra A) :
    mapAlgHom F (evenPolynomialDifferential 𝒜 dA z x) =
      evenPolynomialDifferential 𝒜' dA' (F z) (mapAlgHom F x) := by
  induction x using EvenVariableAlgebra.induction_on with
  | zero => simp only [map_zero]
  | add n a x hx =>
    simp only [map_add, hx, mapAlgHom_monomial, evenPolynomialDifferential_monomial, hd]
    congr 2
    split_ifs
    · exact map_zero _
    · rw [mapAlgHom_monomial, map_mul]
      exact congrArg (fun t ↦ monomial (n - 1) (t * F z))
        (algHom_signRingHom 𝒜 𝒜' F hg 1 a)

end EvenVariableAlgebra

/-! ### Isomorphisms -/

/-- An isomorphism $F : A \to A'$ of differential graded algebras extends to an isomorphism
$A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle \cong
  A'\langle x_1, \dots, x_r \mid \partial x_i = F(z_i)\rangle$ of differential graded algebras. -/
theorem StrictCommDGAlgebra.exists_algHom_adjoinEvenVariables {R : Type u} [CommRing R] (d : ℕ)
    (hd : Odd d) (r : ℕ) {B : StrictCommDGAlgebra.{u, v} R} {B' : StrictCommDGAlgebra.{u, w} R}
    {F : B.carrier →ₐ[R] B'.carrier} (hF : Function.Bijective F)
    (hg : ∀ n a, F a ∈ B'.grade n ↔ a ∈ B.grade n)
    (hdF : ∀ a, F (B.differential a) = B'.differential (F a)) {z : Fin r → B.cycles d}
    {z' : Fin r → B'.cycles d} (hz : ∀ i, (z' i : B'.carrier) = F (z i)) :
    ∃ G : (adjoinEvenVariables d hd r B z).carrier →ₐ[R] (adjoinEvenVariables d hd r B' z').carrier,
      Function.Bijective G ∧
      (∀ n y, G y ∈ (adjoinEvenVariables d hd r B' z').grade n ↔
        y ∈ (adjoinEvenVariables d hd r B z).grade n) ∧
      (∀ y, G ((adjoinEvenVariables d hd r B z).differential y) =
        (adjoinEvenVariables d hd r B' z').differential (G y)) ∧
      ∀ a, G (adjoinEvenVariablesHom d hd r B z a) = adjoinEvenVariablesHom d hd r B' z' (F a) := by
  induction r generalizing B B' with
  | zero => exact ⟨F, hF, hg, hdF, fun _ ↦ rfl⟩
  | succ r ih =>
    let F' : (B.adjoinEvenVariable d hd (z 0)).carrier →ₐ[R]
        (B'.adjoinEvenVariable d hd (z' 0)).carrier := EvenVariableAlgebra.mapAlgHom F
    have hF' (a : B.carrier) : F' (B.adjoinEvenVariableHom d hd (z 0) a) =
        B'.adjoinEvenVariableHom d hd (z' 0) (F a) := EvenVariableAlgebra.mapAlgHom_monomial F 0 a
    obtain ⟨G, h₁, h₂, h₃, h₄⟩ := ih (F := F') (EvenVariableAlgebra.mapAlgHom_bijective hF)
      (EvenVariableAlgebra.mapAlgHom_mem_grade_iff hF.1 hg (d + 1))
      (fun y ↦ (EvenVariableAlgebra.mapAlgHom_evenPolynomialDifferential (fun n a ↦ (hg n a).2) hdF
        _ y).trans (congrArg (fun t ↦ evenPolynomialDifferential B'.grade B'.differential t _)
          (hz 0).symm))
      (z := fun i ↦ B.adjoinEvenVariableCycle d hd (z 0) d (z i.succ))
      (z' := fun i ↦ B'.adjoinEvenVariableCycle d hd (z' 0) d (z' i.succ))
      fun i ↦ (congrArg _ (hz i.succ)).trans (hF' _).symm
    exact ⟨G, h₁, h₂, h₃, fun a ↦ (h₄ _).trans (congrArg _ (hF' a))⟩

end DividedPowers.TateResolution
