/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForMathlib.RingTheory.Ideal.Maps
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.AdjoinDegreeZeroCycle
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.StrictCommDGAlgebra
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Regular.IsSMulRegular
import StacksFrontier.AlgebraicGeometry.RegularIdealSheafAffine.Algebra

/-!
# The Koszul extension of a differential graded algebra by scalars

Let $B$ be a strictly graded-commutative differential graded algebra over a ring $Q$ and
$f_1, \dots, f_r$ elements of $Q$.  The algebra
$B\langle y_1, \dots, y_r \mid \partial y_j = f_j\rangle$, with exterior variables of degree $1$, is
$B \otimes_Q A$ for the Koszul complex $A$ of $f$.

## Main definitions

* `DividedPowers.TateResolution.StrictCommDGAlgebra.adjoinOne`: the algebra
  $B\langle y \mid \partial y = q\rangle$, for $q$ in $Q$.
* `DividedPowers.TateResolution.StrictCommDGAlgebra.koszulExtension`: the algebra
  $B\langle y_1, \dots, y_r \mid \partial y_j = f_j\rangle$.

## Main results

* `DividedPowers.TateResolution.StrictCommDGAlgebra.exists_isQuasiIso_koszulExtension_baseChange`:
  if $B$ is flat over $Q$ and $f$ is a regular sequence with $R = Q/(f)$, then
  $B\langle y_1, \dots, y_r\rangle \to R \otimes_Q B$, $y_j \mapsto 0$, is a quasi-isomorphism.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Theorem 6.1.8.

## Tags

Koszul complex, differential graded algebra, regular sequence, quasi-isomorphism
-/

open TensorProduct

namespace DividedPowers.TateResolution

open OddVariableExtension Stacks.RingTheory.RegularIdealSheafAffine

universe u v w

namespace StrictCommDGAlgebra

variable {Q : Type u} [CommRing Q]

/-! ### One variable -/

section AdjoinOne

variable (B : StrictCommDGAlgebra.{u, v} Q) (q : Q)

/-- A scalar has degree `0`. -/
theorem algebraMap_mem_grade_zero : algebraMap Q B.carrier q ∈ B.grade 0 :=
  SetLike.algebraMap_mem_graded B.grade q

/-- The algebra $B\langle y \mid \partial y = q\rangle$ with an exterior variable of degree $1$
whose differential is the scalar $q$ ([Avr98, Construction 6.1.1]). -/
noncomputable def adjoinOne : StrictCommDGAlgebra.{u, v} Q where
  carrier := OddVariableExtension B.grade 1
  grade := OddVariableExtension.grade B.grade 1
  strict :=
    haveI : Fact (Odd 1) := ⟨odd_one⟩
    inferInstance
  differential := oddExtensionDifferential B.grade B.differential 1 (algebraMap Q B.carrier q)
  dga := isDifferentialGradedAlgebra_adjoinOne B.grade B.differential
    (B.algebraMap_mem_grade_zero q)

/-- The inclusion $B \to B\langle y\rangle$. -/
noncomputable def adjoinOneInclusion : B.carrier →ₐ[Q] (B.adjoinOne q).carrier :=
  inclusionAlgHom B.grade 1

/-- The variable of $B\langle y\rangle$. -/
noncomputable def adjoinOneGenerator : (B.adjoinOne q).carrier :=
  generator B.grade 1

end AdjoinOne

/-! ### Several variables -/

/-- The algebra $B\langle y_1, \dots, y_r \mid \partial y_j = f_j\rangle$, for scalars $f_j$ in
$Q$; the variables are adjoined one at a time. -/
noncomputable def koszulExtension (B : StrictCommDGAlgebra.{u, v} Q) :
    (r : ℕ) → (Fin r → Q) → StrictCommDGAlgebra.{u, v} Q
  | 0, _ => B
  | r + 1, f => (koszulExtension B r (Fin.init f)).adjoinOne (f (Fin.last r))

/-- The inclusion $B \to B\langle y_1, \dots, y_r\rangle$. -/
noncomputable def koszulExtensionInclusion (B : StrictCommDGAlgebra.{u, v} Q) :
    (r : ℕ) → (f : Fin r → Q) → B.carrier →ₐ[Q] (B.koszulExtension r f).carrier
  | 0, _ => AlgHom.id Q _
  | r + 1, f => ((B.koszulExtension r (Fin.init f)).adjoinOneInclusion (f (Fin.last r))).comp
      (koszulExtensionInclusion B r (Fin.init f))

/-- The variables $y_1, \dots, y_r$. -/
noncomputable def koszulExtensionGenerator (B : StrictCommDGAlgebra.{u, v} Q) :
    (r : ℕ) → (f : Fin r → Q) → Fin r → (B.koszulExtension r f).carrier
  | 0, _ => Fin.elim0
  | r + 1, f => Fin.lastCases
      ((B.koszulExtension r (Fin.init f)).adjoinOneGenerator (f (Fin.last r)))
      fun j ↦ (B.koszulExtension r (Fin.init f)).adjoinOneInclusion (f (Fin.last r))
        (koszulExtensionGenerator B r (Fin.init f) j)

/-- The last of the variables $y_1, \dots, y_{r+1}$ is the one adjoined last. -/
theorem koszulExtensionGenerator_last (B : StrictCommDGAlgebra.{u, v} Q) {r : ℕ}
    (f : Fin (r + 1) → Q) : B.koszulExtensionGenerator (r + 1) f (Fin.last r) =
      (B.koszulExtension r (Fin.init f)).adjoinOneGenerator (f (Fin.last r)) :=
  Fin.lastCases_last (motive := fun _ ↦ (B.koszulExtension (r + 1) f).carrier)

/-- The variables $y_1, \dots, y_r$ of $B\langle y_1, \dots, y_{r+1}\rangle$ are the images of those
of $B\langle y_1, \dots, y_r\rangle$. -/
theorem koszulExtensionGenerator_castSucc (B : StrictCommDGAlgebra.{u, v} Q) {r : ℕ}
    (f : Fin (r + 1) → Q) (j : Fin r) : B.koszulExtensionGenerator (r + 1) f j.castSucc =
      (B.koszulExtension r (Fin.init f)).adjoinOneInclusion (f (Fin.last r))
        (B.koszulExtensionGenerator r (Fin.init f) j) :=
  Fin.lastCases_castSucc (motive := fun _ ↦ (B.koszulExtension (r + 1) f).carrier) j

/-- The inclusion $B \to B\langle y_1, \dots, y_r\rangle$ preserves the degrees. -/
theorem koszulExtensionInclusion_mem_grade (B : StrictCommDGAlgebra.{u, v} Q) {r : ℕ}
    (f : Fin r → Q) {n : ℕ} {b : B.carrier} (hb : b ∈ B.grade n) :
    B.koszulExtensionInclusion r f b ∈ (B.koszulExtension r f).grade n := by
  induction r with
  | zero => exact hb
  | succ r ih => exact inclusion_mem_grade _ 1 n (ih (Fin.init f))

/-- The inclusion $B \to B\langle y_1, \dots, y_r\rangle$ commutes with the differentials. -/
theorem differential_koszulExtensionInclusion (B : StrictCommDGAlgebra.{u, v} Q) {r : ℕ}
    (f : Fin r → Q) (b : B.carrier) :
    (B.koszulExtension r f).differential (B.koszulExtensionInclusion r f b) =
      B.koszulExtensionInclusion r f (B.differential b) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    exact (oddExtensionDifferential_inclusion _ _ 1 _ _).trans (congrArg _ (ih (Fin.init f)))

/-- The variables $y_j$ have degree $1$. -/
theorem koszulExtensionGenerator_mem_grade (B : StrictCommDGAlgebra.{u, v} Q) {r : ℕ}
    (f : Fin r → Q) (j : Fin r) :
    B.koszulExtensionGenerator r f j ∈ (B.koszulExtension r f).grade 1 := by
  induction r with
  | zero => exact j.elim0
  | succ r ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · rw [koszulExtensionGenerator_last]
      exact generator_mem_grade _ 1
    · rw [koszulExtensionGenerator_castSucc]
      exact inclusion_mem_grade _ 1 1 (ih (Fin.init f) j)

/-- The differential of $y_j$ is $f_j$. -/
theorem differential_koszulExtensionGenerator (B : StrictCommDGAlgebra.{u, v} Q) {r : ℕ}
    (f : Fin r → Q) (j : Fin r) :
    (B.koszulExtension r f).differential (B.koszulExtensionGenerator r f j) =
      algebraMap Q (B.koszulExtension r f).carrier (f j) := by
  induction r with
  | zero => exact j.elim0
  | succ r ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · rw [koszulExtensionGenerator_last]
      exact (oddExtensionDifferential_generator _ _ 1 _).trans
        (AlgHom.commutes (inclusionAlgHom _ 1) _)
    · rw [koszulExtensionGenerator_castSucc]
      exact (oddExtensionDifferential_inclusion _ _ 1 _ _).trans
        ((congrArg _ (ih (Fin.init f) j)).trans (AlgHom.commutes (inclusionAlgHom _ 1) _))

/-! ### Base change along a surjection -/

section BaseChangeMap

variable {A : Type v} [Ring A] [Algebra Q A] (𝒜 : ℕ → Submodule Q A) (dA : A →ₗ[Q] A)
  {R R' : Type w} [CommRing R] [Algebra Q R] [CommRing R'] [Algebra Q R'] (ρ : R →ₐ[Q] R')

variable (A) in
/-- The map $R \otimes_Q A \to R' \otimes_Q A$ induced by a map of $Q$-algebras $R \to R'$. -/
noncomputable def baseChangeMap : R ⊗[Q] A →+* R' ⊗[Q] A :=
  (Algebra.TensorProduct.map ρ (AlgHom.id Q A)).toRingHom

@[simp]
theorem baseChangeMap_tmul (x : R) (a : A) : baseChangeMap A ρ (x ⊗ₜ[Q] a) = ρ x ⊗ₜ[Q] a :=
  Algebra.TensorProduct.map_tmul _ _ _ _

/-- The map $R \otimes_Q A \to R' \otimes_Q A$ preserves the degrees. -/
theorem baseChangeMap_mem_grade {n : ℕ} {x : R ⊗[Q] A} (hx : x ∈ (𝒜 n).baseChange R) :
    baseChangeMap A ρ x ∈ (𝒜 n).baseChange R' :=
  Submodule.baseChange_induction _ R (p := fun x ↦ baseChangeMap A ρ x ∈ (𝒜 n).baseChange R')
    (by rw [map_zero]; exact zero_mem _) (fun x y hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun s a ha ↦ by
      rw [baseChangeMap_tmul]
      exact Submodule.tmul_mem_baseChange_of_mem _ ha) hx

/-- The map $R \otimes_Q A \to R' \otimes_Q A$ commutes with the differentials. -/
theorem baseChangeMap_differential (x : R ⊗[Q] A) :
    baseChangeMap A ρ (dA.baseChange R x) = dA.baseChange R' (baseChangeMap A ρ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s a => simp

variable {ρ}

/-- If $R \to R'$ is surjective, then $R \otimes_Q A \to R' \otimes_Q A$ is surjective in every
degree. -/
theorem exists_baseChangeMap_eq (hρ : Function.Surjective ρ) {n : ℕ} {y : R' ⊗[Q] A}
    (hy : y ∈ (𝒜 n).baseChange R') : ∃ x ∈ (𝒜 n).baseChange R, baseChangeMap A ρ x = y :=
  Submodule.baseChange_induction _ R'
    (p := fun y ↦ ∃ x ∈ (𝒜 n).baseChange R, baseChangeMap A ρ x = y)
    ⟨0, zero_mem _, map_zero _⟩
    (fun _ _ ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩ ↦ ⟨x + y, add_mem hx hy, by rw [map_add, hx', hy']⟩)
    (fun s a ha ↦ by
      obtain ⟨t, rfl⟩ := hρ s
      exact ⟨t ⊗ₜ[Q] a, Submodule.tmul_mem_baseChange_of_mem t ha, baseChangeMap_tmul ρ t a⟩) hy

/-- If $R \to R'$ is surjective with kernel $q R$, then the kernel of
$R \otimes_Q A \to R' \otimes_Q A$ is $q (R \otimes_Q A)$. -/
theorem baseChangeMap_eq_zero_iff (hρ : Function.Surjective ρ) {q : Q}
    (hker : ∀ x, ρ x = 0 ↔ ∃ c, q • c = x) (x : R ⊗[Q] A) :
    baseChangeMap A ρ x = 0 ↔ ∃ c : R ⊗[Q] A, q • c = x := by
  have h : Function.Exact ((DistribSMul.toLinearMap Q R q).rTensor A) (ρ.toLinearMap.rTensor A) :=
    rTensor_exact A (fun x ↦ hker x) hρ
  refine (h x).trans (exists_congr fun c ↦ ?_)
  rw [LinearMap.rTensor_smul_action, DistribSMul.toLinearMap_apply]

/-- If $R \to R'$ is surjective with kernel $q R$, then the kernel of
$R \otimes_Q A_n \to R' \otimes_Q A_n$ is $q (R \otimes_Q A_n)$. -/
theorem baseChangeMap_eq_zero_iff_of_mem_grade [GradedAlgebra 𝒜] (hρ : Function.Surjective ρ)
    {q : Q} (hker : ∀ x, ρ x = 0 ↔ ∃ c, q • c = x) {n : ℕ} {x : R ⊗[Q] A}
    (hx : x ∈ (𝒜 n).baseChange R) :
    baseChangeMap A ρ x = 0 ↔ ∃ c ∈ (𝒜 n).baseChange R, q • c = x := by
  refine (baseChangeMap_eq_zero_iff hρ hker x).trans ⟨?_, fun ⟨c, _, hc⟩ ↦ ⟨c, hc⟩⟩
  rintro ⟨c, rfl⟩
  let 𝒢 (n : ℕ) : Submodule R (R ⊗[Q] A) := (𝒜 n).baseChange R
  refine ⟨(DirectSum.decompose 𝒢 c n : R ⊗[Q] A), Subtype.property _, ?_⟩
  have h := DirectSum.decompose_of_mem_same 𝒢 hx
  rw [← algebraMap_smul R q c, DirectSum.decompose_smul] at h
  rw [← algebraMap_smul R q, ← algebraMap_smul R q c]
  exact h

end BaseChangeMap

section Reduction

variable (B : StrictCommDGAlgebra.{u, v} Q) {R R' : Type w} [CommRing R] [Algebra Q R] [CommRing R']
  [Algebra Q R'] {ρ : R →ₐ[Q] R'}

/-- Let $q$ be a scalar that is a nonzerodivisor on $R$, let $R \to R'$ be surjective with kernel
$q R$, and let $B$ be flat over $Q$.  Then $(R \otimes_Q B)\langle y \mid \partial y = q\rangle \to
R' \otimes_Q B$, $y \mapsto 0$, is a quasi-isomorphism. -/
theorem isQuasiIso_adjoinOne_baseChange [Module.Flat Q B.carrier] (hρ : Function.Surjective ρ)
    (q : Q) (hker : ∀ x, ρ x = 0 ↔ ∃ c, q • c = x) (hreg : IsSMulRegular R q) :
    IsQuasiIso ((B.baseChange R).adjoinOne (algebraMap Q R q)).grade
      ((B.baseChange R).adjoinOne (algebraMap Q R q)).differential
      (B.baseChange R').grade (B.baseChange R').differential
      (adjoinOneToQuotient (B.baseChange R).grade (baseChangeMap B.carrier ρ)) := by
  have hmul (c : R ⊗[Q] B.carrier) :
      c * algebraMap R (R ⊗[Q] B.carrier) (algebraMap Q R q) = q • c := by
    rw [← Algebra.commutes, ← Algebra.smul_def, algebraMap_smul]
  have h0 (c : R ⊗[Q] B.carrier) (h : q • c = 0) : c = 0 :=
    (hreg.rTensor B.carrier).right_eq_zero_of_smul h
  refine isQuasiIso_adjoinOneToQuotient ((B.baseChange R).algebraMap_mem_grade_zero _)
    (fun n a _ h ↦ h0 a ((hmul a).symm.trans h))
    (fun n a ha ↦ baseChangeMap_mem_grade B.grade ρ ha)
    (baseChangeMap_differential B.differential ρ)
    (fun n b hb ↦ exists_baseChangeMap_eq B.grade hρ hb) fun n a ha ↦
      (baseChangeMap_eq_zero_iff_of_mem_grade B.grade hρ hker ha).trans
        (exists_congr fun c ↦ and_congr_right fun _ ↦ ?_)
  exact iff_of_eq (congrArg (· = a) (hmul c).symm)

end Reduction

/-! ### The reduction for a regular sequence -/

section Regular

/-- The first `r` elements of a weakly regular sequence of $r + 1$ elements form a weakly regular
sequence. -/
theorem _root_.RingTheory.Sequence.IsWeaklyRegular.ofFn_init {r : ℕ} {f : Fin (r + 1) → Q}
    (hf : RingTheory.Sequence.IsWeaklyRegular Q (List.ofFn f)) :
    RingTheory.Sequence.IsWeaklyRegular Q (List.ofFn (Fin.init f)) :=
  (isWeaklyRegular_ofFn_iff _).2 fun j ↦ (isWeaklyRegular_ofFn_iff f).1 hf j.castSucc

variable (B : StrictCommDGAlgebra.{u, v} Q)

/-- If $Q \to R$ is bijective, then $B \to R \otimes_Q B$, $b \mapsto 1 \otimes b$, is a
quasi-isomorphism. -/
theorem isQuasiIso_includeRight {R : Type u} [CommRing R] [Algebra Q R]
    (h : Function.Bijective (algebraMap Q R)) :
    IsQuasiIso B.grade B.differential (B.baseChange R).grade (B.baseChange R).differential
      (Algebra.TensorProduct.includeRight : B.carrier →ₐ[Q] R ⊗[Q] B.carrier).toRingHom :=
  have hb := Algebra.TensorProduct.includeRight_bijective (B := B.carrier) h
  .of_bijective hb (mem_grade_iff_of_injective B.grade (B.baseChange R).grade hb.1
    fun _ _ ha ↦ Submodule.tmul_mem_baseChange_of_mem 1 ha)
    fun _ ↦ (LinearMap.baseChange_tmul _ _ _).symm

/-- Let $f_1, \dots, f_{r+1}$ be a weakly regular sequence of `Q` with $R = Q/(f)$ and let
$I = (f_1, \dots, f_r)$.  Then $f_{r+1}$ is a nonzerodivisor on $Q/I$ and $R$ is the quotient of
$Q/I$ by $f_{r+1}$. -/
theorem exists_algHom_quotient_span_init {r : ℕ} (f : Fin (r + 1) → Q)
    (hf : RingTheory.Sequence.IsWeaklyRegular Q (List.ofFn f)) {R : Type u} [CommRing R]
    [Algebra Q R] (hR : Function.Surjective (algebraMap Q R))
    (hker : RingHom.ker (algebraMap Q R) = Ideal.span (Set.range f)) :
    ∃ ρ : Q ⧸ Ideal.span (Set.range (Fin.init f)) →ₐ[Q] R, Function.Surjective ρ ∧
      (∀ x, ρ x = 0 ↔ ∃ c, f (Fin.last r) • c = x) ∧
      IsSMulRegular (Q ⧸ Ideal.span (Set.range (Fin.init f))) (f (Fin.last r)) := by
  have hr : Set.range f = insert (f (Fin.last r)) (Set.range (Fin.init f)) := by
    rw [← Fin.range_snoc, Fin.snoc_init_self]
  let I := Ideal.span (Set.range (Fin.init f))
  let ρ : Q ⧸ I →ₐ[Q] R := Ideal.Quotient.liftₐ I (Algebra.ofId Q R) fun a ha ↦ by
    change algebraMap Q R a = 0
    rw [← RingHom.mem_ker, hker, hr]
    exact Ideal.span_mono (Set.subset_insert _ _) ha
  refine ⟨ρ, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := hR x
    exact ⟨Ideal.Quotient.mk I a, rfl⟩
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change algebraMap Q R a = 0 ↔ _
    rw [← RingHom.mem_ker, hker, hr]
    exact Ideal.mem_span_insert_iff_exists_smul_mk_eq
  · exact (isRegularRel_iff_isSMulRegular_quotient _ _).1
      ((isWeaklyRegular_ofFn_iff f).1 hf (Fin.last r))

/-- **The quasi-isomorphism $B \otimes \alpha$** ([Avr98, Theorem 6.1.8, proof]).  Let `B` be flat
over `Q` and let $f_1, \dots, f_r$ be a weakly regular sequence of `Q` with $R = Q/(f)$.  Then the
map $B\langle y_1, \dots, y_r \mid \partial y_j = f_j\rangle \to R \otimes_Q B$,
$b \mapsto 1 \otimes b$, $y_j \mapsto 0$, is a quasi-isomorphism. -/
theorem exists_isQuasiIso_koszulExtension_baseChange [Module.Flat Q B.carrier] {r : ℕ}
    (f : Fin r → Q) (hf : RingTheory.Sequence.IsWeaklyRegular Q (List.ofFn f)) {R : Type u}
    [CommRing R] [Algebra Q R] (hR : Function.Surjective (algebraMap Q R))
    (hker : RingHom.ker (algebraMap Q R) = Ideal.span (Set.range f)) :
    ∃ θ : (B.koszulExtension r f).carrier →+* R ⊗[Q] B.carrier,
      IsQuasiIso (B.koszulExtension r f).grade (B.koszulExtension r f).differential
        (B.baseChange R).grade (B.baseChange R).differential θ ∧
      (∀ b, θ (B.koszulExtensionInclusion r f b) = 1 ⊗ₜ b) ∧
      ∀ j, θ (B.koszulExtensionGenerator r f j) = 0 := by
  induction r generalizing R with
  | zero =>
    refine ⟨_, B.isQuasiIso_includeRight ⟨(RingHom.injective_iff_ker_eq_bot _).mpr ?_, hR⟩,
      fun _ ↦ rfl, fun j ↦ j.elim0⟩
    rw [hker, Set.range_eq_empty, Ideal.span_empty]
  | succ r ih =>
    obtain ⟨ρ, hρ, hρ0, hreg⟩ := exists_algHom_quotient_span_init f hf hR hker
    obtain ⟨θ, hθ, hθb, hθy⟩ := ih (Fin.init f) hf.ofFn_init Ideal.Quotient.mk_surjective
      Ideal.mk_ker
    have h₁ := hθ.adjoinOneMap
      ((B.koszulExtension r (Fin.init f)).algebraMap_mem_grade_zero (f (Fin.last r)))
    have hq : θ (algebraMap Q (B.koszulExtension r (Fin.init f)).carrier (f (Fin.last r))) =
        algebraMap (Q ⧸ Ideal.span (Set.range (Fin.init f))) (_ ⊗[Q] B.carrier)
          (algebraMap Q _ (f (Fin.last r))) := by
      rw [← AlgHom.commutes (B.koszulExtensionInclusion r (Fin.init f)), hθb,
        ← IsScalarTower.algebraMap_apply]
      exact Algebra.TensorProduct.includeRight.commutes _
    replace h₁ := (congrArg (fun t ↦ IsQuasiIso _ _ (OddVariableExtension.grade _ 1)
      (oddExtensionDifferential _ (B.baseChange _).differential 1 t)
      (adjoinOneMap hθ.map_mem_grade)) hq).mp h₁
    have h (b) : adjoinOneToQuotient (B.baseChange _).grade (baseChangeMap B.carrier ρ)
        (adjoinOneMap hθ.map_mem_grade (inclusion _ 1 b)) = baseChangeMap B.carrier ρ (θ b) :=
      (congrArg (adjoinOneToQuotient (B.baseChange _).grade (baseChangeMap B.carrier ρ))
        (adjoinOneMap_inclusion _ _)).trans (adjoinOneToQuotient_inclusion _)
    refine ⟨_, (B.isQuasiIso_adjoinOne_baseChange hρ _ hρ0 hreg).comp h₁, fun b ↦
      (h (B.koszulExtensionInclusion r (Fin.init f) b)).trans
        (by rw [hθb, baseChangeMap_tmul, map_one]), Fin.lastCases ?_ fun j ↦ ?_⟩
    · refine (congrArg _ (B.koszulExtensionGenerator_last f)).trans ?_
      exact (congrArg (adjoinOneToQuotient (B.baseChange _).grade (baseChangeMap B.carrier ρ))
        (adjoinOneMap_generator _)).trans adjoinOneToQuotient_generator
    · refine (congrArg _ (B.koszulExtensionGenerator_castSucc f j)).trans ((h _).trans ?_)
      rw [hθy, map_zero]

end Regular

end StrictCommDGAlgebra

end DividedPowers.TateResolution
