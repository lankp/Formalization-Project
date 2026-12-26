/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.AdjoinDegreeZeroCycle
public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.StrictCommDGAlgebra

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

In the namespace `DividedPowers.TateResolution.StrictCommDGAlgebra`:

* `koszulExtensionInclusion_mem_grade`, `differential_koszulExtensionInclusion`: the inclusion of
  $B$ is a homomorphism of differential graded algebras.
* `koszulExtensionGenerator_mem_grade`, `differential_koszulExtensionGenerator`: the variable $y_j$
  has degree $1$ and differential $f_j$.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Theorem 6.1.8.

## Tags

Koszul complex, differential graded algebra, exterior variable
-/

@[expose] public section

namespace DividedPowers.TateResolution

open OddVariableExtension

universe u v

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

end StrictCommDGAlgebra

end DividedPowers.TateResolution
