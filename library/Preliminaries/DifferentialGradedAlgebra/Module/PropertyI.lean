/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/PropertyI.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.DirectSumGrading
public import Preliminaries.DifferentialGradedAlgebra.Module.Admissible
public import Preliminaries.DifferentialGradedAlgebra.Module.CharacterDual
public import Preliminaries.Tags.StacksAttribute

/-!
# Property (I)

A right differential graded module `I` has property (I) when it has a decreasing filtration
`I = F₀ ⊇ F₁ ⊇ ⋯` by differential graded submodules such that `I = lim I / Fᵢ`, the inclusions are
admissible monomorphisms, and the quotients `Fᵢ / Fᵢ₊₁` are products of shifts of `A^∨`.

## Main definitions

* `DifferentialGraded.LeftModule.directSumShifts`: the left module `⨁ᵢ A[jᵢ]`.
* `DifferentialGradedModule.productDualShifts`: the right module `∏ᵢ A^∨[kᵢ]`.
* `DifferentialGradedModule.PropertyIFiltration`: a filtration as in property (I).

## Implementation notes

The product `∏ᵢ A^∨[kᵢ]` is the dual of `⨁ᵢ A[-kᵢ]`.  The shift of a left module does not change
the sign of the differential, since the sign in `d(a x) = d(a) x + (-1)^{deg a} a d(x)` does not
depend on the degree of `x`.

## References

* [Stacks Project, Tag 09KQ](https://stacks.math.columbia.edu/tag/09KQ)
* [Stacks Project, Tag 0FQD](https://stacks.math.columbia.edu/tag/0FQD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum

universe u

namespace DifferentialGraded.LeftModule

variable {R : Type u} [CommRing R]

variable {A : DifferentialGradedAlgebra.{u, u} R}

/-- The left differential graded `A`-module `⨁ᵢ A[jᵢ]`. Its component in degree `n` is
`⨁ᵢ A^{n + jᵢ}`, and its differential is that of `A` on every summand. -/
@[implicit_reducible]
def directSumShifts (A : DifferentialGradedAlgebra.{u, u} R) {ι : Type u}
    (j : ι → ℤ) : LeftModule A where
  M := ⨁ _ : ι, A.A
  grading := DirectSum.componentwiseGrading fun i (n : ℤ) ↦ A.grading (n + j i)
  decomposition :=
    letI (i : ι) : DirectSum.Decomposition fun n : ℤ ↦ A.grading (n + j i) :=
      DirectSum.Decomposition.reindex A.grading (Equiv.addRight (j i))
    DirectSum.componentwiseDecomposition fun i (n : ℤ) ↦ A.grading (n + j i)
  isScalarTower := IsScalarTower.of_algebraMap_smul (fun r x ↦ DirectSum.ext fun i ↦ by
    rw [DirectSum.smul_apply, DirectSum.smul_apply, Algebra.algebraMap_eq_smul_one,
      smul_eq_mul, smul_mul_assoc, one_mul])
  smul_mem := by
    intro m n a x ha hx i
    have h := SetLike.mul_mem_graded ha (hx i)
    rwa [← add_assoc] at h
  d := DFinsupp.mapRange.linearMap (fun _ : ι ↦ A.d)
  d_comp_d := by
    refine LinearMap.ext fun x ↦ DirectSum.ext fun i ↦ ?_
    rw [LinearMap.comp_apply, DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange.linearMap_apply,
      DFinsupp.mapRange_apply, DFinsupp.mapRange_apply]
    simpa using LinearMap.congr_fun A.d_comp_d (x i)
  d_mem := by
    intro n x hx i
    have h := A.d_mem (n + j i) (x i) (hx i)
    rwa [show n + j i + 1 = n + 1 + j i by ring] at h
  leibniz := by
    intro m n a x ha hx
    refine DirectSum.ext fun i ↦ ?_
    simp only [DirectSum.add_apply, DirectSum.smul_apply]
    exact A.leibniz m (n + j i) a (x i) ha (hx i)

/-- Membership in the degree-`n` piece of a direct sum of shifts is componentwise. -/
theorem mem_directSumShifts_grading {ι : Type u} (j : ι → ℤ) (n : ℤ)
    (x : ⨁ _ : ι, A.A) :
    x ∈ (directSumShifts A j).grading n ↔ ∀ i, x i ∈ A.grading (n + j i) := Iff.rfl

end DifferentialGraded.LeftModule

namespace DifferentialGradedModule

open DifferentialGraded.LeftModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, u} R}

/-- The product `∏ᵢ A^∨[kᵢ]`, as the graded dual of `⨁ᵢ A[-kᵢ]`. Its component in degree `n`
consists of the characters of `⨁ᵢ A^{-n-kᵢ}`. -/
def productDualShifts (A : DifferentialGradedAlgebra.{u, u} R) {ι : Type u}
    (k : ι → ℤ) : DifferentialGradedModule.{u, u, u} A :=
  DifferentialGraded.LeftModule.dual
    (DifferentialGraded.LeftModule.directSumShifts A fun i ↦ -k i)

/-- A filtration as in property (I): a decreasing filtration `I = F₀ ⊇ F₁ ⊇ ⋯` by differential
graded submodules, separated and complete, whose inclusions are admissible monomorphisms and whose
successive quotients are products of shifts of `A^∨`. The stages are given by injective
homomorphisms to `I`, the quotients by surjective homomorphisms to products of shifts. -/
@[stacks 09KQ "a filtration as in property (I)"]
structure PropertyIFiltration (I : DifferentialGradedModule.{u, u, u} A) where
  /-- The stages `F i` of the decreasing filtration. -/
  F : ℕ → DifferentialGradedModule.{u, u, u} A
  /-- The embedding of the `i`-th stage into the filtered module. -/
  ι : ∀ i, Hom (F i) I
  /-- Each stage embeds. -/
  injective : ∀ i, Function.Injective (ι i).toFun
  /-- The transition inclusion `F (i + 1) ⟶ F i`. -/
  incl : ∀ i, Hom (F (i + 1)) (F i)
  /-- The transition inclusions are compatible with the embeddings into `I`. -/
  incl_comp : ∀ i x, (ι i).toFun ((incl i).toFun x) = (ι (i + 1)).toFun x
  /-- Property (I)(2): every transition inclusion is an admissible monomorphism. -/
  admissible : ∀ i, IsAdmissibleMono (incl i)
  /-- The filtration starts at the whole module: `I = F 0 I`. -/
  top_surjective : Function.Surjective (ι 0).toFun
  /-- Property (I)(1), separatedness: `⋂ᵢ F i I = 0`, i.e. `I → lim I / F i I` is injective. -/
  separated : ∀ x : I.M, (∀ i, ∃ y, (ι i).toFun y = x) → x = 0
  /-- Property (I)(1), completeness: in each degree, `I → lim I / F i I` is surjective. -/
  complete : ∀ (n : ℤ) (x : ℕ → I.M), (∀ i, x i ∈ I.grading n) →
    (∀ i, ∃ y, y ∈ (F i).grading n ∧ x (i + 1) - x i = (ι i).toFun y) →
    ∃ z, z ∈ I.grading n ∧ ∀ i, ∃ y, y ∈ (F i).grading n ∧ z - x i = (ι i).toFun y
  /-- The factors of the `i`-th graded piece `F i I / F (i + 1) I`. -/
  quotientIndex : ℕ → Type u
  /-- The shift attached to each factor of the `i`-th graded piece. -/
  quotientShift : ∀ i, quotientIndex i → ℤ
  /-- Property (I)(3): the projection of `F i` onto its graded piece. -/
  quotientMap : ∀ i,
    Hom (F i) (productDualShifts A (quotientShift i))
  /-- The projection onto the `i`-th graded piece is surjective. -/
  quotient_surjective : ∀ i, Function.Surjective (quotientMap i).toFun
  /-- Its kernel is the next stage, so the graded piece really is `F i / F (i + 1)`. -/
  quotient_ker : ∀ i, LinearMap.ker (quotientMap i).toFun = LinearMap.range (incl i).toFun

end DifferentialGradedModule

end
