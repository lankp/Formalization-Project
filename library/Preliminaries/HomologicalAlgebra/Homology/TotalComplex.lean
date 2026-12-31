/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/Algebra/Homology/TotalComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.TotalComplex
public import Preliminaries.HomologicalAlgebra.GradedObject
import Preliminaries.Tags.StacksAttribute

/-!
# The total complex of a double complex

## Main results

* `HomologicalComplex₂.hasTotal_of_finite`: the total complex exists if every diagonal has
  finitely many nonzero terms.
* `HomologicalComplex₂.ιTotal_d_up_ℤ`: the differential on `A^{p,q}` is `d₁ + (-1)^p d₂`.

## References

* [Stacks Project, Tag 012Z](https://stacks.math.columbia.edu/tag/012Z)
-/

@[expose] public section

open CategoryTheory Limits ComplexShape

add_to_stacks 012Z "for any shapes with a `TotalComplexShape`, over any preadditive category"
  HomologicalComplex₂.total
add_to_stacks 012Z "the tag's \"if it exists\": each `⨁_{π (p, q) = n} A^{p, q}` exists"
  HomologicalComplex₂.HasTotal
add_to_stacks 012Z "the differential is `D₁ + D₂`" HomologicalComplex₂.total_d
add_to_stacks 012Z "`D₁` acts on the summand `A^{p, q}` by `ε₁ • d₁^{p, q}`"
  HomologicalComplex₂.d₁_eq
add_to_stacks 012Z "`D₂` acts on the summand `A^{p, q}` by `ε₂ • d₂^{p, q}`"
  HomologicalComplex₂.d₂_eq
add_to_stacks 012Z "`Tot` as a functor" HomologicalComplex₂.totalFunctor

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Preadditive C]

section existence

variable {I₁ I₂ I₁₂ : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}

/-- In a category with finite coproducts, the total complex exists if for every `n` only finitely
many terms with `π (p, q) = n` are nonzero. -/
@[stacks 012Z "existence: finite coproducts, finitely many nonzero `A^{p, n - p}` for each `n`"]
theorem hasTotal_of_finite (K : HomologicalComplex₂ C c₁ c₂) (c₁₂ : ComplexShape I₁₂)
    [TotalComplexShape c₁ c₂ c₁₂] [HasFiniteCoproducts C]
    (h : ∀ n, {pq : I₁ × I₂ | π c₁ c₂ c₁₂ pq = n ∧ ¬ IsZero ((K.X pq.1).X pq.2)}.Finite) :
    K.HasTotal c₁₂ :=
  GradedObject.hasMap_of_finite _ _ h

end existence

section additive

variable {I₁ I₂ I₁₂ : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  (c₁₂ : ComplexShape I₁₂) [DecidableEq I₁₂] [TotalComplexShape c₁ c₂ c₁₂]

namespace total

variable {K L : HomologicalComplex₂ C c₁ c₂} (φ φ' : K ⟶ L) [K.HasTotal c₁₂] [L.HasTotal c₁₂]

/-- The morphism of total complexes given by a sum is the sum of the morphisms. -/
@[simp]
lemma map_add : map (φ + φ') c₁₂ = map φ c₁₂ + map φ' c₁₂ := by
  ext
  simp

variable (K L) in
/-- The morphism of total complexes given by the zero morphism is zero. -/
@[simp]
lemma map_zero : map (0 : K ⟶ L) c₁₂ = 0 := by
  ext
  simp

end total

variable (C c₁ c₂) [∀ (K : HomologicalComplex₂ C c₁ c₂), K.HasTotal c₁₂]

instance : (totalFunctor C c₁ c₂ c₁₂).Additive where
  map_add := total.map_add _ _ _

end additive

variable (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) [K.HasTotal (up ℤ)]

/-- The differential of the total complex of a double complex indexed by `ℤ` is
`d₁^{p,q} + (-1)^p d₂^{p,q}` on `A^{p,q}`. -/
@[reassoc,
  stacks 012Z "the tag's formula `d₁ + (-1)^p d₂` on each summand, for `ℤ`-cochain complexes",
  sga "4 Vbis 2.3.2" "differential formula", sga "4 XVII 1.1.4" "double complex, ⊕ case"]
theorem ιTotal_d_up_ℤ (p q n : ℤ) (h : p + q = n) :
    K.ιTotal (up ℤ) p q n h ≫ (K.total (up ℤ)).d n (n + 1) =
      (K.d p (p + 1)).f q ≫ K.ιTotal (up ℤ) (p + 1) q (n + 1) (by dsimp; lia) +
        p.negOnePow •
          ((K.X p).d q (q + 1) ≫ K.ιTotal (up ℤ) p (q + 1) (n + 1) (by dsimp; lia)) := by
  rw [K.total_d, Preadditive.comp_add, K.ι_D₁, K.ι_D₂,
    K.d₁_eq (up ℤ) (i₁ := p) (i₁' := p + 1) rfl q (n + 1) (by dsimp; lia),
    K.d₂_eq (up ℤ) p (i₂ := q) (i₂' := q + 1) rfl (n + 1) (by dsimp; lia)]
  simp

end HomologicalComplex₂
