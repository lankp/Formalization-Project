/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/Embedding/StupidTruncHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Preliminaries.DerivedCategories.Embedding.StupidTrunc
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The cohomology of the inclusion of a stupid truncation

For a cochain complex `K` the inclusion `σ^{≥a}K ⟶ K` of its stupid truncation is an isomorphism on
cohomology above degree `a`, and surjective in degree `a`.

## Main results

* `HomologicalComplex.isIso_homologyMap_of_isIso_f`,
  `HomologicalComplex.epi_homologyMap_of_isIso_f`: a morphism of complexes is an isomorphism on
  homology in degree `i` if it is one in the degrees `c.prev i`, `i`, `c.next i`, and an epimorphism
  if it is an isomorphism in the degrees `i` and `c.next i`.
* `HomologicalComplex.isIso_homologyMap_ιStupidTrunc_embeddingUpIntGE`,
  `HomologicalComplex.epi_homologyMap_ιStupidTrunc_embeddingUpIntGE`: the statement above.

## References

* [Stacks Project, Tag 08CD](https://stacks.math.columbia.edu/tag/08CD)
* [Stacks Project, Tag 08C8](https://stacks.math.columbia.edu/tag/08C8)
-/

@[expose] public noncomputable section

open CategoryTheory Category CategoryTheory.Limits

namespace HomologicalComplex

universe v u

variable {C : Type u} [Category.{v} C]

section General

variable [Abelian C] {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex C c}

/-- A morphism of complexes that is an isomorphism in the degrees `c.prev i`, `i` and `c.next i` is
an isomorphism on homology in degree `i`. -/
theorem isIso_homologyMap_of_isIso_f (φ : K ⟶ L) (i : ι)
    (h₁ : IsIso (φ.f (c.prev i))) (h₂ : IsIso (φ.f i)) (h₃ : IsIso (φ.f (c.next i))) :
    IsIso (homologyMap φ i) :=
  have := h₁; have := h₃
  ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono' ((shortComplexFunctor C c i).map φ)
    (inferInstanceAs (Epi (φ.f (c.prev i)))) h₂ (inferInstanceAs (Mono (φ.f (c.next i))))

/-- A morphism of complexes that is an isomorphism in the degrees `i` and `c.next i` is an
epimorphism on homology in degree `i`. -/
theorem epi_homologyMap_of_isIso_f (φ : K ⟶ L) (i : ι)
    (h₂ : IsIso (φ.f i)) (h₃ : IsIso (φ.f (c.next i))) :
    Epi (homologyMap φ i) := by
  have := h₃
  have : IsIso ((shortComplexFunctor C c i).map φ).τ₂ := h₂
  have : Mono ((shortComplexFunctor C c i).map φ).τ₃ :=
    inferInstanceAs (Mono (φ.f (c.next i)))
  have : IsIso (ShortComplex.cyclesMap ((shortComplexFunctor C c i).map φ)) :=
    ShortComplex.isIso_cyclesMap_of_isIso_of_mono _
  exact ShortComplex.epi_homologyMap_of_epi_cyclesMap _

end General

section Truncation

variable [HasZeroMorphisms C] [HasZeroObject C] (K : CochainComplex C ℤ) (a : ℤ)

/-- The stupid truncation `σ^{≥a}K` is zero below degree `a`. See also [SGA 4, XVII 1.1.16]. -/
theorem isZero_X_stupidTrunc_embeddingUpIntGE (n : ℤ) (hn : n < a) :
    IsZero ((K.stupidTrunc (ComplexShape.embeddingUpIntGE a)).X n) :=
  CochainComplex.isZero_of_isStrictlyGE _ a n hn

/-- The inclusion `σ^{≥a}K ⟶ K` is an isomorphism in the degrees `n ≥ a`. -/
theorem isIso_ιStupidTrunc_embeddingUpIntGE_f (n : ℤ) (hn : a ≤ n) :
    IsIso ((K.ιStupidTrunc (ComplexShape.embeddingUpIntGE a)).f n) :=
  K.isIso_ιStupidTrunc_f _ (i := (n - a).toNat) (by
    rw [ComplexShape.embeddingUpIntGE_f, Int.toNat_of_nonneg (by lia)]; lia)

end Truncation

section TruncationHomology

variable [Abelian C] (K : CochainComplex C ℤ) (a : ℤ)

/-- The inclusion `σ^{≥a}K ⟶ K` is an isomorphism in the degree after `n`, if `a ≤ n + 1`. -/
private theorem isIso_ιStupidTrunc_embeddingUpIntGE_f_next (n : ℤ) (hn : a ≤ n + 1) :
    IsIso ((K.ιStupidTrunc (ComplexShape.embeddingUpIntGE a)).f ((ComplexShape.up ℤ).next n)) := by
  rw [CochainComplex.next]
  exact K.isIso_ιStupidTrunc_embeddingUpIntGE_f a _ hn

/-- The inclusion `σ^{≥a}K ⟶ K` is an isomorphism on cohomology in the degrees `j > a`. -/
theorem isIso_homologyMap_ιStupidTrunc_embeddingUpIntGE (j : ℤ) (hj : a < j) :
    IsIso (homologyMap (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE a)) j) :=
  isIso_homologyMap_of_isIso_f _ j
    (by
      rw [CochainComplex.prev]
      exact K.isIso_ιStupidTrunc_embeddingUpIntGE_f a (j - 1) (by lia))
    (K.isIso_ιStupidTrunc_embeddingUpIntGE_f a j hj.le)
    (K.isIso_ιStupidTrunc_embeddingUpIntGE_f_next a j (by lia))

/-- The inclusion `σ^{≥a}K ⟶ K` is an epimorphism on cohomology in degree `a`. -/
theorem epi_homologyMap_ιStupidTrunc_embeddingUpIntGE :
    Epi (homologyMap (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE a)) a) :=
  epi_homologyMap_of_isIso_f _ a (K.isIso_ιStupidTrunc_embeddingUpIntGE_f a a le_rfl)
    (K.isIso_ιStupidTrunc_embeddingUpIntGE_f_next a a (by lia))

end TruncationHomology

end HomologicalComplex

end
