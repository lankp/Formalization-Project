/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Abelian/InverseSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import Mathlib.CategoryTheory.Subobject.Limits
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Inverse systems in additive and abelian categories; the Mittag-Leffler condition

Stacks, Homological Algebra, Section 12.31: the category of inverse systems in an additive (resp.
abelian) category is additive (resp. abelian, with exactness detected termwise) (02MZ), and the
Mittag-Leffler condition for an inverse system in an abelian category (02N0).
-/

@[expose] public section

section

/-!
The Mittag-Leffler condition for an inverse system in an abelian category.

A Stacks inverse system is indexed by the directed set `ℕ`, so we model it as a
functor `F : ℕᵒᵖ ⥤ C`. For `i ≤ k` the transition map `A_k → A_i` is
`F.map (homOfLE …).op`, and its image, as a subobject of `A_i`, is `transitionImage F i k`.
The system is Mittag-Leffler when for every `i` the images `Im(A_k → A_i)`
stabilize: there is some `c ≥ i` with `Im(A_k → A_i) = Im(A_c → A_i)` for all
`k ≥ c`.
-/

open CategoryTheory CategoryTheory.Limits Opposite

variable {C : Type*} [Category C] [Abelian C]

/-- The image of the transition map `A_k → A_i` (for `i ≤ k`) of the inverse
system `F : ℕᵒᵖ ⥤ C`, viewed as a subobject of `A_i = F.obj (op i)`. -/
noncomputable def transitionImage (F : ℕᵒᵖ ⥤ C) (i k : ℕ) (h : i ≤ k) :
    Subobject (F.obj (op i)) :=
  Subobject.mk (image.ι (F.map (homOfLE h).op))

/-- **Stacks Tag 02N0.** The inverse system `F : ℕᵒᵖ ⥤ C` over an abelian
category satisfies the *Mittag-Leffler condition* if for every `i` there exists
`c = c(i) ≥ i` such that `Im(A_k → A_i) = Im(A_c → A_i)` for all `k ≥ c`. -/
@[stacks 02N0, ega "0 13.1.2" "ℕ-indexed systems", ega "III 4.1.7", sga "4½ Rapport 4.11"]
def IsMittagLefflerCategorical (F : ℕᵒᵖ ⥤ C) : Prop :=
  ∀ i : ℕ, ∃ c : ℕ, ∃ hic : i ≤ c, ∀ k : ℕ, ∀ hck : c ≤ k,
    transitionImage F i k (hic.trans hck) = transitionImage F i c hic

end
