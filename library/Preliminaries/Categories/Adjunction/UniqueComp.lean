/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/UniqueComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates

/-!
# Uniqueness of a left adjoint and composition of adjunctions

Let `adj₀₁ : F₀₁ ⊣ G₁₀` and `adj₁₂ : F₁₂ ⊣ G₂₁` be adjunctions, let `adj₀₂ : F₀₂ ⊣ G₂₀` be a
third one, and let `e : G₂₁ ⋙ G₁₀ ≅ G₂₀` compare the composite of the two right adjoints with
the third.  Then `F₀₁ ⋙ F₁₂` and `F₀₂` are two left adjoints of `G₂₀` — the first by composing
the two adjunctions and reading the resulting right adjoint through `e` — so they are
isomorphic in two *a priori* different ways: by
`CategoryTheory.Adjunction.leftAdjointUniq`, the uniqueness of a left adjoint, and by
`CategoryTheory.Adjunction.leftAdjointCompIso`, the induced comparison of left adjoints.

This file identifies them.  The point of the identification is that it is
`leftAdjointCompIso` for which Mathlib proves the pseudofunctor coherences —
`CategoryTheory.Adjunction.leftAdjointCompIso_assoc`,
`CategoryTheory.Adjunction.leftAdjointCompIso_comp_id` and
`CategoryTheory.Adjunction.leftAdjointCompIso_id_comp` — so a comparison of left adjoints
*defined* by uniqueness inherits all of them, each from the corresponding coherence of the
comparisons `e` of right adjoints.

## Main results

* `CategoryTheory.Adjunction.leftAdjointUniq_ofNatIsoRight_comp`: the comparison of
  `F₀₁ ⋙ F₁₂` with `F₀₂` given by uniqueness of a left adjoint of `G₂₀` is the comparison
  induced by `e`.

## Implementation notes

Both isomorphisms are values of `CategoryTheory.conjugateIsoEquiv`, so it suffices to compare
their conjugates, and `CategoryTheory.conjugateEquiv` is a bijection.  The conjugate of the
uniqueness comparison is `e.inv` by
`DCAG.CategoryTheory.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom`, and the conjugate of
the induced comparison is `e.inv` by definition.

The three coherences are then Mathlib's, with no further work: the hypothesis of each is a
coherence of the comparisons of *right* adjoints, which is where such a coherence is usually
available, since right adjoints are the ones given by an explicit construction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor

namespace CategoryTheory.Adjunction

variable {C₀ C₁ C₂ C₃ : Type*} [Category* C₀] [Category* C₁] [Category* C₂] [Category* C₃]

section

variable {F₀₁ : C₀ ⥤ C₁} {F₁₂ : C₁ ⥤ C₂} {F₀₂ : C₀ ⥤ C₂}
  {G₁₀ : C₁ ⥤ C₀} {G₂₁ : C₂ ⥤ C₁} {G₂₀ : C₂ ⥤ C₀}

/-- **The comparison of two left adjoints of one functor is the comparison induced by the
comparison of the right adjoints.**

`F₀₁ ⋙ F₁₂` is left adjoint to `G₂₁ ⋙ G₁₀`, hence to `G₂₀` through `e`, and `F₀₂` is left
adjoint to `G₂₀`; so the two are compared both by uniqueness of a left adjoint and by
`CategoryTheory.Adjunction.leftAdjointCompIso`.  The two comparisons agree. -/
theorem leftAdjointUniq_ofNatIsoRight_comp (adj₀₁ : F₀₁ ⊣ G₁₀) (adj₁₂ : F₁₂ ⊣ G₂₁)
    (adj₀₂ : F₀₂ ⊣ G₂₀) (e : G₂₁ ⋙ G₁₀ ≅ G₂₀) :
    leftAdjointUniq ((adj₀₁.comp adj₁₂).ofNatIsoRight e) adj₀₂ =
      leftAdjointCompIso adj₀₁ adj₁₂ adj₀₂ e := by
  refine Iso.ext ((conjugateEquiv adj₀₂ (adj₀₁.comp adj₁₂)).injective ?_)
  rw [DCAG.CategoryTheory.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom]
  simp [leftAdjointCompIso]

end

/-- Reading an adjunction through the identity isomorphism of its right adjoint returns the
adjunction. -/
theorem ofNatIsoRight_refl {L : C₀ ⥤ C₁} {R : C₁ ⥤ C₀} (adj : L ⊣ R) :
    adj.ofNatIsoRight (Iso.refl R) = adj := by
  apply Adjunction.ext
  simp [Adjunction.ofNatIsoRight]

end CategoryTheory.Adjunction

end
