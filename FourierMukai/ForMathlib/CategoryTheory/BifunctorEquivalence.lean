/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.CategoryTheory.Whiskering

/-!
# Restriction of bifunctors along an equivalence

## Main definitions

* `CategoryTheory.Functor.isoOfIsoCompEquivalence`: bifunctors `C₂ᵒᵖ ⥤ C₂ ⥤ E` whose restrictions
  along an equivalence `C₁ ⥤ C₂` in both variables are isomorphic are isomorphic.
-/

@[expose] public section

namespace CategoryTheory.Functor

variable {C₁ C₂ E : Type*} [Category* C₁] [Category* C₂] [Category* E]

/-- Two bifunctors on a category `C₂` are isomorphic if their restrictions along an equivalence
`C₁ ⥤ C₂` in both variables are. -/
noncomputable def isoOfIsoCompEquivalence (F : C₁ ⥤ C₂) [F.IsEquivalence] {A A' : C₂ᵒᵖ ⥤ C₂ ⥤ E}
    (α : F.op ⋙ A ⋙ (whiskeringLeft _ _ E).obj F ≅ F.op ⋙ A' ⋙ (whiskeringLeft _ _ E).obj F) :
    A ≅ A' :=
  (F.asEquivalence.congrLeft.fullyFaithfulInverse.whiskeringRight _).preimageIso
    (F.asEquivalence.op.congrLeft.fullyFaithfulInverse.preimageIso α)

end CategoryTheory.Functor
