/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CategoricalPreliminaries.Defs

/-!
# Tensor product, pullback and direct image: the data

Pullback, direct image and tensor product on a family of categories over a category of spaces.

## Main definitions

* `BaseChange.FMCube.TensorPullPushData`: `PullPushData` (`D_qc(-)`, `L(-)^*`, `R(-)_*`,
  pseudofunctoriality, `L f^* ⊣ R f_*`) together with the derived tensor product `⊗^L` on every
  `D_qc(X)` (as a bifunctor) and the monoidality isomorphism of derived pullback `L f^*(A ⊗ B) ≅ L
  f^*A ⊗ L f^*B`, natural in `A` and `B`.

## References

* [GL26] Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces*
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

namespace FourierMukai.BaseChange.FMCube

open FourierMukai.CategoricalPreliminaries

universe v u v₁ u₁

set_option linter.checkUnivs false in
/-- `PullPushData` (`D_qc(-)`, `L(-)^*`, `R(-)_*`, pseudofunctoriality, `L f^* ⊣ R f_*`) together
with the derived tensor product `⊗^L` on every `D_qc(X)` (as a bifunctor) and the monoidality
isomorphism of derived pullback `L f^*(A ⊗ B) ≅ L f^*A ⊗ L f^*B`, natural in `A` and `B`
(Stacks 07A4; for algebraic spaces the same statement on the small étale site). -/
structure TensorPullPushData (S : Type u) [Category.{v} S] extends
    PullPushData.{v, u, v₁, u₁} S where
  /-- The derived tensor product on `obj X`, curried: `(tensor X).obj A).obj B = A ⊗ B`. -/
  tensor (X : S) : obj X ⥤ obj X ⥤ obj X
  /-- Monoidality of derived pullback: `L f^*(A ⊗ B) ≅ L f^*A ⊗ L f^*B`, natural in `A`, `B`. -/
  pullTensor {X Y : S} (f : X ⟶ Y) :
    tensor Y ⋙ (whiskeringRight _ _ _).obj (pull f) ≅
      pull f ⋙ tensor X ⋙ (whiskeringLeft _ _ _).obj (pull f)

end FourierMukai.BaseChange.FMCube
