/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.QuasiFiniteFactorization
public import Preliminaries.Categories.SubfunctorPullback

/-!
# Open subspaces of a closed subspace

A quasi-compact open subspace of a closed subspace `W` of an algebraic space `Q` is the intersection
of `W` with a quasi-compact open subspace of `Q`.

## Main results

* `AlgebraicGeometry.Space.exists_isPullback_isOpenImmersion_of_isClosedImmersion`.

## Tags

algebraic space, open subspace, closed immersion
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Open subspaces of a closed subspace**: let `i : W ⟶ Q` be a closed immersion of algebraic
spaces and `r : U ⟶ W` an open immersion with `U` quasi-compact.  Then `U = W ×_Q V` for an open
immersion `s : V ⟶ Q` with `V` quasi-compact. -/
theorem exists_isPullback_isOpenImmersion_of_isClosedImmersion {U W Q : AlgebraicSpaces B S hS}
    {r : U ⟶ W} {i : W ⟶ Q} (hr : IsOpenImmersion B S hS r.hom)
    (hi : IsClosedImmersion B S hS i.hom) (hU : IsQuasiCompactSpace B S hS U.1) :
    ∃ (V : AlgebraicSpaces B S hS) (i' : U ⟶ V) (s : V ⟶ Q), IsPullback r i' i s ∧
      IsOpenImmersion B S hS s.hom ∧ IsQuasiCompactSpace B S hS V.1 := by
  obtain ⟨G, hG, hGc, hGr⟩ := exists_isOpenSubspace_preimage_eq_range B S hS U.2 Q.2 hr hi hU
  have := mono_of_isOpenImmersion B S hS r.hom hr
  obtain ⟨i', hi'⟩ := Subfunctor.isPullback_of_range_eq_preimage hGr.symm
  exact ⟨⟨G.toFunctor, hG.1⟩, ObjectProperty.homMk i', ObjectProperty.homMk G.ι,
    IsPullback.of_map (ObjectProperty.ι _) (ObjectProperty.hom_ext _ hi'.w) hi', hG.2, hGc⟩

end AlgebraicGeometry.Space
