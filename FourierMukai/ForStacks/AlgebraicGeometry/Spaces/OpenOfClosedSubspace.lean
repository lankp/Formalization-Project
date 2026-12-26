/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.CategoryTheory.Subfunctor.Pullback
public import StacksFrontier.AlgebraicGeometry.Spaces.ZariskiMainTheoremFinitePresentation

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

attribute [local instance] pointTopology

/-- **Open subspaces of a closed subspace**: let `i : W ⟶ Q` be a closed immersion of algebraic
spaces and `r : U ⟶ W` an open immersion with `U` quasi-compact.  Then `U = W ×_Q V` for an open
immersion `s : V ⟶ Q` with `V` quasi-compact. -/
theorem exists_isPullback_isOpenImmersion_of_isClosedImmersion {U W Q : AlgebraicSpaces B S hS}
    {r : U ⟶ W} {i : W ⟶ Q} (hr : IsOpenImmersion B S hS r.hom)
    (hi : IsClosedImmersion B S hS i.hom) (hU : IsQuasiCompactSpace B S hS U.1) :
    ∃ (V : AlgebraicSpaces B S hS) (i' : U ⟶ V) (s : V ⟶ Q), IsPullback r i' i s ∧
      IsOpenImmersion B S hS s.hom ∧ IsQuasiCompactSpace B S hS V.1 := by
  have := (isQuasiCompactSpace_iff_compactSpace_points B S hS _ U.2).1 hU
  obtain ⟨T, hTo, hTc, hT⟩ := exists_isOpen_isCompact_preimage_eq_of_isClosedEmbedding
    (isClosedEmbedding_pointsMap_of_isClosedImmersion B S hS Q.2 hi)
    (hasBasis_nhds_isOpen_isCompact B S hS _ Q.2)
    (isOpen_range_pointsMap_of_isOpenImmersion B S hS r.hom hr)
    (isCompact_range (continuous_pointsMap B S hS r.hom))
  let G := openSubspaceOfPoints B S hS Q.1 T
  have hG : IsOpenSubspace B S hS G := isOpenSubspace_openSubspaceOfPoints B S hS Q.2 T hTo
  have hGr : Subfunctor.range r.hom = G.preimage i.hom := by
    rw [preimage_openSubspaceOfPoints, hT,
      range_eq_openSubspaceOfPoints_of_isOpenImmersion_of_isAlgebraicSpace B S hS U.2 hr]
  have := mono_of_isOpenImmersion B S hS r.hom hr
  obtain ⟨i', hi'⟩ := Subfunctor.isPullback_of_range_eq_preimage hGr
  let V : AlgebraicSpaces B S hS := ⟨G.toFunctor, hG.1⟩
  refine ⟨V, ObjectProperty.homMk i', ObjectProperty.homMk G.ι,
    IsPullback.of_map (ObjectProperty.ι _) (ObjectProperty.hom_ext _ hi'.w) hi', hG.2,
    isQuasiCompactSpace_of_isCompact_range B S hS Q.2 hG ?_⟩
  rwa [range_pointsMap_ι_of_eq_openSubspaceOfPoints rfl]

end AlgebraicGeometry.Space
