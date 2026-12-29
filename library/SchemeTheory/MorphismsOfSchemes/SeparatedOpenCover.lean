/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Separatedness on an open cover of the source

A morphism of schemes $f : X → S$ is separated if $X$ has an open cover by $U_i → X$ such that the
morphisms $U_i ×_X U_j → U_i ×_S U_j$ are closed immersions.

## Main results

* `AlgebraicGeometry.IsSeparated.of_isClosedImmersion_mapDesc`

## Tags

separated, open cover, diagonal
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w u

namespace AlgebraicGeometry

/-- A morphism `f : X ⟶ S` of schemes is separated if `X` has an open cover by $U_i → X$ such that
the morphisms $U_i ×_X U_j → U_i ×_S U_j$ are closed immersions. -/
theorem IsSeparated.of_isClosedImmersion_mapDesc {X S : Scheme.{u}} (f : X ⟶ S)
    (𝒰 : Scheme.OpenCover.{w} X)
    (h : ∀ i j, IsClosedImmersion (pullback.mapDesc (𝒰.f i) (𝒰.f j) f)) : IsSeparated f := by
  refine ⟨IsZariskiLocalAtTarget.of_openCover
    (Scheme.Pullback.openCoverOfLeftRight 𝒰 𝒰 f f) fun ⟨i, j⟩ ↦ ?_⟩
  have H := pullback_map_diagonal_isPullback (𝒰.f i) (𝒰.f j) f
  refine (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
    H.isoPullback.hom _).1 ?_
  convert! h i j using 1
  exact H.isoPullback_hom_snd

end AlgebraicGeometry
