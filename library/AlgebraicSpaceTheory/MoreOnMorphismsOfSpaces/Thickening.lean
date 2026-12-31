/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Thickenings.lean, Thickenings/BaseChange.lean,
Thickenings/OpenSubspaces.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ZeroScheme
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ImmersionPointEmbedding
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Thickenings of algebraic spaces

An algebraic space is a thickening of a closed subspace that has all its points.

## Main definitions

* `IsThickening`: thickenings.

## Main results

* `isThickening_preimage`: base change.
* `isHomeomorph_pointsMap_ι_of_isThickening`: a thickening does not change the topological space.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 05ZK, 09ZX
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- An algebraic space `X` over `S` is a *thickening* of a closed subspace `G` if every point of `X`
lies in `G`. -/
@[stacks 05ZK "part (1): thickening"]
abbrev IsThickening (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) (G : Subfunctor X.1) : Prop :=
  IsClosedSubspace B S hS G ∧
    Function.Surjective (pointsMap B S hS G.toFunctor G.ι)

add_to_stacks 05ZK "parts (5) and (6): morphisms of thickenings, also over a base"
  CategoryTheory.Arrow.Hom

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `Y'` be a thickening of `Y`.  Then `X'` is a thickening of the inverse image of `Y` under a
morphism `X' ⟶ Y'`. -/
@[stacks 09ZX "base change of a thickening"]
theorem isThickening_preimage {Y' X' : AlgebraicSpaces B S hS} (Y : Subfunctor Y'.1)
    (f : X' ⟶ Y') (hY : IsThickening B S hS Y' Y) :
    IsThickening B S hS X' (Y.preimage f.hom) := by
  have hZ := isClosedSubspace_preimage B S hS f.hom Y Y'.property X'.property hY.1
  let Y₀ : AlgebraicSpaces B S hS := ⟨Y.toFunctor, hY.1.1⟩
  let X₀ : AlgebraicSpaces B S hS := ⟨(Y.preimage f.hom).toFunctor, hZ.1⟩
  have sq : IsPullback (ObjectProperty.homMk (Y.fromPreimage f.hom) : X₀ ⟶ Y₀)
      (ObjectProperty.homMk (Y.preimage f.hom).ι) (ObjectProperty.homMk Y.ι) f :=
    IsPullback.of_map_of_faithful (ObjectProperty.ι _) (Subfunctor.isPullback_preimage f.hom Y)
  exact ⟨hZ, isSurjective_of_isPullback B S hS sq hY.2⟩

add_to_stacks 09ZX "cartesian square" CategoryTheory.Subfunctor.isPullback_preimage

attribute [local instance] pointTopology

/-- The inclusion of `G` in a thickening is a homeomorphism on points. -/
theorem isHomeomorph_pointsMap_ι_of_isThickening {X : AlgebraicSpaces B S hS} {G : Subfunctor X.1}
    (hG : IsThickening B S hS X G) : IsHomeomorph (pointsMap B S hS G.toFunctor G.ι) :=
  isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨isEmbedding_pointsMap_of_isImmersion B S hS X.2 G.ι
      (isImmersion_of_isClosedImmersion B S hS hG.1.2), hG.2⟩

/-- An algebraic space is a closed subspace of itself. -/
theorem isClosedSubspace_top (X : AlgebraicSpaces B S hS) :
    IsClosedSubspace B S hS (⊤ : Subfunctor X.1) := by
  simpa using isClosedSubspace_sInf B S hS X.2 (∅ : Set (Subfunctor X.1)) fun _ h ↦ h.elim

end AlgebraicGeometry.Space
