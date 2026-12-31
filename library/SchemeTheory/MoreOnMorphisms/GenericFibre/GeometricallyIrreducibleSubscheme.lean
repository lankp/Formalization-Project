/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/GeometricComponentCountConstant.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Geometric irreducibility of a closed subscheme

Let `i : Z ⟶ X` be a closed immersion and `p : X ⟶ S` a morphism. Whether `Z` is geometrically
irreducible over `S` depends only on the image of `i`.

## Main results

* `AlgebraicGeometry.geometricallyIrreducible_comp_iff`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {Z Z' X S : Scheme.{u}}

/-- A closed subscheme `i : Z ⟶ X` is geometrically irreducible over `S` if and only if the inverse
image of `Z` in `X ×_S Spec K` is irreducible for every morphism from the spectrum of a field `K`
to `S`. -/
theorem geometricallyIrreducible_comp_iff (i : Z ⟶ X) [IsClosedImmersion i] (p : X ⟶ S) :
    GeometricallyIrreducible (i ≫ p) ↔ ∀ (K : Type u) [Field K] (q : Spec (.of K) ⟶ S),
      IsIrreducible (pullback.fst p q ⁻¹' Set.range i) := by
  rw [GeometricallyIrreducible.eq_geometrically, geometrically_iff_of_isClosedUnderIsomorphisms]
  refine forall_congr' fun K ↦ forall_congr' fun _ ↦ forall_congr' fun q ↦ ?_
  let j := pullback.snd i (pullback.fst p q)
  rw [← (pullbackRightPullbackFstIso p q i).hom.homeomorph.irreducibleSpace_iff,
    ← Scheme.Pullback.range_snd, isIrreducible_iff_irreducibleSpace]
  exact j.isEmbedding.toHomeomorph.irreducibleSpace_iff

/-- Two closed subschemes with the same underlying closed subset are simultaneously geometrically
irreducible over `S`. -/
theorem geometricallyIrreducible_comp_congr (i : Z ⟶ X) (i' : Z' ⟶ X) [IsClosedImmersion i]
    [IsClosedImmersion i'] (h : Set.range i = Set.range i') (p : X ⟶ S) :
    GeometricallyIrreducible (i ≫ p) ↔ GeometricallyIrreducible (i' ≫ p) := by
  rw [geometricallyIrreducible_comp_iff, geometricallyIrreducible_comp_iff, h]

end AlgebraicGeometry
