/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/LocalOnSource/Precomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Precomposition and properties that are local on the source

A property of morphisms of schemes that is local on the source for the coverings by morphisms in a
class `M` is kept by precomposition with morphisms in `M`.

## Main results

* `AlgebraicGeometry.precomp_of_precoverage`: the statement for a class `M`.
* `AlgebraicGeometry.precomp_of_etale`: the statement for étale morphisms.

## References

* [Stacks Project, Tag 04QV](https://stacks.math.columbia.edu/tag/04QV)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The covering of `X` by `a : X' ⟶ X` and the identity of `X`, for a class `M` with both. -/
private def pairCover {M : MorphismProperty Scheme.{u}} {X' X : Scheme.{u}}
    (a : X' ⟶ X) (ha : M a) (hi : M (𝟙 X)) : X.Cover (Scheme.precoverage M) :=
  Scheme.Cover.mkOfCovers (Sum Unit Unit)
    (fun i ↦ match i with | .inl _ => X' | .inr _ => X)
    (fun i ↦ match i with | .inl _ => a | .inr _ => 𝟙 X)
    (fun x ↦ ⟨.inr (), x, rfl⟩)
    (by rintro (⟨⟩ | ⟨⟩) <;> assumption)

/-- Let `M` be a class of morphisms and `P` a property that is local on the source for coverings by
morphisms in `M`. If `a` and the identity of its target are in `M` and `f` has `P`, then `a ≫ f` has
`P`. -/
theorem precomp_of_precoverage (M P : MorphismProperty Scheme.{u})
    (hP : P.IsLocalAtSource (Scheme.precoverage M)) {X' X Y : Scheme.{u}}
    (a : X' ⟶ X) (f : X ⟶ Y) (ha : M a) (hi : M (𝟙 X)) (hf : P f) :
    P (a ≫ f) :=
  hP.comp (pairCover a ha hi).mem₀ a (Presieve.ofArrows.mk (Sum.inl ())) hf

/-- A property that is étale local on the source is kept by precomposition with an étale
morphism. -/
@[stacks 04QV "étale case"]
theorem precomp_of_etale (P : MorphismProperty Scheme.{u})
    [P.IsLocalAtSource Scheme.etalePrecoverage]
    {X' X Y : Scheme.{u}} (a : X' ⟶ X) (f : X ⟶ Y)
    (ha : Etale a) (hf : P f) : P (a ≫ f) :=
  precomp_of_precoverage _ P ‹P.IsLocalAtSource Scheme.etalePrecoverage› a f ha
    inferInstance hf

end AlgebraicGeometry
