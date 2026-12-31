/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/CompositeFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber

/-!
# The fibre of a composition

For `i : A ⟶ B` and `g : B ⟶ S`, the fibre of `i ≫ g` over a point of `S` is the base change of `i`
along the inclusion of the fibre of `g`.

## Main definitions

* `AlgebraicGeometry.fiberMapOfSourceHom`: the morphism from the fibre of `i ≫ g` to that of `g`.

## Main results

* `AlgebraicGeometry.fiberMapOfSourceHom_isPullback`: it is the base change of `i`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The morphism from the fibre of `i ≫ g` to the fibre of `g` induced by `i`. -/
def fiberMapOfSourceHom {A B S : Scheme.{u}} (i : A ⟶ B) (g : B ⟶ S) (s : S) :
    (i ≫ g).fiber s ⟶ g.fiber s := by
  refine pullback.lift (pullback.fst (i ≫ g) (S.fromSpecResidueField s) ≫ i)
    (pullback.snd (i ≫ g) (S.fromSpecResidueField s)) ?_
  change pullback.fst (i ≫ g) (S.fromSpecResidueField s) ≫ (i ≫ g) = _
  exact pullback.condition

/-- The morphism `fiberMapOfSourceHom i g s` commutes with `i` and the inclusions of the fibres. -/
theorem fiberMapOfSourceHom_fiberι {A B S : Scheme.{u}} (i : A ⟶ B) (g : B ⟶ S) (s : S) :
    fiberMapOfSourceHom i g s ≫ g.fiberι s = (i ≫ g).fiberι s ≫ i :=
  pullback.lift_fst _ _ _

/-- The morphism `fiberMapOfSourceHom i g s` is a morphism over the residue field of `s`. -/
theorem fiberMapOfSourceHom_fiberToSpecResidueField {A B S : Scheme.{u}} (i : A ⟶ B) (g : B ⟶ S)
    (s : S) : fiberMapOfSourceHom i g s ≫ g.fiberToSpecResidueField s =
      (i ≫ g).fiberToSpecResidueField s :=
  pullback.lift_snd _ _ _

/-- The morphism `fiberMapOfSourceHom i g s` is the base change of `i` along the inclusion of the
fibre of `g`. -/
theorem fiberMapOfSourceHom_isPullback {A B S : Scheme.{u}} (i : A ⟶ B) (g : B ⟶ S) (s : S) :
    IsPullback (fiberMapOfSourceHom i g s) ((i ≫ g).fiberι s) (g.fiberι s) i := by
  refine .of_right ?_ (fiberMapOfSourceHom_fiberι i g s)
    (show IsPullback (g.fiberToSpecResidueField s) (g.fiberι s) _ g from
      (IsPullback.of_hasPullback g _).flip)
  rw [fiberMapOfSourceHom_fiberToSpecResidueField]
  exact (IsPullback.of_hasPullback _ _).flip

end AlgebraicGeometry
