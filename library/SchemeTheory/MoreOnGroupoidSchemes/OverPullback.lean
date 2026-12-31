/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/More/OverPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Fibre products of schemes over a base

## Main results

* `AlgebraicGeometry.overFibreProduct_isPullback`: a fibre product in `Over S` is a fibre product of
  schemes. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A fibre product in `Over S` is a fibre product of schemes. -/
theorem overFibreProduct_isPullback {S : Scheme.{u}} {A B C : Over S}
    (f : A ⟶ C) (g : B ⟶ C) [HasPullback f g] :
    IsPullback (pullback.fst f g).left (pullback.snd f g).left f.left g.left := by
  simpa only [Over.forget_map] using (IsPullback.of_hasPullback f g).map (Over.forget S)

/-- If `f` has a property that is stable under base change, then so does the second projection of a
fibre product in `Over S`. -/
theorem overFibreProduct_snd {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] {S : Scheme.{u}} {A B C : Over S}
    (f : A ⟶ C) (g : B ⟶ C) [HasPullback f g] (hf : P f.left) :
    P (pullback.snd f g).left :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (overFibreProduct_isPullback f g) hf

/-- If `g` has a property that is stable under base change, then so does the first projection of a
fibre product in `Over S`. -/
theorem overFibreProduct_fst {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] {S : Scheme.{u}} {A B C : Over S}
    (f : A ⟶ C) (g : B ⟶ C) [HasPullback f g] (hg : P g.left) :
    P (pullback.fst f g).left :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (overFibreProduct_isPullback f g).flip hg

/-- If `f` and `g` in `Over S` have a property that is stable under composition, then so does `f ≫
g`. -/
theorem overFibreProduct_comp {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderComposition] {S : Scheme.{u}} {X Y Z : Over S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : P f.left) (hg : P g.left) : P (f ≫ g).left := by
  rw [Over.comp_left]
  exact P.comp_mem f.left g.left hf hg

end AlgebraicGeometry
