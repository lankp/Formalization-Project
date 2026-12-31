/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/RelocalizationMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Base change of slices

## Main definitions

* `CategoryTheory.Over.postPullbackIso`: a functor `F` that preserves fibre products commutes with
  the base change of slices.
* `CategoryTheory.Over.pullbackCongr`: the base changes along equal morphisms are isomorphic.

## References

* [Stacks Project, Tag 04IN](https://stacks.math.columbia.edu/tag/04IN)
-/

@[expose] public section

namespace CategoryTheory

open Limits

universe v v' u u'

variable {E : Type u} [Category.{v} E] {D : Type u'} [Category.{v'} D]

/-- If `F` preserves fibre products, then base change along `g` followed by `F` is `F` followed by
base change along `F(g)`. -/
noncomputable def Over.postPullbackIso (F : E ⥤ D) [HasPullbacks E] [HasPullbacks D]
    [PreservesLimitsOfShape WalkingCospan F] {X Y : E} (g : X ⟶ Y) :
    Over.pullback g ⋙ Over.post F ≅ Over.post F ⋙ Over.pullback (F.map g) :=
  NatIso.ofComponents
    (fun T ↦ Over.isoMk (PreservesPullback.iso F T.hom g)
      (by dsimp [Over.post]; simp [pullbackComparison_comp_snd]))
    (fun {T T'} _ ↦ Over.OverMorphism.ext (by
      dsimp [Over.post]
      apply pullback.hom_ext <;> simp [pullbackComparison_comp_snd]))

/-- The base changes along equal morphisms are isomorphic. -/
noncomputable def Over.pullbackCongr [HasPullbacks E] {X Y : E} {g g' : X ⟶ Y} (h : g = g') :
    Over.pullback g ≅ Over.pullback g' :=
  Adjunction.rightAdjointUniq (congrArg Over.map h ▸ Over.mapPullbackAdj g)
    (Over.mapPullbackAdj g')

end CategoryTheory
