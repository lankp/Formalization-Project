/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativelyPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.LimitsOfSchemes.Perfect.Limits
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint

/-!
# The relative descent situation

Let `S = lim S_i` be a limit of quasi-compact and quasi-separated schemes with affine transition
maps, and `X₀ ⟶ S₀` a flat morphism of finite presentation. The schemes `X_i = S_i ×_{S₀} X₀` form a
system with limit `X = S ×_{S₀} X₀` [Stacks, Tag 0DI6].

## Main definitions

* `AlgebraicGeometry.RelativeDescentSituation`: the data `(S_i)` and `X₀ ⟶ S₀`.
* `AlgebraicGeometry.RelativeDescentSituation.schemeAt`,
  `AlgebraicGeometry.RelativeDescentSituation.limitScheme`: the schemes `X_i` and `X`.
* `AlgebraicGeometry.RelativeDescentSituation.transition`,
  `AlgebraicGeometry.RelativeDescentSituation.projection`: the morphisms `X_j ⟶ X_i` and `X ⟶ X_i`.

## References

* [Stacks Project, Tag 0DI6](https://stacks.math.columbia.edu/tag/0DI6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe v u

namespace AlgebraicGeometry

/-- The relative descent situation: a directed limit of quasi-compact and quasi-separated schemes
with affine transition maps, and a flat morphism of finite presentation over one stage. -/
@[stacks 0DI6]
structure RelativeDescentSituation (I : Type v) [Preorder I] [IsDirected I (· ≤ ·)] where
  /-- The directed inverse system, its chosen limit, and its fixed index. -/
  descent : DescentSituation.{v, u} I
  /-- The scheme `X₀` over the fixed stage `S₀`. -/
  X₀ : Over (descent.system.obj (op descent.base))
  /-- The morphism `X₀ ⟶ S₀` is flat. -/
  flat : Flat X₀.hom
  /-- The morphism `X₀ ⟶ S₀` is of finite presentation. -/
  finitePresentation : FinitePresentation X₀.hom

namespace RelativeDescentSituation

variable {I : Type v} [Preorder I] [IsDirected I (· ≤ ·)]

/-- The indices `i ≥ 0`, where `0` is the fixed index. It is reducible, so that the instances of the
subtype apply. -/
abbrev LaterIndex (D : RelativeDescentSituation.{v, u} I) := {i : I // D.descent.base ≤ i}

/-- The transition morphism `S_i ⟶ S₀`. It is reducible, as the schemes defined from it are
pullbacks. -/
abbrev baseMap (D : RelativeDescentSituation.{v, u} I) (i : D.LaterIndex) :
    D.descent.system.obj (op i.1) ⟶ D.descent.system.obj (op D.descent.base) :=
  D.descent.system.map (homOfLE i.2).op

/-- The scheme `X_i = S_i ×_{S₀} X₀`. It is reducible, for the lemmas on pullbacks. -/
abbrev schemeAt (D : RelativeDescentSituation.{v, u} I) (i : D.LaterIndex) : Scheme.{u} :=
  pullback D.X₀.hom (D.baseMap i)

/-- The morphism `X_i ⟶ X₀`. It is reducible, for the instances of a base change. -/
abbrev toFixedStage (D : RelativeDescentSituation.{v, u} I) (i : D.LaterIndex) :
    D.schemeAt i ⟶ D.X₀.left :=
  pullback.fst D.X₀.hom (D.baseMap i)

/-- The scheme `X = S ×_{S₀} X₀`. It is reducible, for the lemmas on pullbacks. -/
abbrev limitScheme (D : RelativeDescentSituation.{v, u} I) : Scheme.{u} :=
  pullback D.X₀.hom (D.descent.limitCone.π.app (op D.descent.base))

/-- The morphism `X ⟶ X₀`. It is reducible, for the instances of a base change. -/
abbrev limitToFixedStage (D : RelativeDescentSituation.{v, u} I) :
    D.limitScheme ⟶ D.X₀.left :=
  pullback.fst D.X₀.hom (D.descent.limitCone.π.app (op D.descent.base))

/-- The transition morphism `X_j ⟶ X_i` for `i ≤ j`. -/
def transition (D : RelativeDescentSituation.{v, u} I) {i j : D.LaterIndex} (h : i.1 ≤ j.1) :
    D.schemeAt j ⟶ D.schemeAt i :=
  pullback.lift (pullback.fst D.X₀.hom (D.baseMap j))
    (pullback.snd D.X₀.hom (D.baseMap j) ≫ D.descent.system.map (homOfLE h).op)
    (by
      rw [Category.assoc, ← D.descent.system.map_comp,
        Subsingleton.elim ((homOfLE h).op ≫ (homOfLE i.2).op) (homOfLE j.2).op]
      exact pullback.condition)

/-- The projection `X ⟶ X_i`. -/
def projection (D : RelativeDescentSituation.{v, u} I) (i : D.LaterIndex) :
    D.limitScheme ⟶ D.schemeAt i :=
  pullback.lift (pullback.fst D.X₀.hom (D.descent.limitCone.π.app (op D.descent.base)))
    (pullback.snd D.X₀.hom (D.descent.limitCone.π.app (op D.descent.base)) ≫
      D.descent.limitCone.π.app (op i.1))
    (by
      rw [Category.assoc, D.descent.limitCone.w (homOfLE i.2).op]; exact pullback.condition)

end RelativeDescentSituation

end AlgebraicGeometry
