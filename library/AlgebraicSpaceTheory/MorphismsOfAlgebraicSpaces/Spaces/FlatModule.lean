/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom

/-!
# Flatness of a module over the target of a morphism of algebraic spaces

Let `f : X ⟶ Y` be a morphism of algebraic spaces and `F` an `𝒪_X`-module. Flatness of `F` over `Y`
is defined on the commutative squares of étale charts of `f`.

## Main definitions

* `AlgebraicGeometry.Space.IsFlatOver`: **Stacks 05VV**, `F` is flat over `Y`.
* `AlgebraicGeometry.Space.IsFlatOverAtPoint`: **Stacks 05VV**, `F` is flat over `Y` at a point of
  `|X|`.

## References

* [Stacks Project, Tag 05VV](https://stacks.math.columbia.edu/tag/05VV)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

/-- For a commutative square of étale charts `U ⟶ V` of `f`, the restriction of `F` to `U` is flat
over `V`. -/
noncomputable abbrev IsFlatOverOnChartDiagram (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) {f : X ⟶ Y}
    (F : Modules.{u, u} B S hS X hX) (d : ChartDiagram B S hS X Y f) : Prop :=
  AlgebraicGeometry.IsFlatOver
    (LocallyRingedSpace.forgetToSheafedSpace.map
      ((BigFppfOver.toScheme B S hS).map d.g).toLRSHom)
    (restrictToChart B S hS hX F d.U)

/-- **Stacks 05VV.** An `𝒪_X`-module is *flat over* `Y` along `f : X ⟶ Y` if for every commutative
square of étale charts `U ⟶ V` of `f`, its restriction to `U` is flat over `V`. -/
@[stacks 05VV "flatness over the target"]
noncomputable abbrev IsFlatOver (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X) (f : X ⟶ Y)
    (F : Modules.{u, u} B S hS X hX) : Prop :=
  ∀ d : ChartDiagram B S hS X Y f, IsFlatOverOnChartDiagram B S hS hX F d

/-- **Stacks 05VV.** An `𝒪_X`-module is *flat over* `Y` *at* a point `x` of `|X|` if for some
commutative square of étale charts `U ⟶ V` of `f` and some point `u` of `U` over `x`, its
restriction to `U` is flat over `V` at `u`. -/
@[stacks 05VV "flatness over the target at a point of |X|"]
noncomputable def IsFlatOverAtPoint (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X) (f : X ⟶ Y)
    (F : Modules.{u, u} B S hS X hX) (x : points B S hS X) : Prop :=
  ∃ (d : ChartDiagram B S hS X Y f) (u : etaleChartScheme B S hS d.U),
    pointsMap B S hS (yoneda.obj d.U.obj.left) d.U.obj.hom
        ((pointsEquivScheme B S hS d.U.obj.left).symm u) = x ∧
      AlgebraicGeometry.IsFlatOverAt
        (LocallyRingedSpace.forgetToSheafedSpace.map
          ((BigFppfOver.toScheme B S hS).map d.g).toLRSHom)
        (restrictToChart B S hS hX F d.U) u

end AlgebraicGeometry.Space

end
