/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartModulePullbackSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCompIsoAssoc
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartModuleGlueing

/-!
# Restriction to charts and pullback of modules

Let $a : X → Z$ be a morphism of algebraic spaces, $V$ an étale chart of $Z$, $W$ an étale chart of
$X$ and $g : W → V$ a morphism over $a$. For each $𝒪_Z$-module $G$, the pullback of $G|_V$ along $g$
is $(a^*G)|_W$.

## Main definitions

* `AlgebraicGeometry.Space.modulePullbackCommSquareIso`: the two composites of pullbacks of modules
  around a commutative square are isomorphic.
* `AlgebraicGeometry.Space.chartSpaceMapOver`: the morphism of represented algebraic spaces given by
  a morphism between the objects of two charts.
* `AlgebraicGeometry.Space.chartModuleRestrictionBaseChangeIso`: the isomorphism above, natural in
  the module.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LX](https://stacks.math.columbia.edu/tag/03LX)
* [Stacks Project, Tag 03LY](https://stacks.math.columbia.edu/tag/03LY)
* [Stacks Project, Tag 03M0](https://stacks.math.columbia.edu/tag/03M0)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Pullback of modules around a commutative square -/

/-- For a commutative square `γ ≫ cZ = cX ≫ a` of morphisms of algebraic spaces, the pullback of
modules along `cZ` and then along `γ` is isomorphic to the pullback along `a` and then along `cX`.
-/
def modulePullbackCommSquareIso {X' X Z' Z : AlgebraicSpaces B S hS} {γ : X' ⟶ Z'}
    {cZ : Z' ⟶ Z} {cX : X' ⟶ X} {a : X ⟶ Z} (hsq : γ ≫ cZ = cX ≫ a) :
    modulePullback B S hS cZ ⋙ modulePullback B S hS γ ≅
      modulePullback B S hS a ⋙ modulePullback B S hS cX :=
  modulePullbackCompIso B S hS γ cZ ≪≫
    eqToIso (congrArg (fun k ↦ modulePullback B S hS k) hsq) ≪≫
      (modulePullbackCompIso B S hS cX a).symm

/-! ### Squares of étale charts over a morphism of algebraic spaces -/

variable {X Z : AlgebraicSpaces B S hS}

/-- The morphism of represented algebraic spaces given by a morphism from the object of an étale
chart of $X$ to the object of an étale chart of $Z$. -/
def chartSpaceMapOver {V : SmallEtale B S hS Z.obj} {W : SmallEtale B S hS X.obj}
    (g : W.obj.left ⟶ V.obj.left) :
    chartSpace B S hS X W ⟶ chartSpace B S hS Z V :=
  ObjectProperty.homMk (yoneda.map g)

/-- If a morphism between the objects of two étale charts lies over $a : X → Z$, so does the
morphism of algebraic spaces that it represents. -/
theorem chartSpaceMapOver_comp_chartToSpace (a : X ⟶ Z)
    {V : SmallEtale B S hS Z.obj} {W : SmallEtale B S hS X.obj}
    (g : W.obj.left ⟶ V.obj.left)
    (hg : yoneda.map g ≫ V.obj.hom = W.obj.hom ≫ a.hom) :
    chartSpaceMapOver B S hS g ≫ chartToSpace B S hS Z V =
      chartToSpace B S hS X W ≫ a :=
  ObjectProperty.hom_ext _ hg

/-- For $a : X → Z$ and a morphism $g : W → V$ over $a$ from an étale chart of $X$ to an étale chart
of $Z$, the pullback along $g$ of the restriction of an $𝒪_Z$-module to $V$ is the restriction to
$W$ of its pullback along $a$. -/
def chartModuleRestrictionBaseChangeIso (a : X ⟶ Z)
    {V : SmallEtale B S hS Z.obj} {W : SmallEtale B S hS X.obj}
    (g : W.obj.left ⟶ V.obj.left)
    (hg : yoneda.map g ≫ V.obj.hom = W.obj.hom ≫ a.hom) :
    chartModuleRestriction B S hS Z V ⋙
        modulePullback B S hS (chartSpaceMapOver B S hS g) ≅
      modulePullback B S hS a ⋙ chartModuleRestriction B S hS X W :=
  modulePullbackCommSquareIso B S hS
    (chartSpaceMapOver_comp_chartToSpace B S hS a g hg)

/-- The isomorphism `AlgebraicGeometry.Space.chartModuleRestrictionBaseChangeIso` at a single
module. -/
def chartModuleRestrictionBaseChange :
    ∀ {X Z : AlgebraicSpaces B S hS} (a : X ⟶ Z)
      (G : Modules.{u, u} B S hS Z.obj Z.property)
      (V : SmallEtale B S hS Z.obj) (W : SmallEtale B S hS X.obj)
      (g : W.obj.left ⟶ V.obj.left),
      yoneda.map g ≫ V.obj.hom = W.obj.hom ≫ a.hom →
      ((modulePullback B S hS (chartSpaceMapOver B S hS g)).obj
          ((chartModuleRestriction B S hS Z V).obj G) ≅
        (chartModuleRestriction B S hS X W).obj ((modulePullback B S hS a).obj G)) :=
  fun a G _ _ g hg ↦ (chartModuleRestrictionBaseChangeIso B S hS a g hg).app G

end AlgebraicGeometry.Space

end
