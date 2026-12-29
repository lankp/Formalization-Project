/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModulePushforwardIdentity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondenceComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import Mathlib.CategoryTheory.Adjunction.CompositionIso

/-!
# The direct and inverse image of modules along an identity, unconditionally

Stacks 03LU attaches to a morphism `f : X ⟶ Y` of algebraic spaces the adjoint pair `(f^*, f_*)`
on `𝒪`-modules.  For `f` an identity both members are identity functors, and this file proves it.

The direct image is characterized chartwise: `f_*` is the functor carrying a canonical linear map
of sections along `f` out of every module, universally.  Along `𝟙 X` a chart diagram is a pair of
étale charts of `X` with a morphism between them, a linear map of sections along `𝟙 X` out of a
module is the same thing as a morphism of modules into it, and the identity functor therefore
satisfies the characterization.  The direct image along `𝟙 X` is then the identity functor by
uniqueness of a functor with that property, and the inverse image along `𝟙 X` is the identity
functor by uniqueness of a left adjoint.

## Implementation notes

A `AlgebraicGeometry.Space.ChartDiagram` over `𝟙 X` carries two étale charts `U`, `V` of `X` and
a morphism `g` of the underlying objects of the site with `U.hom = yoneda.map g ≫ V.hom`; that is
exactly a morphism `U ⟶ V` of étale charts, which is
`AlgebraicGeometry.Space.chartMapOfIdChartDiagram` below.  Reading a morphism of modules on that
morphism of charts is the bijection with linear maps of sections, and the diagram at a single
chart `U`, with `g` the identity, is the inverse construction.

The identity functor is compared with `AlgebraicGeometry.Space.modulePushforward (𝟙 X)` through
`AlgebraicGeometry.Space.ModulePushforwardPresentation.natIso`, so the comparison is the one
matching the two counits and no choice is made.

`AlgebraicGeometry.Space.modulePullbackIdentityIso` is `(𝟙 X)_* ≅ 𝟭` read through uniqueness of a
left adjoint, `CategoryTheory.Adjunction.leftAdjointIdIso`, exactly as the conditional
`AlgebraicGeometry.Space.ModulePushforwardCoherence.modulePullbackIdIso` reads the corresponding
hypothesis; with the hypothesis now a theorem the two agree and this one takes no input.

No tag is placed: the identity law is part of Stacks 03LU, which is already carried by
`AlgebraicGeometry.Space.modulePushforward` and `AlgebraicGeometry.Space.modulePullback` and by
the chartwise universal property, and what is added here is the value of that law at an identity.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03G3](https://stacks.math.columbia.edu/tag/03G3)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-! ### Chart diagrams over an identity -/

/-- The chart diagram over `𝟙 X` at a single étale chart of `X`, with the identity as its
vertical morphism. -/
def idChartDiagram (U : SmallEtale B S hS X.1) :
    ChartDiagram B S hS X.1 X.1 (𝟙 X.1) :=
  ⟨U, U, 𝟙 _, by simp⟩

/-- The coefficient map of the chart diagram at a single chart is the identity: its vertical
morphism is the identity, and pullback of regular functions along it is the identity. -/
theorem chartDiagramPullback_idChartDiagram (U : SmallEtale B S hS X.1) :
    chartDiagramPullback B S hS (𝟙 X) (idChartDiagram B S hS X U) = 𝟙 _ := by
  have h : ((BigFppfOver.toScheme B S hS).map (idChartDiagram B S hS X U).g).op = 𝟙 _ := by
    simp [idChartDiagram]
  refine Eq.trans (congrArg
    (fun k => (forget₂ CommRingCat.{u} RingCat.{u}).map (Scheme.Γ.map k)) h) ?_
  refine Eq.trans (congrArg (fun k => (forget₂ CommRingCat.{u} RingCat.{u}).map k)
    (Scheme.Γ.map_id _)) ?_
  exact (forget₂ CommRingCat.{u} RingCat.{u}).map_id _

/-- `AlgebraicGeometry.Space.chartDiagramPullback_idChartDiagram` on a section. -/
theorem chartDiagramPullback_idChartDiagram_apply (U : SmallEtale B S hS X.1)
    (r : ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS X.1 X.2).O)).obj.obj (op U)) :
    chartDiagramPullback B S hS (𝟙 X) (idChartDiagram B S hS X U) r = r := by
  rw [chartDiagramPullback_idChartDiagram]
  rfl

variable {X}

/-! ### Linear maps of sections along an identity -/

/-- The morphism of `𝒪_X`-modules attached to a linear map of sections along `𝟙 X`: evaluate it
on the chart diagram at each chart with the identity as its vertical morphism. -/
def moduleHomOfModuleFMapId {F G : Modules.{u, u} B S hS X.1 X.2}
    (a : ModuleFMap B S hS (𝟙 X) F G) : G ⟶ F where
  val :=
    { app U := ModuleCat.ofHom
        { toFun := a.app (idChartDiagram B S hS X U.unop)
          map_add' s t := a.map_add (idChartDiagram B S hS X U.unop) s t
          map_smul' r s :=
            (a.map_smul (idChartDiagram B S hS X U.unop) r s).trans
              (congrArg (fun t => t • a.app (idChartDiagram B S hS X U.unop) s)
                (chartDiagramPullback_idChartDiagram_apply B S hS X U.unop r)) }
      naturality {U V} i := by
        refine ModuleCat.hom_ext (LinearMap.ext fun s => ?_)
        exact a.naturality (idChartDiagram B S hS X U.unop)
          (idChartDiagram B S hS X V.unop) i.unop i.unop (by simp [idChartDiagram]) s }

/-- `AlgebraicGeometry.Space.moduleHomOfModuleFMapId` on a section: the linear map evaluated on
the identity-vertical diagram at the chart. -/
@[simp]
theorem moduleHomOfModuleFMapId_app {F G : Modules.{u, u} B S hS X.1 X.2}
    (a : ModuleFMap B S hS (𝟙 X) F G) (U : (SmallEtale B S hS X.1)ᵒᵖ) (s : G.val.obj U) :
    (moduleHomOfModuleFMapId B S hS a).val.app U s = a.app (idChartDiagram B S hS X U.unop) s :=
  rfl

end AlgebraicGeometry.Space

end
