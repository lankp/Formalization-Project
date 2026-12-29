/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatModuleEtaleChartTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModulePointChartIndependence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionBaseChange
public import SchemeTheory.MorphismsOfSchemes.Flat.IsoTransport

/-!
# Flatness over a scheme target, read on an étale scheme chart of the source

Let `X` be an algebraic space over a scheme `S` of a big fppf site, let `f : X ⟶ h_V` be a
morphism of algebraic spaces into a *represented* one, and let `a : h_U ⟶ X` be an étale scheme
chart of `X` which factors `f` through a morphism `α : U ⟶ V` of the big fppf site.  This file
transports `AlgebraicGeometry.Space.IsFlatOverAtPoint`, the condition of Stacks 05VV at a point,
from the point of `|X|` cut out by a point `u` of the chart scheme to the Zariski condition
`AlgebraicGeometry.IsFlatOverAt` of Stacks 08KT part (1) for the represented module comparison of
the chart pullback of `F`, over the morphism of representing schemes of `α`, at `u`.

## Implementation notes

The chart `a` and the factorisation `α` make a commuting square of étale scheme charts of `f`,
`AlgebraicGeometry.Space.etaleChartDiagramOfFactorization`, whose source chart is `a` and whose
target chart is the identity chart of `V`.  The chart independence of Stacks 05VU, in the form
`AlgebraicGeometry.Space.isFlatOverAtPoint_iff_isFlatOverAtOnChartDiagram`, reads the condition
at the point of `|X|` cut out by `u` as flatness of the restriction `F|_a` over `V` at `u`; the
point of `|X|` is literally the one named in the statement, since
`AlgebraicGeometry.Space.pointOfEtaleChart` is that image of `u` unfolded.

What then remains is to replace `F|_a` by the represented comparison of the chart pullback
`a^* F`.  That is the base change of the chart restriction,
`AlgebraicGeometry.Space.restrictToChartBaseChangeIso`, taken on the square whose source chart
is the identity chart of `U` and whose vertical morphism is `𝟙 U`; its left-hand side is the
Zariski inverse image along the identity, stripped by
`AlgebraicGeometry.Scheme.Modules.pullbackId`.  Flatness over the base at a point only depends
on the isomorphism class of the module, which is
`AlgebraicGeometry.isFlatOverAt_iff_of_moduleIso`, so the comparison carries the condition
across.

Quasi-coherence of `F` is used only through the base-change comparison, which is where Stacks
05VU needs it as well.  The module universe is that of the structure rings, which is where
`AlgebraicGeometry.Space.restrictToChart` lands in `AlgebraicGeometry.Scheme.Modules`.

Nothing here is tagged: Stacks 05VU is registered where the chart independence is proved, and
this is that statement read at one chart of a morphism with represented target.

## References

* [Stacks Project, Tag 05VU](https://stacks.math.columbia.edu/tag/05VU)
* [Stacks Project, Tag 05VV](https://stacks.math.columbia.edu/tag/05VV)
* [Stacks Project, Tag 08KT](https://stacks.math.columbia.edu/tag/08KT)
* [Stacks Project, Tag 03M0](https://stacks.math.columbia.edu/tag/03M0)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The chart diagram cut out by an étale chart and a factorization -/

/-- An étale morphism from a represented algebraic space, read as an object of the small étale
site of the target: the chart condition of `AlgebraicGeometry.Space.IsEtaleChart` is étaleness
of every represented base change, which is what `AlgebraicGeometry.Space.IsEtale` asks for. -/
def etaleChartOfIsEtale {X : AlgebraicSpaces B S hS} {U : BigFppfOver B S hS}
    (a : yoneda.obj U ⟶ X.1) (ha : IsEtale B S hS a) : SmallEtale B S hS X.1 :=
  ⟨CostructuredArrow.mk a, (isEtale_iff_presheaf_of_yoneda B S hS a).1 ha⟩

/-! ### The transport -/

/-- The Zariski inverse image of a sheaf of modules along the image of an identity morphism of
the big fppf site is the sheaf itself. -/
def pullbackToSchemeMapIdIso (U : BigFppfOver B S hS)
    (M : ((BigFppfOver.toScheme B S hS).obj U).Modules) :
    (Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map (𝟙 U))).obj M ≅ M :=
  eqToIso (congrArg (fun φ => (Scheme.Modules.pullback φ).obj M)
      ((BigFppfOver.toScheme B S hS).map_id U)) ≪≫
    (Scheme.Modules.pullbackId ((BigFppfOver.toScheme B S hS).obj U)).app M

/-- The restriction of `F` to an étale scheme chart `a` of `X` is isomorphic to the represented
comparison of the pullback of `F` along `a`.

This is `AlgebraicGeometry.Space.restrictToChartBaseChangeIso` on the square joining the
identity chart of `U` to the chart `a` by the identity of `U`, whose Zariski inverse image is
stripped by `AlgebraicGeometry.Space.pullbackToSchemeMapIdIso`. -/
def restrictToChartIsoRepresentedZariskiRestrictionPullback {X : AlgebraicSpaces B S hS}
    {U : BigFppfOver B S hS} (a : yoneda.obj U ⟶ X.1) (ha : IsEtale B S hS a)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite) :
    restrictToChart B S hS X.2 F (etaleChartOfIsEtale B S hS a ha) ≅
      representedZariskiRestriction B S hS U (isAlgebraicSpace_yoneda B S hS U)
        ((modulePullback B S hS
          (ObjectProperty.homMk a : schemeSpace U ⟶ X)).obj F) :=
  (pullbackToSchemeMapIdIso B S hS U
      (restrictToChart B S hS X.2 F (etaleChartOfIsEtale B S hS a ha))).symm ≪≫
    restrictToChartBaseChangeIso B S hS (X := schemeSpace U) (Z := X)
      (ObjectProperty.homMk a) F hF (etaleChartOfIsEtale B S hS a ha)
      (selfChart B S hS U) (𝟙 U)
      (congrArg (fun φ : yoneda.obj U ⟶ yoneda.obj U => φ ≫ a) (yoneda.map_id U))

end AlgebraicGeometry.Space

end
