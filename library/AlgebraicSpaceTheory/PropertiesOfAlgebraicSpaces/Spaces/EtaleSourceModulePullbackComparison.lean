/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleSourceModulePullbackComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleTargetModulePullbackComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModuleUnitCompLaw
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeChartUnit

/-!
# The comparison of a pullback along a composite with an étale first factor

Let `pU : X' ⟶ X` be an **étale** morphism of algebraic spaces over a scheme `S` of a big fppf
site `B`, let `f : X ⟶ Y` be arbitrary and let `k = pU ≫ f`.  For an `𝒪_Y`-module `M` there is a
canonical morphism

`k^*M ⟶ (f^*M)|_{X'}`

of `𝒪_{X'}`-modules, the restriction on the right being
`AlgebraicGeometry.Space.etaleModulePullback`: its chartwise transpose is the chart component of
the unit of the Stacks 03D7 adjunction at `f`, read on the chart diagrams over `k` whose chart of
`X'` has been postcomposed with `pU`.  This is the **mixed** form of the compatibility of
Stacks 03LU with Stacks 03LW — one factor étale, the other arbitrary — and it is constructed here
with no reference to either comparison.

The use made of it is to **remove the square** from the blocker of the chart bijectivity of
Stacks 083K.  For a diagram `d` of affine étale charts over `f`, the chart-space square of `d`
has étale verticals `p_U : chartSpace X d.U ⟶ X` and `p_V : chartSpace Y d.V ⟶ Y`, and
`AlgebraicGeometry.Space.bijective_modulePullbackChartBaseChange_of_bijective_comparison` reduces
the bijectivity of the canonical base-change comparison at `(f, d)` to the bijectivity of one
component of the comparison
`AlgebraicGeometry.Space.modulePullbackEtaleSquareComparison` of that square.  This file factors
that comparison as

`Θ_square = Θ_target ≫ Θ_source`

with `Θ_target = AlgebraicGeometry.Space.modulePullbackEtaleTargetComparison`, which is an
**isomorphism** (`AlgebraicGeometry.Space.isIso_modulePullbackEtaleTargetComparison`), and
`Θ_source` the mixed comparison of this file.  So what the chart bijectivity of Stacks 083K needs
is exactly that the mixed comparison be bijective on the sections over one chart; the square, its
upper-left morphism and the relative representability of its right vertical are all discharged.

## Main definitions

* `AlgebraicGeometry.Space.ChartDiagram.postcompSource`: a chart diagram over `k`, with its chart
  of `X'` postcomposed with the étale `pU`, is a chart diagram over `f`.
* `AlgebraicGeometry.Space.modulePullbackEtaleSourceFMap`: the chart sections of `f`, read as a
  linear map of sections along `k`.
* `AlgebraicGeometry.Space.modulePullbackEtaleSourceComparison`: **the mixed comparison**
  `k^*M ⟶ (f^*M)|_{X'}`.

## Main results

* `AlgebraicGeometry.Space.modulePullbackEtaleSourceComparison_chartSection`: **the defining
  property** — the comparison carries the chart section of `k` at a diagram `e` to the chart
  section of `f` at the diagram with the chart of `X'` postcomposed with `pU`.
* `AlgebraicGeometry.Space.modulePullbackEtaleSquareComparison_eq`: **the factorization.**  The
  comparison of a commuting square with étale verticals is the comparison of its étale target
  followed by the mixed comparison of its étale source.
* `AlgebraicGeometry.Space.bijective_modulePullbackEtaleSquareComparison_val_app_iff`: so the two
  are bijective on the same sections.
* `AlgebraicGeometry.Space.bijective_modulePullbackChartBaseChange_of_bijective_etaleSource`:
  **the chart bijectivity of Stacks 083K, reduced to the mixed comparison alone.**

## What is not proved

**That the mixed comparison is an isomorphism.**  All three bijections that would compose to the
statement are already in the development:

* `AlgebraicGeometry.Space.modulePullbackFMapEquiv` at `k`, identifying `k^*M ⟶ N` with
  `AlgebraicGeometry.Space.ModuleFMap` along `k` from `N` to `M`;
* the hom-set bijection of the adjunction between étale restriction along `pU` and the direct
  image, identifying `(f^*M)|_{X'} ⟶ N` with `f^*M ⟶ p_{U*}N`, and
  `AlgebraicGeometry.Space.modulePullbackFMapEquiv` at `f` again, identifying that with a linear
  map of sections along `f` from `p_{U*}N` to `M`;
* `AlgebraicGeometry.Space.modulePushforwardCounitCompEquiv`, which is exactly the bijection
  between those two kinds of linear map of sections.

What was missing is that the composite of the three *is* composition with the mixed comparison,
and that is one statement: the **chart formula** for
`AlgebraicGeometry.Space.ModuleFMap.comp`, i.e. that composition with the counit of the direct
image along `pU` sends a linear map of sections along `f` to the one along `k` whose value at `e`
is the counit at the identity-vertical diagram applied to the value at
`AlgebraicGeometry.Space.ChartDiagram.postcompSource`.  **It is now proved**, and so is the
conclusion: `AlgebraicGeometry.Space.ModuleFMap.compOfIso_app` in
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/ModuleFMapCompChartFormula.lean` is
the chart formula
relative to a comparison of direct images,
`AlgebraicGeometry.Space.moduleSheafFunctor_map_modulePushforwardCompIso_hom_app` in
`PropertiesOfAlgebraicSpaces/Spaces/ModulePushforwardCompIsoSheafTransfer.lean` is the one
hypothesis it carries, and
`AlgebraicGeometry.Space.moduleFMapEtaleSourceCompCorrespondence` in
`PropertiesOfAlgebraicSpaces/Spaces/EtaleSourceModuleFMapCompDischarge.lean` puts the two
together — unconditionally, giving
`AlgebraicGeometry.Space.isIso_modulePullbackEtaleSourceComparison` and
`AlgebraicGeometry.Space.bijective_modulePullbackChartBaseChange_of_isQuasicoherentOnSite`, the
chart bijectivity of Stacks 083K with no coherence hypothesis at all.  As this section predicted,
`AlgebraicGeometry.Space.FMap.comp_app` applies at *every* chart diagram over `k`, because `pU`
is étale and so every such diagram factors through an étale chart of `X` — namely the
postcomposition of its own chart of `X'`.

**So the hypotheses below are superseded, and what is still open about them is narrow.**  This
file also records a second route, `AlgebraicGeometry.Space.ModulePullbackEtaleSourceCoherence`:
the mixed comparison is the inverse of the comparison of Stacks 03LU followed by the
identification of Stacks 03LW as soon as *two* equations between sections over a chart hold.
Nothing constructs that structure, and nothing needs to any more — the route above reaches the
same conclusion, and `AlgebraicGeometry.Space.ModuleFMapEtaleSourceCompCorrespondence` replaced
the pair by a single hypothesis that mentions neither Stacks 03LW nor the comparison of inverse
images.  Of the two fields:

* `comp` is Stacks 03LU carrying a chart section of a chart section to the chart section of the
  composite.  That statement **is** proved, at arbitrary `f` and `g` and with no étaleness, as
  `AlgebraicGeometry.Space.modulePullbackCompIso_hom_val_app_modulePullbackUnitSection` in
  `StacksFrontier/AlgebraicGeometry/Spaces/ModulePullbackCompIsoChartSection.lean`; it is stated
  there at a composed chart diagram `AlgebraicGeometry.Space.ChartDiagram.comp`, where this field
  wants the identity-vertical diagram of `e.U` over the source-postcomposed diagram of `e`, so
  what separates the two is the transport of chart diagrams along
  `AlgebraicGeometry.Space.ChartDiagram.ext` and not the comparison.
* `restrict` is the Stacks 03LW half, and its input is
  `AlgebraicGeometry.Space.modulePullbackIsoEtaleModulePullback_unit_app`.

The first still does not suffice on its own, for the reason recorded: the target of the mixed
comparison is étale restriction, so the passage from `p_U^*` to `p_U^*_{ét}` has to be described
on the very same sections, which is the second.

## Implementation notes

The comparison is stated for a morphism `k` together with an equality `pU ≫ f = k` rather than
for `pU ≫ f` itself.  That is what lets the factorization below be an equation between morphisms
out of `a^*(M|_{Y'})` with no `eqToHom` anywhere: the square supplies `a ≫ p_V = p_U ≫ f`, so the
mixed comparison is taken at `k = a ≫ p_V`, which is the target of
`AlgebraicGeometry.Space.modulePullbackEtaleTargetComparison` on the nose.

`AlgebraicGeometry.Space.ChartDiagram.postcompSource` is reducible, for the reason recorded in
the implementation notes of
`PropertiesOfAlgebraicSpaces/Spaces/EtaleTargetModuleFMapRestriction.lean`: a statement
mentioning the vertical morphism of a constructed chart diagram is type-correct at `implicit`
transparency only once the chart it is built from is seen through.

The one definitional identification the factorization needs — that postcomposing the chart of
`X'` of a target-postcomposed diagram is postcomposing both charts — is isolated as
`AlgebraicGeometry.Space.ChartDiagram.postcompSource_postcompTarget`, a lemma of its own.  A
chain of such identifications inside one term exhausts the heartbeat budget; one at a time they
are immediate.

Nothing here raises a compiler limit or disables a linter.

## References

* [Stacks Project, Tag 083K](https://stacks.math.columbia.edu/tag/083K)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

section Source

variable {X' : AlgebraicSpaces B S hS} (pU : X' ⟶ X) (f : X ⟶ Y)
    (hU : IsEtale B S hS pU.hom) (k : X' ⟶ Y) (hk : pU ≫ f = k)
    (M : Modules.{u, u} B S hS Y.1 Y.2)

/-- **A chart diagram over `k = p_U ≫ f`, with its chart of `X'` postcomposed with the étale
`p_U`, is a chart diagram over `f`.**

Postcomposition `AlgebraicGeometry.Space.smallEtalePostcomp` leaves the underlying object of the
big fppf site of a chart unchanged, so the vertical scheme morphism and the chart of `Y` are
carried over unchanged, and the commutation is the commutation of the given diagram with the
composite read through `hk`. -/
@[reducible] def ChartDiagram.postcompSource (e : ChartDiagram B S hS X'.1 Y.1 k.hom) :
    ChartDiagram B S hS X.1 Y.1 f.hom where
  U := (smallEtalePostcomp B S hS pU hU).obj e.U
  V := e.V
  g := e.g
  comm := by
    subst hk
    change (e.U.1.hom ≫ pU.hom) ≫ f.hom = yoneda.map e.g ≫ e.V.1.hom
    exact (Category.assoc _ _ _).trans e.comm

/-- **The chart sections of `f`, read as a linear map of sections along `k`.**  The sections of
`(f^*M)|_{X'}` over a chart of `X'` are the sections of `f^*M` over the postcomposed chart of
`X`, so the chart component `AlgebraicGeometry.Space.modulePullbackChartFMap` of the unit of
Stacks 03D7 at the source-postcomposed diagram is a map of sections of the shape a linear map of
sections along `k` demands, and its four fields are the four fields of that chart component.

The pullback of regular functions along a chart diagram depends only on its vertical morphism,
which `AlgebraicGeometry.Space.ChartDiagram.postcompSource` does not change, so the
semilinearity field needs no transport. -/
noncomputable def modulePullbackEtaleSourceFMap :
    ModuleFMap B S hS k
      ((etaleModulePullback B S hS pU hU).obj ((modulePullback B S hS f).obj M)) M where
  app e := (modulePullbackChartFMap B S hS f M).app
    (ChartDiagram.postcompSource B S hS pU f hU k hk e)
  naturality e e' i j h s := (modulePullbackChartFMap B S hS f M).naturality
    (ChartDiagram.postcompSource B S hS pU f hU k hk e)
    (ChartDiagram.postcompSource B S hS pU f hU k hk e')
    ((smallEtalePostcomp B S hS pU hU).map i) j h s
  map_add e := (modulePullbackChartFMap B S hS f M).map_add
    (ChartDiagram.postcompSource B S hS pU f hU k hk e)
  map_smul e := (modulePullbackChartFMap B S hS f M).map_smul
    (ChartDiagram.postcompSource B S hS pU f hU k hk e)

/-- The values of that linear map of sections are the chart sections of `f` at the
source-postcomposed chart diagrams. -/
theorem modulePullbackEtaleSourceFMap_app (e : ChartDiagram B S hS X'.1 Y.1 k.hom)
    (s : M.val.obj (op e.V)) :
    (modulePullbackEtaleSourceFMap B S hS pU f hU k hk M).app e s =
      modulePullbackChartSection B S hS f M
        (ChartDiagram.postcompSource B S hS pU f hU k hk e) s :=
  modulePullbackChartFMap_app B S hS f M
    (ChartDiagram.postcompSource B S hS pU f hU k hk e) s

/-- **The comparison of a pullback along a composite with an étale first factor**: the morphism

`k^*M ⟶ (f^*M)|_{X'}`

of `𝒪_{X'}`-modules whose chartwise transpose is
`AlgebraicGeometry.Space.modulePullbackEtaleSourceFMap`, that is, the morphism which carries the
chart section of `k` to the chart section of `f`.

It is defined by the chartwise universal property of the pullback of modules alone, so nothing
about the comparisons of Stacks 03LU or 03LW enters its construction; whether it is an
isomorphism is the statement this file does not prove. -/
noncomputable def modulePullbackEtaleSourceComparison :
    (modulePullback B S hS k).obj M ⟶
      (etaleModulePullback B S hS pU hU).obj ((modulePullback B S hS f).obj M) :=
  (modulePullbackFMapEquiv B S hS k
      ((etaleModulePullback B S hS pU hU).obj ((modulePullback B S hS f).obj M)) M).symm
    (modulePullbackEtaleSourceFMap B S hS pU f hU k hk M)

/-- The chartwise transpose of the mixed comparison is the linear map of sections it was built
from. -/
theorem modulePullbackHomFMap_modulePullbackEtaleSourceComparison :
    modulePullbackHomFMap B S hS k M
        ((etaleModulePullback B S hS pU hU).obj ((modulePullback B S hS f).obj M))
        (modulePullbackEtaleSourceComparison B S hS pU f hU k hk M) =
      modulePullbackEtaleSourceFMap B S hS pU f hU k hk M :=
  (modulePullbackFMapEquiv B S hS k _ _).apply_symm_apply _

/-- The value of a morphism out of a pullback of modules on a chart section is the value of its
chartwise transpose. -/
private theorem modulePullback_hom_val_app_chartSection {X'' Y'' : AlgebraicSpaces B S hS}
    (g : X'' ⟶ Y'') (M' : Modules.{u, u} B S hS Y''.1 Y''.2)
    (N : Modules.{u, u} B S hS X''.1 X''.2) (u : (modulePullback B S hS g).obj M' ⟶ N)
    (e : ChartDiagram B S hS X''.1 Y''.1 g.hom) (s : M'.val.obj (op e.V)) :
    u.val.app (op e.U) (modulePullbackChartSection B S hS g M' e s) =
      (modulePullbackHomFMap B S hS g M' N u).app e s :=
  (congrArg (fun w ↦ u.val.app (op e.U) w)
    (modulePullbackUnitSection_eq_modulePullbackChartSection B S hS g M' e s).symm).trans
    (modulePullbackHomFMap_app B S hS g M' N u e s).symm

/-- **The defining property of the mixed comparison: it carries the chart section of `k` to the
chart section of `f`.**

The values of the chartwise transpose of a morphism out of a pullback are its values on the
chart sections (`AlgebraicGeometry.Space.modulePullbackHomFMap_app`, through
`AlgebraicGeometry.Space.modulePullbackUnitSection_eq_modulePullbackChartSection`), and the
chartwise transpose of the mixed comparison is the chart section of `f` at the
source-postcomposed diagram. -/
theorem modulePullbackEtaleSourceComparison_chartSection
    (e : ChartDiagram B S hS X'.1 Y.1 k.hom) (s : M.val.obj (op e.V)) :
    (modulePullbackEtaleSourceComparison B S hS pU f hU k hk M).val.app (op e.U)
        (modulePullbackChartSection B S hS k M e s) =
      modulePullbackChartSection B S hS f M
        (ChartDiagram.postcompSource B S hS pU f hU k hk e) s := by
  refine (modulePullback_hom_val_app_chartSection B S hS k _ _ _ e s).trans ?_
  refine Eq.trans (congrArg (fun ξ ↦ ModuleFMap.app ξ e s)
    (modulePullbackHomFMap_modulePullbackEtaleSourceComparison B S hS pU f hU k hk M)) ?_
  exact modulePullbackEtaleSourceFMap_app B S hS pU f hU k hk M e s

end Source

/-! ### The two coherences that make the mixed comparison an isomorphism -/

section Coherence

variable {X' : AlgebraicSpaces B S hS} (pU : X' ⟶ X) (f : X ⟶ Y)
    (hU : IsEtale B S hS pU.hom) (M : Modules.{u, u} B S hS Y.1 Y.2)

/-- **The chart diagram over an étale `p_U` with identity vertical morphism at a chart `W` of
`X'`**: the chart `W` of `X'` above its own postcomposition, which is a chart of `X`.

This is the diagram at which the chart section of `p_U^*` is the canonical image of a section of
a module on `X` over the composite chart. -/
@[reducible] def ChartDiagram.etaleUnit (W : SmallEtale B S hS X'.1) :
    ChartDiagram B S hS X'.1 X.1 pU.hom where
  U := W
  V := (smallEtalePostcomp B S hS pU hU).obj W
  g := 𝟙 _
  comm := by
    change W.1.hom ≫ pU.hom =
      yoneda.map (𝟙 ((SmallEtale.toOver B S hS X'.1).obj W)) ≫ W.1.hom ≫ pU.hom
    rw [CategoryTheory.Functor.map_id, Category.id_comp]

/-! ### The second coherence, proved

The `restrict` field above holds for every étale `p_U`, with no representability assumed.  The
proof runs through the identification of the unit of étale restriction of `𝒪`-modules with the
unit of étale restriction of sheaves of *sets*
(`AlgebraicGeometry.Space.etaleModulePullbackAdjunction_unit_val_app_eq_setRestriction`), after
which nothing of the module structure is left and the statement is the index-general chart
formula for the set-level unit
(`AlgebraicGeometry.Space.counitIso_hom_app_restrictionAdjunction_unit`) at the one index whose
chart morphism is the identity. -/

end Coherence

/-! ### The factorization of the comparison of a square with étale verticals -/

section Square

variable {X' Y' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (a : X' ⟶ Y') (pU : X' ⟶ X)
    (pV : Y' ⟶ Y) (hU : IsEtale B S hS pU.hom) (hV : IsEtale B S hS pV.hom)
    (hsq : a ≫ pV = pU ≫ f) (M : Modules.{u, u} B S hS Y.1 Y.2)

/-- **The comparison of a commuting square with étale verticals is the comparison of its étale
target followed by the mixed comparison of its étale source.**

Both sides are morphisms out of the pullback `a^*(M|_{Y'})`, so it is enough to compare their
chartwise transposes.  That of the left-hand side is the chart sections of `f` at the
postcomposed diagrams, by construction; that of the right-hand side is the restriction
`AlgebraicGeometry.Space.moduleFMapEtaleRestrict` of the chart sections of `f` at the
source-postcomposed diagrams over `a ≫ p_V`
(`AlgebraicGeometry.Space.modulePullbackFMapEquiv_comp_modulePullbackEtaleTargetComparison`), and
the two agree because postcomposing one chart and then the other postcomposes both. -/
theorem modulePullbackEtaleSquareComparison_eq :
    modulePullbackEtaleSquareComparison B S hS f a pU pV hU hV hsq M =
      modulePullbackEtaleTargetComparison B S hS a pV hV M ≫
        modulePullbackEtaleSourceComparison B S hS pU f hU (a ≫ pV) hsq.symm M := by
  refine (modulePullbackFMapEquiv B S hS a
    ((etaleModulePullback B S hS pU hU).obj ((modulePullback B S hS f).obj M))
    ((etaleModulePullback B S hS pV hV).obj M)).injective ?_
  refine Eq.trans
    (modulePullbackHomFMap_modulePullbackEtaleSquareComparison B S hS f a pU pV hU hV hsq M) ?_
  refine Eq.trans ?_ (modulePullbackFMapEquiv_comp_modulePullbackEtaleTargetComparison
    B S hS a pV hV M
    ((etaleModulePullback B S hS pU hU).obj ((modulePullback B S hS f).obj M))
    (modulePullbackEtaleSourceComparison B S hS pU f hU (a ≫ pV) hsq.symm M)).symm
  refine Eq.trans ?_ (congrArg (moduleFMapEtaleRestrict B S hS a pV hV
    ((etaleModulePullback B S hS pU hU).obj ((modulePullback B S hS f).obj M)) M)
    (modulePullbackHomFMap_modulePullbackEtaleSourceComparison
      B S hS pU f hU (a ≫ pV) hsq.symm M).symm)
  refine ModuleFMap.ext B S hS (funext fun e ↦ funext fun s ↦ ?_)
  rfl

include hV in
/-- **The comparison of the square and the mixed comparison of its étale source are bijective on
the same sections.**  The comparison of the étale target is an isomorphism, so it is bijective on
the sections over every chart, and the factorization identifies the one map with the other
composed with it. -/
theorem bijective_modulePullbackEtaleSquareComparison_val_app_iff
    (hrep : yoneda.relativelyRepresentable pV.hom) (W : SmallEtale B S hS X'.1) :
    Function.Bijective
        ((modulePullbackEtaleSquareComparison B S hS f a pU pV hU hV hsq M).val.app (op W)) ↔
      Function.Bijective
        ((modulePullbackEtaleSourceComparison B S hS pU f hU (a ≫ pV) hsq.symm M).val.app
          (op W)) := by
  have htarget := bijective_modulePullbackEtaleTargetComparison_val_app B S hS a pV hV hrep M W
  have hfac : ∀ x : ((modulePullback B S hS a).obj
        ((etaleModulePullback B S hS pV hV).obj M)).val.obj (op W),
      (modulePullbackEtaleSquareComparison B S hS f a pU pV hU hV hsq M).val.app (op W) x =
        (modulePullbackEtaleSourceComparison B S hS pU f hU (a ≫ pV) hsq.symm M).val.app
          (op W) ((modulePullbackEtaleTargetComparison B S hS a pV hV M).val.app (op W) x) :=
    fun x ↦ congrArg (fun m ↦ m.val.app (op W) x)
      (modulePullbackEtaleSquareComparison_eq B S hS f a pU pV hU hV hsq M)
  exact (iff_of_eq (congrArg Function.Bijective (funext hfac))).trans
    (Function.Bijective.of_comp_iff _ htarget)

end Square

/-! ### The chart bijectivity of Stacks 083K, reduced to the mixed comparison -/

/-- **The canonical base-change comparison at a quasi-coherent module over a diagram of affine
étale charts is bijective as soon as the mixed comparison of the structure morphism of its chart
of `X` with `f` is bijective on the sections over the identity chart.**

This is
`AlgebraicGeometry.Space.bijective_modulePullbackChartBaseChange_of_bijective_comparison` with
the comparison of the chart-space square replaced, by
`AlgebraicGeometry.Space.modulePullbackEtaleSquareComparison_eq`, by the mixed comparison of
this file.  No presentation of `M` is assumed, and neither the upper-left morphism of the square
nor the relative representability of its right vertical appears in the hypothesis: the latter
holds because `AlgebraicGeometry.Space.chartToSpace` is relatively representable over an
algebraic space, and the former is absorbed into the morphism the mixed comparison is taken
at. -/
theorem bijective_modulePullbackChartBaseChange_of_bijective_etaleSource (f : X ⟶ Y)
    (M : Modules.{u, u} B S hS Y.1 Y.2) (hM : M.IsQuasicoherentOnSite)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (hU : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj d.U))
    (hV : IsAffine ((SmallEtale.toOver B S hS Y.1 ⋙ BigFppfOver.toScheme B S hS).obj d.V))
    (hcomp : Function.Bijective
      ((modulePullbackEtaleSourceComparison B S hS (chartToSpace B S hS X d.U) f
        (isEtale_chartToSpace B S hS X d.U)
        (chartSpaceMapOver B S hS d.g ≫ chartToSpace B S hS Y d.V)
        (chartSpaceMapOver_comp_chartToSpace B S hS f d.g d.comm.symm).symm M).val.app
        (op (chartSpaceIdChartDiagram B S hS f d).U))) :
    letI := chartDiagramAlgebra B S hS f d
    Function.Bijective (modulePullbackChartBaseChange B S hS f M d) :=
  bijective_modulePullbackChartBaseChange_of_bijective_comparison B S hS f M hM d hU hV
    ((bijective_modulePullbackEtaleSquareComparison_val_app_iff B S hS f
      (chartSpaceMapOver B S hS d.g) (chartToSpace B S hS X d.U) (chartToSpace B S hS Y d.V)
      (isEtale_chartToSpace B S hS X d.U) (isEtale_chartToSpace B S hS Y d.V)
      (chartSpaceMapOver_comp_chartToSpace B S hS f d.g d.comm.symm) M
      (Functor.relativelyRepresentable.of_diag Y.2.diagonal_representable
        (chartToSpace B S hS Y d.V).hom)
      (chartSpaceIdChartDiagram B S hS f d).U).2 hcomp)

end AlgebraicGeometry.Space

end
