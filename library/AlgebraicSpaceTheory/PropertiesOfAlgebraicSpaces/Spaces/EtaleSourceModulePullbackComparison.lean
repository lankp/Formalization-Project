/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleSourceModulePullbackComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackUnitChain
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleTargetModulePullbackComparison

/-!
# The pullback along a composite with an étale first factor

Let `pU : X' ⟶ X` be an étale morphism of algebraic spaces, `f : X ⟶ Y` a morphism and `k = pU ≫ f`.
Let `M` be an `𝒪_Y`-module.

## Main definitions

* `AlgebraicGeometry.Space.ChartDiagram.postcompSource`: a chart diagram over `k` as a chart diagram
  over `f`.
* `AlgebraicGeometry.Space.ChartDiagram.etaleUnit`: the chart diagram over `pU` of a chart of `X'`.
* `AlgebraicGeometry.Space.modulePullbackEtaleSourceComparison`: the comparison
  `k^* M ⟶ (f^* M)|_{X'}`.

## Main results

* `AlgebraicGeometry.Space.modulePullbackEtaleSquareComparison_eq`: the comparison of a square with
  étale vertical morphisms is the composite of `modulePullbackEtaleTargetComparison` and
  `modulePullbackEtaleSourceComparison`.
* `AlgebraicGeometry.Space.bijective_modulePullbackChartBaseChange_of_bijective_etaleSource`: the
  comparison `𝒪_X(U) ⊗ M(V) ⟶ (f^* M)(U)` for affine charts and quasi-coherent `M` is bijective if
  `modulePullbackEtaleSourceComparison` for the chart `U` is bijective on sections.

## References

* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 083K](https://stacks.math.columbia.edu/tag/083K)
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

/-- A chart diagram over `k = pU ≫ f`, with its chart of `X'` composed with the étale morphism `pU`,
is a chart diagram over `f`. -/
@[reducible] def ChartDiagram.postcompSource (e : ChartDiagram B S hS X'.1 Y.1 k.hom) :
    ChartDiagram B S hS X.1 Y.1 f.hom where
  U := (smallEtalePostcomp B S hS pU hU).obj e.U
  V := e.V
  g := e.g
  comm := by
    subst hk
    change (e.U.1.hom ≫ pU.hom) ≫ f.hom = yoneda.map e.g ≫ e.V.1.hom
    exact (Category.assoc _ _ _).trans e.comm

/-- The maps `M(V) ⟶ (f^* M)(U)`, as a morphism along `k` from `M` to `(f^* M)|_{X'}`. -/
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

/-- The values of `modulePullbackEtaleSourceFMap` are the sections `modulePullbackChartSection` for
`f`. -/
theorem modulePullbackEtaleSourceFMap_app (e : ChartDiagram B S hS X'.1 Y.1 k.hom)
    (s : M.val.obj (op e.V)) :
    (modulePullbackEtaleSourceFMap B S hS pU f hU k hk M).app e s =
      modulePullbackChartSection B S hS f M
        (ChartDiagram.postcompSource B S hS pU f hU k hk e) s :=
  modulePullbackChartFMap_app B S hS f M
    (ChartDiagram.postcompSource B S hS pU f hU k hk e) s

/-- The comparison `k^* M ⟶ (f^* M)|_{X'}` of `𝒪_{X'}`-modules for `k = pU ≫ f` with `pU` étale. It
carries the sections `modulePullbackChartSection` for `k` to those for `f`. -/
noncomputable def modulePullbackEtaleSourceComparison :
    (modulePullback B S hS k).obj M ⟶
      (etaleModulePullback B S hS pU hU).obj ((modulePullback B S hS f).obj M) :=
  (modulePullbackFMapEquiv B S hS k
      ((etaleModulePullback B S hS pU hU).obj ((modulePullback B S hS f).obj M)) M).symm
    (modulePullbackEtaleSourceFMap B S hS pU f hU k hk M)

/-- The transpose of the comparison is `modulePullbackEtaleSourceFMap`. -/
theorem modulePullbackHomFMap_modulePullbackEtaleSourceComparison :
    modulePullbackHomFMap B S hS k M
        ((etaleModulePullback B S hS pU hU).obj ((modulePullback B S hS f).obj M))
        (modulePullbackEtaleSourceComparison B S hS pU f hU k hk M) =
      modulePullbackEtaleSourceFMap B S hS pU f hU k hk M :=
  (modulePullbackFMapEquiv B S hS k _ _).apply_symm_apply _

/-- The value of a morphism `u : g^* M' ⟶ N` at the section `modulePullbackChartSection` of `s` is
the value of the transpose of `u` at `s`. -/
theorem modulePullback_hom_val_app_chartSection {X'' Y'' : AlgebraicSpaces B S hS}
    (g : X'' ⟶ Y'') (M' : Modules.{u, u} B S hS Y''.1 Y''.2)
    (N : Modules.{u, u} B S hS X''.1 X''.2) (u : (modulePullback B S hS g).obj M' ⟶ N)
    (e : ChartDiagram B S hS X''.1 Y''.1 g.hom) (s : M'.val.obj (op e.V)) :
    u.val.app (op e.U) (modulePullbackChartSection B S hS g M' e s) =
      (modulePullbackHomFMap B S hS g M' N u).app e s :=
  (congrArg (fun w ↦ u.val.app (op e.U) w)
    (modulePullbackUnitSection_eq_modulePullbackChartSection B S hS g M' e s).symm).trans
    (modulePullbackHomFMap_app B S hS g M' N u e s).symm

/-- The comparison carries the section `modulePullbackChartSection` for `k` to that for `f`. -/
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

section Coherence

variable {X' : AlgebraicSpaces B S hS} (pU : X' ⟶ X) (f : X ⟶ Y)
    (hU : IsEtale B S hS pU.hom) (M : Modules.{u, u} B S hS Y.1 Y.2)

/-- The chart diagram over an étale morphism `pU : X' ⟶ X` given by a chart `W` of `X'`, the same
scheme as a chart of `X`, and the identity. -/
@[reducible] def ChartDiagram.etaleUnit (W : SmallEtale B S hS X'.1) :
    ChartDiagram B S hS X'.1 X.1 pU.hom where
  U := W
  V := (smallEtalePostcomp B S hS pU hU).obj W
  g := 𝟙 _
  comm := by
    change W.1.hom ≫ pU.hom =
      yoneda.map (𝟙 ((SmallEtale.toOver B S hS X'.1).obj W)) ≫ W.1.hom ≫ pU.hom
    rw [CategoryTheory.Functor.map_id, Category.id_comp]

end Coherence

section Square

variable {X' Y' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (a : X' ⟶ Y') (pU : X' ⟶ X)
    (pV : Y' ⟶ Y) (hU : IsEtale B S hS pU.hom) (hV : IsEtale B S hS pV.hom)
    (hsq : a ≫ pV = pU ≫ f) (M : Modules.{u, u} B S hS Y.1 Y.2)

/-- The comparison of a commutative square with étale vertical morphisms is the comparison for its
étale target followed by the comparison for its étale source. -/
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
/-- If `pV` is representable, then the comparison of the square and the comparison for its étale
source are bijective on the same charts. -/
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

/-- Let `M` be a quasi-coherent module and `d` a diagram of affine étale charts over `f`. If the
comparison `modulePullbackEtaleSourceComparison` for the chart `d.U` and `f` is bijective on the
sections over the identity chart, then `modulePullbackChartBaseChange` is bijective. -/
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
