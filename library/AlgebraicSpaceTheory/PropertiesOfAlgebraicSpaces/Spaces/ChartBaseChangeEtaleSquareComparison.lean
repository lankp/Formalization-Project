/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartBaseChangeEtaleSquareComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SectionsColimitDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CartesianChartDiagramsOfModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsCokernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ShortExactQuasicoherent
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.PullbackUnitGenerators
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# Pullback of modules and étale restriction in a commutative square

Let `a ≫ pV = pU ≫ f` be a commutative square of algebraic spaces with `pU : X' ⟶ X` and
`pV : Y' ⟶ Y` étale, and `M` an `𝒪_Y`-module.

## Main definitions

* `AlgebraicGeometry.Space.ChartDiagram.postcomp`: a chart diagram over `a` as a chart diagram over
  `f`.
* `AlgebraicGeometry.Space.modulePullbackFMapEquiv`: morphisms `a^* M' ⟶ N` are morphisms of modules
  along `a`.
* `AlgebraicGeometry.Space.modulePullbackEtaleSquareComparison`: the comparison
  `a^* (M|_{Y'}) ⟶ (f^* M)|_{X'}`.

## Main results

* `AlgebraicGeometry.Space.modulePullbackEtaleSquareComparison_baseChange`: it is compatible with
  the comparisons `modulePullbackChartBaseChange` for `a` and `f`.
* `AlgebraicGeometry.Space.bijective_modulePullbackChartBaseChange_of_bijective_comparison`: for a
  quasi-coherent module `M` and an affine chart diagram, `modulePullbackChartBaseChange` is
  bijective if the comparison of the square of the two charts is bijective on sections.

## References

* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03G4](https://stacks.math.columbia.edu/tag/03G4)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- A chart diagram over `a`, composed with the étale morphisms `pU` and `pV`, is a chart diagram
over `f`. -/
def ChartDiagram.postcomp {X' Y' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (a : X' ⟶ Y')
    (pU : X' ⟶ X) (pV : Y' ⟶ Y) (hU : IsEtale B S hS pU.hom) (hV : IsEtale B S hS pV.hom)
    (hsq : a ≫ pV = pU ≫ f) (e : ChartDiagram B S hS X'.1 Y'.1 a.hom) :
    ChartDiagram B S hS X.1 Y.1 f.hom where
  U := (smallEtalePostcomp B S hS pU hU).obj e.U
  V := (smallEtalePostcomp B S hS pV hV).obj e.V
  g := e.g
  comm := by
    have h : a.hom ≫ pV.hom = pU.hom ≫ f.hom := congrArg (fun m : X' ⟶ Y ↦ m.hom) hsq
    change (e.U.1.hom ≫ pU.hom) ≫ f.hom = yoneda.map e.g ≫ e.V.1.hom ≫ pV.hom
    rw [Category.assoc, ← h, ← Category.assoc, e.comm, Category.assoc]

section

variable {X' Y' : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (a : X' ⟶ Y') (pU : X' ⟶ X) (pV : Y' ⟶ Y) (hU : IsEtale B S hS pU.hom)
    (hV : IsEtale B S hS pV.hom) (hsq : a ≫ pV = pU ≫ f)
    (M : Modules.{u, u} B S hS Y.1 Y.2)

/-- The maps `M(V) ⟶ (f^* M)(U)`, as a morphism along `a` from the restriction of `M` to `Y'` to the
restriction of `f^* M` to `X'`. -/
noncomputable def modulePullbackChartSectionFMap :
    ModuleFMap B S hS a
      ((etaleModulePullback B S hS pU hU).obj ((modulePullback B S hS f).obj M))
      ((etaleModulePullback B S hS pV hV).obj M) where
  app e := (modulePullbackChartFMap B S hS f M).app
    (ChartDiagram.postcomp B S hS f a pU pV hU hV hsq e)
  naturality e e' i j h s := (modulePullbackChartFMap B S hS f M).naturality
    (ChartDiagram.postcomp B S hS f a pU pV hU hV hsq e)
    (ChartDiagram.postcomp B S hS f a pU pV hU hV hsq e')
    ((smallEtalePostcomp B S hS pU hU).map i) ((smallEtalePostcomp B S hS pV hV).map j) h s
  map_add e := (modulePullbackChartFMap B S hS f M).map_add
    (ChartDiagram.postcomp B S hS f a pU pV hU hV hsq e)
  map_smul e := (modulePullbackChartFMap B S hS f M).map_smul
    (ChartDiagram.postcomp B S hS f a pU pV hU hV hsq e)

/-- The values of `modulePullbackChartSectionFMap` are the sections `modulePullbackChartSection` for
`f`. -/
theorem modulePullbackChartSectionFMap_app (e : ChartDiagram B S hS X'.1 Y'.1 a.hom)
    (s : ((etaleModulePullback B S hS pV hV).obj M).val.obj (op e.V)) :
    (modulePullbackChartSectionFMap B S hS f a pU pV hU hV hsq M).app e s =
      modulePullbackChartSection B S hS f M
        (ChartDiagram.postcomp B S hS f a pU pV hU hV hsq e) s :=
  modulePullbackChartFMap_app B S hS f M
    (ChartDiagram.postcomp B S hS f a pU pV hU hV hsq e) s

end

section

variable {X' Y' : AlgebraicSpaces B S hS} (a : X' ⟶ Y')
    (N : Modules.{u, u} B S hS X'.1 X'.2) (M' : Modules.{u, u} B S hS Y'.1 Y'.2)

/-- Morphisms `a^* M' ⟶ N` of modules correspond to morphisms along `a` from `M'` to `N`. -/
noncomputable def modulePullbackFMapEquiv :
    ((modulePullback B S hS a).obj M' ⟶ N) ≃ ModuleFMap B S hS a N M' :=
  ((modulePullbackAdjunction B S hS a).homEquiv M' N).trans
    (modulePushforwardHomEquiv B S hS a N M')

end

section

variable {X' Y' : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (a : X' ⟶ Y') (pU : X' ⟶ X) (pV : Y' ⟶ Y) (hU : IsEtale B S hS pU.hom)
    (hV : IsEtale B S hS pV.hom) (hsq : a ≫ pV = pU ≫ f)
    (M : Modules.{u, u} B S hS Y.1 Y.2)

/-- The comparison `a^* (M|_{Y'}) ⟶ (f^* M)|_{X'}` of `𝒪_{X'}`-modules of a commutative square with
étale vertical morphisms. It carries the sections `modulePullbackChartSection` for `a` to those for
`f`. -/
noncomputable def modulePullbackEtaleSquareComparison :
    (modulePullback B S hS a).obj ((etaleModulePullback B S hS pV hV).obj M) ⟶
      (etaleModulePullback B S hS pU hU).obj ((modulePullback B S hS f).obj M) :=
  (modulePullbackFMapEquiv B S hS a
      ((etaleModulePullback B S hS pU hU).obj ((modulePullback B S hS f).obj M))
      ((etaleModulePullback B S hS pV hV).obj M)).symm
    (modulePullbackChartSectionFMap B S hS f a pU pV hU hV hsq M)

/-- The transpose of the comparison is `modulePullbackChartSectionFMap`. -/
theorem modulePullbackHomFMap_modulePullbackEtaleSquareComparison :
    modulePullbackHomFMap B S hS a ((etaleModulePullback B S hS pV hV).obj M)
        ((etaleModulePullback B S hS pU hU).obj ((modulePullback B S hS f).obj M))
        (modulePullbackEtaleSquareComparison B S hS f a pU pV hU hV hsq M) =
      modulePullbackChartSectionFMap B S hS f a pU pV hU hV hsq M :=
  (modulePullbackFMapEquiv B S hS a _ _).apply_symm_apply _

/-- The comparison carries the section `modulePullbackChartSection` for `a` to that for `f`. -/
theorem modulePullbackEtaleSquareComparison_chartSection
    (e : ChartDiagram B S hS X'.1 Y'.1 a.hom)
    (s : ((etaleModulePullback B S hS pV hV).obj M).val.obj (op e.V)) :
    (modulePullbackEtaleSquareComparison B S hS f a pU pV hU hV hsq M).val.app (op e.U)
        (modulePullbackChartSection B S hS a
          ((etaleModulePullback B S hS pV hV).obj M) e s) =
      modulePullbackChartSection B S hS f M
        (ChartDiagram.postcomp B S hS f a pU pV hU hV hsq e) s := by
  refine Eq.trans (congrArg
    (fun w ↦ (modulePullbackEtaleSquareComparison B S hS f a pU pV hU hV hsq M).val.app
      (op e.U) w)
    (modulePullbackUnitSection_eq_modulePullbackChartSection B S hS a
      ((etaleModulePullback B S hS pV hV).obj M) e s).symm) ?_
  refine Eq.trans (modulePullbackHomFMap_app B S hS a
    ((etaleModulePullback B S hS pV hV).obj M)
    ((etaleModulePullback B S hS pU hU).obj ((modulePullback B S hS f).obj M))
    (modulePullbackEtaleSquareComparison B S hS f a pU pV hU hV hsq M) e s).symm ?_
  refine Eq.trans (congrArg (fun ξ ↦ ModuleFMap.app ξ e s)
    (modulePullbackHomFMap_modulePullbackEtaleSquareComparison
      B S hS f a pU pV hU hV hsq M)) ?_
  exact modulePullbackChartSectionFMap_app B S hS f a pU pV hU hV hsq M e s

/-- The comparison carries `modulePullbackChartBaseChange` for `a` to that for `f`. -/
theorem modulePullbackEtaleSquareComparison_baseChange
    (e : ChartDiagram B S hS X'.1 Y'.1 a.hom) :
    letI := chartDiagramAlgebra B S hS a e
    ∀ z : TensorProduct (chartRing B S hS Y'.1 Y'.2 e.V) (chartRing B S hS X'.1 X'.2 e.U)
        (((etaleModulePullback B S hS pV hV).obj M).val.obj (op e.V)),
      (modulePullbackEtaleSquareComparison B S hS f a pU pV hU hV hsq M).val.app (op e.U)
          (modulePullbackChartBaseChange B S hS a
            ((etaleModulePullback B S hS pV hV).obj M) e z) =
        modulePullbackChartBaseChange B S hS f M
          (ChartDiagram.postcomp B S hS f a pU pV hU hV hsq e) z := by
  let _ := chartDiagramAlgebra B S hS a e
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul b s =>
    refine Eq.trans ?_ (modulePullbackChartBaseChange_tmul B S hS f M
      (ChartDiagram.postcomp B S hS f a pU pV hU hV hsq e) b s).symm
    rw [modulePullbackChartBaseChange_tmul,
      ((modulePullbackEtaleSquareComparison B S hS f a pU pV hU hV hsq M).val.app
        (op e.U)).hom.map_smul]
    exact congrArg (fun y ↦ b • y)
      (modulePullbackEtaleSquareComparison_chartSection B S hS f a pU pV hU hV hsq M e s)
  | add z w hz hw =>
    simp only [map_add, hz, hw]
    exact (map_add _ z w).symm

/-- If `modulePullbackChartBaseChange` for `a` and the comparison of the square on sections are
bijective, then `modulePullbackChartBaseChange` for `f` is bijective. -/
theorem bijective_modulePullbackChartBaseChange_postcomp
    (e : ChartDiagram B S hS X'.1 Y'.1 a.hom)
    (hcomp : Function.Bijective
      ((modulePullbackEtaleSquareComparison B S hS f a pU pV hU hV hsq M).val.app (op e.U)))
    (hb : letI := chartDiagramAlgebra B S hS a e
      Function.Bijective (modulePullbackChartBaseChange B S hS a
        ((etaleModulePullback B S hS pV hV).obj M) e)) :
    letI := chartDiagramAlgebra B S hS f (ChartDiagram.postcomp B S hS f a pU pV hU hV hsq e)
    Function.Bijective (modulePullbackChartBaseChange B S hS f M
      (ChartDiagram.postcomp B S hS f a pU pV hU hV hsq e)) := by
  let _ := chartDiagramAlgebra B S hS a e
  have key := modulePullbackEtaleSquareComparison_baseChange B S hS f a pU pV hU hV hsq M e
  refine ⟨fun z w hzw ↦ hb.1 (hcomp.1 ((key z).trans (hzw.trans (key w).symm))), fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hcomp.2 y
  obtain ⟨z, hz⟩ := hb.2 x
  refine ⟨z, ?_⟩
  rw [← key z, hz, hx]

end

/-- Let `M` be a quasi-coherent module and `d` a diagram of affine étale charts. If the comparison
of the square of the charts of `d` is bijective on the sections over the identity chart, then
`modulePullbackChartBaseChange` is bijective. -/
theorem bijective_modulePullbackChartBaseChange_of_bijective_comparison (f : X ⟶ Y)
    (M : Modules.{u, u} B S hS Y.1 Y.2) (hM : M.IsQuasicoherentOnSite)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (hU : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj d.U))
    (hV : IsAffine ((SmallEtale.toOver B S hS Y.1 ⋙ BigFppfOver.toScheme B S hS).obj d.V))
    (hcomp : Function.Bijective
      ((modulePullbackEtaleSquareComparison B S hS f (chartSpaceMapOver B S hS d.g)
        (chartToSpace B S hS X d.U) (chartToSpace B S hS Y d.V)
        (isEtale_chartToSpace B S hS X d.U) (isEtale_chartToSpace B S hS Y d.V)
        (chartSpaceMapOver_comp_chartToSpace B S hS f d.g d.comm.symm) M).val.app
        (op (chartSpaceIdChartDiagram B S hS f d).U))) :
    letI := chartDiagramAlgebra B S hS f d
    Function.Bijective (modulePullbackChartBaseChange B S hS f M d) := by
  obtain ⟨P, hgen, -, hex⟩ :=
    exists_presentation_rightExact_app_idEtaleChart B S hS Y M hM d.V hV
  exact bijective_modulePullbackChartBaseChange_postcomp B S hS f
    (chartSpaceMapOver B S hS d.g) (chartToSpace B S hS X d.U) (chartToSpace B S hS Y d.V)
    (isEtale_chartToSpace B S hS X d.U) (isEtale_chartToSpace B S hS Y d.V)
    (chartSpaceMapOver_comp_chartToSpace B S hS f d.g d.comm.symm) M
    (chartSpaceIdChartDiagram B S hS f d) hcomp
    (bijective_modulePullbackChartBaseChange B S hS (chartSpaceMapOver B S hS d.g)
      ((etaleModulePullback B S hS (chartToSpace B S hS Y d.V)
        (isEtale_chartToSpace B S hS Y d.V)).obj M)
      (isQuasicoherentOnSite_etaleModulePullback B S hS (chartToSpace B S hS Y d.V)
        (isEtale_chartToSpace B S hS Y d.V) M hM)
      P (chartSpaceIdChartDiagram B S hS f d) hU hV hgen hex)

end AlgebraicGeometry.Space
