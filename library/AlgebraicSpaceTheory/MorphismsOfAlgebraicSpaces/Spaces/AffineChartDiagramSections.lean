/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineOverBaseChangeAlgebraIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentStructureSheaf
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ImageSystemProperties
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AlgebraSheafImageQuasicoherent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteAlgebraColimits
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.BoundedAffineAlgebraAntiEquivalence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DirectImageAlgebraModule
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PushforwardAlgebraQcqs
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardQcqs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AlgebraSheafIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AlgebraSheafRingSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartDiagramIsoDetection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageAlgebraMap
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSourceModuleFMapCompDischarge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FittingIdealPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.RingTheory.IsTensorProduct
public import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.DirectImageRestrictScalars
public import Preliminaries.ModulesOnSites.Sheaf.FlatChangeOfRings
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecEssSurj.Basic

/-!
# Sections over affine chart diagrams

A chart diagram over a morphism $g \colon Y \to X$ of algebraic spaces is a commutative square of
étale charts of `Y` and `X`.

## Main definitions

* `AlgebraicGeometry.Space.chartDiagramSectionModule`: the sections of an $\mathcal{O}_Y$-module
  over the chart of `Y`, as a module over the regular functions of the chart of `X`.

## Main results

* `AlgebraicGeometry.Space.AlgebraSheaf.isIso_of_bijective_affineChartDiagram`: a morphism of
  algebra sheaves is an isomorphism if it is bijective over the charts of `Y` in all affine chart
  diagrams.

## References

* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An isomorphism of sheaves of modules is bijective on sections. -/
private theorem bijective_hom_val_app_of_isIso {C : Type*} [Category C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}} {M N : SheafOfModules.{u} R}
    (f : M ⟶ N) [IsIso f] (V : Cᵒᵖ) : Function.Bijective (f.val.app V).hom :=
  ConcreteCategory.bijective_of_isIso
    (((SheafOfModules.forget R ⋙ PresheafOfModules.evaluation _ V).map f))

namespace AlgebraSheaf

variable {X Y : AlgebraicSpaces B S hS}

/-- A morphism of algebra sheaves on `Y` is an isomorphism if it is bijective on the sections over
the chart of `Y` in every affine chart diagram over `g : Y ⟶ X`. -/
theorem isIso_of_bijective_affineChartDiagram (g : Y ⟶ X)
    {A C : AlgebraSheaf.{u, u} B S hS Y.1 Y.2} (φ : A ⟶ C)
    (h : ∀ d : ChartDiagram B S hS Y.1 X.1 g.hom,
      IsAffine ((SmallEtale.toOver B S hS Y.1 ⋙ BigFppfOver.toScheme B S hS).obj d.U) →
      IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj d.V) →
        Function.Bijective (φ.right.hom.app (op d.U)).hom) :
    IsIso φ := by
  have hmod : IsIso (underlyingModuleMap φ) :=
    Space.isIso_of_bijective_affineChartDiagram B S hS g (underlyingModuleMap φ)
      fun d hU hV ↦ h d hU hV
  exact isIso_of_bijective_right_app φ fun U ↦
    bijective_hom_val_app_of_isIso (underlyingModuleMap φ) U

end AlgebraSheaf

variable {X Y : AlgebraicSpaces B S hS}

/-- The sections over `d.U` of an $\mathcal{O}_Y$-module, as a module over the regular functions on
`d.V` by restriction of scalars. -/
@[instance_reducible]
def chartDiagramSectionModule (g : Y ⟶ X) (d : ChartDiagram B S hS Y.1 X.1 g.hom)
    (N : Modules.{u, u} B S hS Y.1 Y.2) :
    Module (chartRing B S hS X.1 X.2 d.V) (N.val.obj (op d.U)) :=
  Module.compHom _ (chartDiagramRestrict B S hS g d)

/-- The actions of the regular functions on `d.V` and on `d.U` on the sections over `d.U` of an
$\mathcal{O}_Y$-module are compatible. -/
theorem chartDiagramSection_isScalarTower (g : Y ⟶ X) (d : ChartDiagram B S hS Y.1 X.1 g.hom)
    (N : Modules.{u, u} B S hS Y.1 Y.2) :
    letI := chartDiagramAlgebra B S hS g d
    letI := chartDiagramSectionModule B S hS g d N
    IsScalarTower (chartRing B S hS X.1 X.2 d.V) (chartRing B S hS Y.1 Y.2 d.U)
      (N.val.obj (op d.U)) :=
  let _ := chartDiagramAlgebra B S hS g d
  let _ := chartDiagramSectionModule B S hS g d N
  IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)

end AlgebraicGeometry.Space

end
