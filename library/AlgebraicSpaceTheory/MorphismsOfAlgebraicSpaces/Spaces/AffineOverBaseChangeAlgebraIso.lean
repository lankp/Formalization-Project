/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineOverBaseChangeAlgebraIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.IsTensorProduct
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import Mathlib.CategoryTheory.Sites.Limits
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteAlgebraColimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.BoundedAffineAlgebraAntiEquivalence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DirectImageAlgebraFactorization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PushforwardAlgebraQcqs
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AlgebraSheafImageQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartDiagramIsoDetection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageAlgebraChartIdentification
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondence
public import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.FlatChangeOfRings
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AlgebraSheafUnderlyingModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import Preliminaries.ModulesOnSites.Sheaf.DirectImageRestrictScalars
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSourceModuleFMapCompDischarge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FittingIdealPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageAlgebraMorphism
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ImageSystemProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardQcqs
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentStructureSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback

/-!
# The base-change comparison of a direct-image algebra is an isomorphism

Let `g : Y ⟶ X` be a morphism of algebraic spaces over a scheme `S` contained in a big fppf
site `B`, and `Z` an algebraic space affine over `X` with base change `Z' = Y ×_X Z`.  This file
shows that the comparison of `𝒪_Y`-algebras

`g^* (f_* 𝒪_Z) ⟶ f'_* 𝒪_{Z'}`

of `AlgebraicGeometry.Space.affineOverBaseChangeAlgebraHom` is an isomorphism, and assembles the
comparisons into a natural isomorphism of functors on the algebraic spaces affine over `X`.

## Main results

* `AlgebraicGeometry.Space.AlgebraSheaf.isIso_of_bijective_affineChartDiagram`: a morphism of
  algebra sheaves on the small étale site of `Y` which is bijective over the source charts of
  the affine chart diagrams over `g` is an isomorphism.

## References

* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Detecting isomorphisms of algebra sheaves on affine chart diagrams -/

/-- An isomorphism of sheaves of modules is bijective on sections. -/
private theorem bijective_hom_val_app_of_isIso {C : Type*} [Category C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}} {M N : SheafOfModules.{u} R}
    (f : M ⟶ N) [IsIso f] (V : Cᵒᵖ) : Function.Bijective (f.val.app V).hom :=
  ConcreteCategory.bijective_of_isIso
    (((SheafOfModules.forget R ⋙ PresheafOfModules.evaluation _ V).map f))

namespace AlgebraSheaf

variable {X Y : AlgebraicSpaces B S hS}

/-- A morphism of algebra sheaves which is bijective on the sections over the source chart of
every affine chart diagram over `g` is an isomorphism. -/
theorem isIso_of_bijective_affineChartDiagram (g : Y ⟶ X)
    {A C : AlgebraSheaf.{u, u} B S hS Y.1 Y.2} (φ : A ⟶ C)
    (h : ∀ d : ChartDiagram B S hS Y.1 X.1 g.hom,
      IsAffine ((SmallEtale.toOver B S hS Y.1 ⋙ BigFppfOver.toScheme B S hS).obj d.U) →
      IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj d.V) →
        Function.Bijective (φ.right.hom.app (op d.U)).hom) :
    IsIso φ := by
  have hmod : IsIso (underlyingModuleMap φ) :=
    Space.isIso_of_bijective_affineChartDiagram B S hS g (underlyingModuleMap φ)
      fun d hU hV => h d hU hV
  exact isIso_of_bijective_right_app φ fun U =>
    bijective_hom_val_app_of_isIso (underlyingModuleMap φ) U

end AlgebraSheaf

/-! ### Bijectivity over an affine chart diagram -/

section ChartBijective

variable {X Y : AlgebraicSpaces B S hS}

/-- The `𝒪_X(d.V)`-module structure on the sections over `d.U` of an `𝒪_Y`-module, by
restriction of scalars along the vertical pullback of regular functions of a chart diagram `d`
over `g`. -/
@[instance_reducible]
def chartDiagramSectionModule (g : Y ⟶ X) (d : ChartDiagram B S hS Y.1 X.1 g.hom)
    (N : Modules.{u, u} B S hS Y.1 Y.2) :
    Module (chartRing B S hS X.1 X.2 d.V) (N.val.obj (op d.U)) :=
  Module.compHom _ (chartDiagramRestrict B S hS g d)

/-- The two scalar actions on the sections over `d.U` of an `𝒪_Y`-module are compatible. -/
theorem chartDiagramSection_isScalarTower (g : Y ⟶ X) (d : ChartDiagram B S hS Y.1 X.1 g.hom)
    (N : Modules.{u, u} B S hS Y.1 Y.2) :
    letI := chartDiagramAlgebra B S hS g d
    letI := chartDiagramSectionModule B S hS g d N
    IsScalarTower (chartRing B S hS X.1 X.2 d.V) (chartRing B S hS Y.1 Y.2 d.U)
      (N.val.obj (op d.U)) :=
  let _ := chartDiagramAlgebra B S hS g d
  let _ := chartDiagramSectionModule B S hS g d N
  IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)

end ChartBijective

end AlgebraicGeometry.Space

end
