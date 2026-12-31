/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentAbelian
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteAlgebraColimits
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.SpaceBaseDescentTensor
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DirectImageChartProjection
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ModulePullbackCompTranspose
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.BoundedAffineAlgebraAntiEquivalence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionIdealCorrespondence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforward
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionStructureMapSurjective
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DirectImageAlgebraModule
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PushforwardAlgebraQcqs
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmallEtaleKernelQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.BaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.InvertibleModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartDiagramCofinal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageRestrictionComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Glueing.FppfCovering
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardCompIsoSheafTransfer
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleSectionsInjective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.PseudoCoherentPullbackRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfDifferentialsComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import Mathlib.CategoryTheory.Sites.Limits
public import Preliminaries.Categories.Functor.ConjugateHom
public import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors
public import Preliminaries.DividedPowerAlgebra.Crystalline.BigSite.TrivialDividedPowers
public import Preliminaries.ModulesOnSites.IsoOfEq
public import Preliminaries.ModulesOnSites.ToposThickening.RestrictScalarsEssentialImage
public import SchemeTheory.MoreOnMorphisms.ThickeningMorphism.Stability
public import SchemeTheory.PicardSchemesOfCurves.Group

/-!
# The structure map of a morphism of algebraic spaces, and iterated inverse images

A morphism `f : Z ⟶ Y` of algebraic spaces has a structure map `𝒪_Y ⟶ f_*𝒪_Z`, adjoint to the
identification `f^*𝒪_Y ≅ 𝒪_Z`.  Both are compatible with composition, through the comparisons
`(f ≫ x)^*M ≅ f^*x^*M` and `x_*f_*N ≅ (f ≫ x)_*N`.

## Main definitions

* `AlgebraicGeometry.Space.structureModuleMap`: the structure map, as a linear map.
* `AlgebraicGeometry.Space.pullbackStructureModuleIso`: the identification `x^*𝒪_X ≅ 𝒪_Y`.

## Main results

* `AlgebraicGeometry.Space.structureModuleMap_comp`: the structure map of a composite.
* `AlgebraicGeometry.Space.modulePullbackCompInv_structureModule_comp`: the identification
  `x^*𝒪_X ≅ 𝒪_Y` for a composite.

## References

* [Stacks, Tags 03D7 and 03LU]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y Z : AlgebraicSpaces B S hS}

/-- The structure map `𝒪_Y ⟶ f_*𝒪_Z` of `f : Z ⟶ Y`, as a linear map: AxiomMath's
`pushforwardStructureProjection`, with target written as the direct image of `structureModule Z`. -/
def structureModuleMap (f : Z ⟶ Y) :
    structureModule Y ⟶ (modulePushforward B S hS f).obj (structureModule Z) :=
  pushforwardStructureProjection B S hS f

/-- On sections, the direct image along `g` of the structure map of `f`, followed by the comparison
of iterated direct images, is the homomorphism of the direct-image algebras given by `f`. -/
theorem modulePushforward_map_structureModuleMap_comp_val_app (f : X ⟶ Y) (g : Y ⟶ Z)
    (V : (SmallEtale B S hS Z.1)ᵒᵖ)
    (z : ((modulePushforward B S hS g).obj (structureModule Y)).val.obj V) :
    ((modulePushforwardCompIso B S hS f g).hom.app (structureModule X)).val.app V
      (((modulePushforward B S hS g).map (structureModuleMap f)).val.app V z) =
      (pushforwardAlgebraMap B S hS
          (Over.homMk f : Over.mk (f ≫ g) ⟶ Over.mk g)).right.hom.app V z := by
  refine (modulePushforwardCompIso_hom_app_val_app B S hS f g _ V _).trans ?_
  have h : pushforwardRingMap B S hS (Over.homMk f : Over.mk (f ≫ g) ⟶ Over.mk g) =
      pushforwardAlgMap B S hS f g := (pushforwardRingMap_eq B S hS _).trans (Category.comp_id _)
  have h' := fun w ↦ ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.hom.app V)
    (forgetRing_pushforwardAlgMap B S hS f g)) w
  refine Eq.trans ?_ ((h' z).symm.trans (congrArg (fun φ ↦ φ.hom.app V z) h).symm)
  rfl

/-- On sections, the structure map is the structure map of the direct-image algebra. -/
theorem structureModuleMap_val_app (x : Y ⟶ X) (V : (SmallEtale B S hS X.1)ᵒᵖ)
    (z : (structureModule X).val.obj V) :
    (structureModuleMap x).val.app V z =
      (pushforwardAlgebra B S hS (Over.mk x)).algebraMap V z :=
  (congrArg (fun φ ↦ (φ.hom.app V).hom z) (forgetCommRingSheaf_map_fSharp B S hS x)).symm

/-- The structure map of a composite is the composite of the structure maps. -/
theorem structureModuleMap_comp (f : Z ⟶ Y) (x : Y ⟶ X) :
    structureModuleMap (f ≫ x) = structureModuleMap x ≫
      (modulePushforward B S hS x).map (structureModuleMap f) ≫
        (modulePushforwardCompIso B S hS f x).hom.app (structureModule Z) := by
  refine (Category.id_comp _).symm.trans ?_
  refine SheafOfModules.comp_eq_comp_comp_of_val_app (𝟙 _) (structureModuleMap (f ≫ x))
    (structureModuleMap x) _ _ fun V z ↦ ?_
  refine Eq.trans ?_ (modulePushforward_map_structureModuleMap_comp_val_app f x V _).symm
  refine (structureModuleMap_val_app (f ≫ x) V z).trans ?_
  refine ((pushforwardAlgebraMap B S hS
    (Over.homMk f : Over.mk (f ≫ x) ⟶ Over.mk x)).comm V z).symm.trans ?_
  exact congrArg (fun w ↦ (pushforwardAlgebraMap B S hS
    (Over.homMk f : Over.mk (f ≫ x) ⟶ Over.mk x)).right.hom.app V w)
      (structureModuleMap_val_app x V z).symm

/-- The identification `x^*𝒪_X ≅ 𝒪_Y`: AxiomMath's `modulePullbackUnitIso`, between the structure
sheaves as modules. -/
def pullbackStructureModuleIso (x : Y ⟶ X) :
    (modulePullback B S hS x).obj (structureModule X) ≅ structureModule Y :=
  modulePullbackUnitIso B S hS x

/-- The identification `x^*𝒪_X ≅ 𝒪_Y` is adjoint to the structure map. -/
theorem homEquiv_pullbackStructureModuleIso_hom (x : Y ⟶ X) :
    (modulePullbackAdjunction B S hS x).homEquiv (structureModule X) (structureModule Y)
        (pullbackStructureModuleIso x).hom =
      structureModuleMap x :=
  homEquiv_modulePullbackUnitIso_hom B S hS x

/-- The adjoint of a morphism `(f ≫ x)^*M ⟶ f^*x^*M ⟶ f^*L ⟶ N`. -/
theorem homEquiv_modulePullbackCompInv_comp (f : Z ⟶ Y) (x : Y ⟶ X)
    (M : Modules.{u, u} B S hS X.1 X.2)
    {L : Modules.{u, u} B S hS Y.1 Y.2} (l : (modulePullback B S hS x).obj M ⟶ L)
    {N : Modules.{u, u} B S hS Z.1 Z.2} (k : (modulePullback B S hS f).obj L ⟶ N) :
    (modulePullbackAdjunction B S hS (f ≫ x)).homEquiv M N
        (modulePullbackCompInv B S hS f x M ≫ (modulePullback B S hS f).map l ≫ k) =
      (modulePullbackAdjunction B S hS x).homEquiv M L l ≫ (modulePushforward B S hS x).map
          ((modulePullbackAdjunction B S hS f).homEquiv L N k) ≫
        (modulePushforwardCompIso B S hS f x).hom.app N := by
  have h := homEquiv_modulePullbackCompIso_inv_comp B S hS f x
    ((modulePullbackAdjunction B S hS f).homEquiv L N k) l
  rwa [Equiv.symm_apply_apply] at h

/-- The identification `x^*𝒪_X ≅ 𝒪_Y` is compatible with composition. -/
theorem modulePullbackCompInv_structureModule_comp (f : Z ⟶ Y) (x : Y ⟶ X) :
    modulePullbackCompInv B S hS f x (structureModule X) ≫
      (modulePullback B S hS f).map (pullbackStructureModuleIso x).hom ≫
        (pullbackStructureModuleIso f).hom = (pullbackStructureModuleIso (f ≫ x)).hom := by
  apply ((modulePullbackAdjunction B S hS (f ≫ x)).homEquiv _ _).injective
  rw [homEquiv_modulePullbackCompInv_comp, homEquiv_pullbackStructureModuleIso_hom,
    homEquiv_pullbackStructureModuleIso_hom, homEquiv_pullbackStructureModuleIso_hom,
    structureModuleMap_comp]

/-- The comparison `(f ≫ x)^*M ⟶ f^*x^*M` is natural in `M`. -/
theorem map_comp_modulePullbackCompInv (f : Z ⟶ Y) (x : Y ⟶ X)
    {M N : Modules.{u, u} B S hS X.1 X.2} (φ : M ⟶ N) :
    (modulePullback B S hS (f ≫ x)).map φ ≫ modulePullbackCompInv B S hS f x N =
      modulePullbackCompInv B S hS f x M ≫
        (modulePullback B S hS f).map ((modulePullback B S hS x).map φ) :=
  (modulePullbackCompIso B S hS f x).inv.naturality φ

/-- The comparison `(f ≫ x)^*M ⟶ f^*x^*M` is natural in `M`, followed by further morphisms. -/
theorem map_comp_modulePullbackCompInv_comp (f : Z ⟶ Y) (x : Y ⟶ X)
    {M N : Modules.{u, u} B S hS X.1 X.2} (φ : M ⟶ N) {L : Modules.{u, u} B S hS Y.1 Y.2}
    (q : (modulePullback B S hS x).obj N ⟶ L) {L' : Modules.{u, u} B S hS Z.1 Z.2}
    (k : (modulePullback B S hS f).obj L ⟶ L') :
    (modulePullback B S hS (f ≫ x)).map φ ≫ modulePullbackCompInv B S hS f x N ≫
        (modulePullback B S hS f).map q ≫ k =
      modulePullbackCompInv B S hS f x M ≫
        (modulePullback B S hS f).map ((modulePullback B S hS x).map φ ≫ q) ≫ k := by
  rw [← Category.assoc, map_comp_modulePullbackCompInv, Category.assoc, ← Functor.map_comp_assoc]

end AlgebraicGeometry.Space
