/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/Relative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherentObjects
public import Preliminaries.CohomologyOnSites.TorAmplitude.LocallyFiniteTorDimension
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.ConstructionsOfSchemes.QcohOverAlgebra.RestrictScalars

/-!
# Relatively perfect complexes on algebraic spaces

Let `f : X ⟶ Y` be a morphism of algebraic spaces that is flat and locally of finite presentation.
An object of `D(𝒪_X)` is perfect relative to `Y` if it is pseudo-coherent and, as an object of
`D(f⁻¹𝒪_Y)`, locally has finite Tor dimension.

## Main definitions

* `inverseImageRingedSite`: the small étale site of `X` with the sheaf of rings `f⁻¹𝒪_Y`.
* `derivedScalarRestriction`: the restriction of scalars `D(𝒪_X) ⥤ D(f⁻¹𝒪_Y)`.
* `IsPerfectRelativeTo`: the objects of `D(𝒪_X)` that are perfect relative to `Y`, for a given
  family of derived tensor products.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0DKN
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPushforward

namespace AlgebraicGeometry.Space

universe u d e

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- The small étale site of `X` with the inverse image `f⁻¹𝒪_Y` of the structure sheaf of `Y`, for a
morphism `f : X ⟶ Y`. -/
abbrev inverseImageRingedSite (f : X ⟶ Y) : RingedSite.{u + 1, u, u} where
  C := (smallEtaleRingedSite B S hS X.1 X.2).C
  J := (smallEtaleRingedSite B S hS X.1 X.2).J
  O := (inverseImageCommRingFunctor (smallEtaleRingedToposHom B S hS f).toToposHom).obj
    (smallEtaleRingedTopos B S hS Y).O

/-- The map `f⁻¹𝒪_Y ⟶ 𝒪_X` of sheaves of rings on the small étale site of `X`. -/
@[implicit_reducible]
def inverseImageStructureMap (f : X ⟶ Y) :
    (DCAG.SheafOfModules.Tensor.ringSheaf (inverseImageRingedSite B S hS f).O) ⟶
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) :=
  (smallEtaleRingedToposModulesHom B S hS f).fSharpInverseImage

/-- The restriction of scalars from `𝒪_X`-modules to `f⁻¹𝒪_Y`-modules. -/
abbrev scalarRestriction (f : X ⟶ Y) :
    Modules.{u, u} B S hS X.1 X.2 ⥤
      RingedSite.Modules.{u + 1, u, u} (inverseImageRingedSite B S hS f) :=
  SheafOfModules.restrictScalars.{u} (inverseImageStructureMap B S hS f)

variable (f : X ⟶ Y)
    [HasDerivedCategory.{d} (Modules.{u, u} B S hS X.1 X.2)]
    [HasDerivedCategory.{e} (RingedSite.Modules.{u + 1, u, u} (inverseImageRingedSite B S hS f))]

/-- The restriction of scalars `D(𝒪_X) ⥤ D(f⁻¹𝒪_Y)`. -/
@[implicit_reducible]
def derivedScalarRestriction :
    DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
      RingedSite.DerivedModules.{u + 1, u, u, e} (inverseImageRingedSite B S hS f) :=
  (scalarRestriction B S hS f).mapDerivedCategory

/-- The functor `derivedScalarRestriction` is given on complexes by the restriction of scalars of
each term. -/
@[implicit_reducible]
def derivedScalarRestrictionFactors :
    DerivedCategory.Q ⋙ derivedScalarRestriction B S hS f ≅
      (scalarRestriction B S hS f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q :=
  (scalarRestriction B S hS f).mapDerivedCategoryFactors

/-- The restriction of scalars `D(𝒪_X) ⥤ D(f⁻¹𝒪_Y)` commutes with shifts. -/
instance instCommShiftDerivedScalarRestriction :
    (derivedScalarRestriction B S hS f).CommShift ℤ := by
  dsimp only [derivedScalarRestriction]
  infer_instance

/-- The restriction of scalars `D(𝒪_X) ⥤ D(f⁻¹𝒪_Y)` is triangulated. -/
instance derivedScalarRestriction_isTriangulated :
    (derivedScalarRestriction B S hS f).IsTriangulated := by
  dsimp only [derivedScalarRestriction]
  infer_instance

variable
    [∀ U : (smallEtaleRingedSite B S hS X.1 X.2).C,
      HasSheafify ((smallEtaleRingedSite B S hS X.1 X.2).J.over U) AddCommGrpCat.{u}]
    [∀ U : (smallEtaleRingedSite B S hS X.1 X.2).C,
      ((smallEtaleRingedSite B S hS X.1 X.2).J.over U).HasSheafCompose
        (forget₂ RingCat.{u} AddCommGrpCat.{u})]

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat
  RingedSite.sliceRestrictionPreservesFiniteLimits
  RingedSite.sliceRestrictionPreservesFiniteColimits

variable
    [∀ U : (inverseImageRingedSite B S hS f).C,
      HasDerivedCategory.{e}
        (RingedSite.Modules.{u + 1, u, u} ((inverseImageRingedSite B S hS f).over U))]

attribute [local instance] RingedSite.sliceHasDerivedCategory
  DCAG.SheafOfModules.DerivedTensorProduct.sliceDerived

variable
    [∀ U : (inverseImageRingedSite B S hS f).C,
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ((inverseImageRingedSite B S hS f).over U).O).Additive]
    [∀ (U : (inverseImageRingedSite B S hS f).C) M,
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ((inverseImageRingedSite B S hS f).over U).O).obj M).Additive]
    [∀ (U : (inverseImageRingedSite B S hS f).C)
        (K L : CochainComplex
          (RingedSite.Modules.{u + 1, u, u} ((inverseImageRingedSite B S hS f).over U)) ℤ),
      HomologicalComplex.HasMapBifunctor K L
        (DCAG.SheafOfModules.Tensor.sheafTensor
          ((inverseImageRingedSite B S hS f).over U).O) (ComplexShape.up ℤ)]

attribute [local instance] DCAG.SheafOfModules.DerivedTensorProduct.sliceTensorAdditive
  DCAG.SheafOfModules.DerivedTensorProduct.sliceTensorObjAdditive
  DCAG.SheafOfModules.DerivedTensorProduct.sliceHasMapBifunctor

/-- Let `f : X ⟶ Y` be a morphism of algebraic spaces that is flat and locally of finite
presentation. An object `E` of `D(𝒪_X)` is perfect relative to `Y` if it is pseudo-coherent and, as
an object of `D(f⁻¹𝒪_Y)`, locally has finite Tor dimension. The Tor dimension on the slice over `U`
is that of the derived tensor product `T U`. The conditions on `f` do not enter the property. -/
@[stacks 0DKN]
abbrev IsPerfectRelativeTo
    (_hflat : IsFlat B S hS f.hom)
    (_hlfp : IsLocallyOfFinitePresentation B S hS f.hom)
    (T : ∀ U : (inverseImageRingedSite B S hS f).C,
      DCAG.SheafOfModules.DerivedTensorProduct.{u + 1, u, u, e}
        ((inverseImageRingedSite B S hS f).over U))
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) : Prop :=
  (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherent E ∧
    DCAG.SheafOfModules.DerivedTensorProduct.LocallyHasFiniteTorDimension T
      ((derivedScalarRestriction B S hS f).obj E)

end AlgebraicGeometry.Space

end
