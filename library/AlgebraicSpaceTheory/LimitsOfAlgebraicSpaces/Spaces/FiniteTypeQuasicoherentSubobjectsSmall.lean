/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteTypeQuasicoherentSubobjectsSmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentExtension
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjectsQcqs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InductionPrinciple.EnlargementInduction
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionFinite

/-!
# The finite type quasi-coherent submodules of a module form an essentially small category

The category of finite type quasi-coherent submodules of an `𝒪_X`-module on an algebraic space is
essentially small.

## Main results

* `AlgebraicGeometry.Space.essentiallySmall_finiteTypeQuasicoherentSubobject`: the finite type
  quasi-coherent submodules of an `𝒪_X`-module form an essentially small category.

## References

* [Stacks Project, Tag 0829](https://stacks.math.columbia.edu/tag/0829)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

/-- In a Grothendieck abelian category every full subcategory of the subobjects of an object is
essentially small. -/
theorem essentiallySmall_fullSubcategory_subobject.{v, w} {C : Type v} [Category.{w} C]
    [Abelian C] [IsGrothendieckAbelian.{u} C] {F : C} (P : ObjectProperty (Subobject F)) :
    EssentiallySmall.{u} P.FullSubcategory := by
  have : ObjectProperty.Small.{u} P := inferInstance
  infer_instance

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)

/-- The finite type quasi-coherent submodules of an `𝒪_X`-module form an essentially small category.
-/
theorem essentiallySmall_finiteTypeQuasicoherentSubobject (F : Modules.{u, u} B S hS X hX) :
    EssentiallySmall.{u} (FiniteTypeQuasicoherentSubobject B S hS X hX F) := by
  have hes : EssentiallySmall.{u} (smallEtaleRingedSite B S hS X hX).C := by
    change EssentiallySmall.{u} (SmallEtale B S hS X)
    infer_instance
  have _ : IsGrothendieckAbelian.{u} (Modules.{u, u} B S hS X hX) :=
    SheafOfModules.isGrothendieckAbelian_of_essentiallySmall _
  exact essentiallySmall_fullSubcategory_subobject _

end AlgebraicGeometry.Space
