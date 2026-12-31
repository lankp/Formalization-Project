/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModelLinear.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleEquiUniverseModel
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.DerivedCategories.StrictlyPerfectRestrictionOfLE
public import Preliminaries.DifferentialGradedAlgebra.DifferentialGraded.HomRepresentation
public import Preliminaries.ModulesOnSites.GlobalSmulFunctoriality
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# Linear structures across the equi-universe model of the small étale site

Let `X` be an algebraic space and `Y` the equi-universe model of its small étale ringed site
(`AlgebraicGeometry.Space.smallEtaleModelRingedSite`), with the equivalence
`e : Mod(𝒪_X) ≌ Mod(𝒪_Y)` (`AlgebraicGeometry.Space.modulesEquivModelModules`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite DCAG.Cohomology.SiteModules
open scoped IsMulCommutative

universe u

namespace DCAG.SheafOfModules

universe w u₁ v₁ u₂ v₂

/-- A sheaf of rings with commutative sections stays so after reindexing along an equivalence of
sites. -/
instance isMulCommutative_reindexRing {C : Type u₁} [Category.{v₁} C] {C' : Type u₂}
    [Category.{v₂} C'] {J : GrothendieckTopology C} (J' : GrothendieckTopology C') (e : C' ≌ C)
    [e.functor.IsContinuous J' J] (R : Sheaf J RingCat.{w}) [∀ X, IsMulCommutative (R.obj.obj X)]
    (X : C'ᵒᵖ) : IsMulCommutative ((reindexRing J' e R).obj.obj X) :=
  inferInstanceAs (IsMulCommutative (R.obj.obj (op (e.functor.obj X.unop))))

end DCAG.SheafOfModules

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The sections of the structure sheaf of the small étale ringed site are commutative. -/
instance (X : (smallEtaleRingedSite B S hS F hF).Cᵒᵖ) :
    IsMulCommutative ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS F hF).O).obj.obj X) :=
  ⟨⟨fun a b ↦ mul_comm (G := (smallEtaleRingedSite B S hS F hF).O.obj.obj X) a b⟩⟩

/-- The sections of the structure sheaf of the equi-universe model are commutative. -/
instance (X : (smallEtaleModelRingedSite B S hS F hF).Cᵒᵖ) :
    IsMulCommutative ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleModelRingedSite B S hS F hF).O).obj.obj X) :=
  ⟨⟨fun a b ↦ mul_comm (G := (smallEtaleModelRingedSite B S hS F hF).O.obj.obj X) a b⟩⟩

variable {A : Type*} [CommRing A]
  (θ : A →+* GlobalSectionRing
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))

/-- The model equivalence is additive. -/
instance modulesEquivModelModules_functor_additive :
    (modulesEquivModelModules B S hS F hF).functor.Additive where
  map_add := by intros; ext; rfl

/-- The tensor product of modules on the model is additive in its first variable. -/
instance modelSheafTensorAdditive :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (smallEtaleModelRingedSite B S hS F hF).O).Additive :=
  DCAG.SheafOfModules.Tensor.sheafTensor_additive.{u, u, u, u, u}
    (J := (smallEtaleModelRingedSite B S hS F hF).J) (smallEtaleModelRingedSite B S hS F hF).O

/-- The tensor product of modules on the model is additive in its second variable. -/
instance modelSheafTensorObjAdditive (M : SheafOfModules.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleModelRingedSite B S hS F hF).O)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (smallEtaleModelRingedSite B S hS F hF).O).obj M).Additive :=
  DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{u, u, u, u, u}
    (J := (smallEtaleModelRingedSite B S hS F hF).J) (smallEtaleModelRingedSite B S hS F hF).O M

/-- Modules on the model have colimits indexed by small types. -/
theorem modelModules_hasColimitsOfSize :
    HasColimitsOfSize.{0, 0} (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleModelRingedSite B S hS F hF).O)) :=
  hasColimitsOfSizeShrink.{0, 0, u, u} _

/-- The total complexes of the tensor product of two complexes of modules on the model exist. -/
instance modelHasMapBifunctor (K₁ K₂ : HomologicalComplex (SheafOfModules.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleModelRingedSite B S hS F hF).O))
      (ComplexShape.up ℤ)) :
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor
      (smallEtaleModelRingedSite B S hS F hF).O) (ComplexShape.up ℤ) :=
  fun _ ↦ @HasColimitsOfShape.has_colimit _ _ _ _
    (@HasColimitsOfSize.has_colimits_of_shape _ _
      (modelModules_hasColimitsOfSize B S hS F hF) _ _) _

end AlgebraicGeometry.Space
