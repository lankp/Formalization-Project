/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleTensorInstances.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CohomologyOnSites.TorAmplitude.LocallyFiniteTorDimension

/-!
# The tensor product of modules on the small étale site: instances

The tensor product of modules on the small étale site of an algebraic space, and on its slices, is
additive in both variables, and the total tensor complexes exist.

## Implementation notes

The structure sheaf of a slice over $U$ has three forms: that of the localized ringed site, the
slice of the sheaf of rings, and the sheaf of rings of the slice. An instance is stated for each
form in which it is used.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The modules on an algebraic space have binary biproducts. -/
instance smallEtaleRingedSite_hasBinaryBiproducts_modules :
    HasBinaryBiproducts (Modules.{u, u} B S hS F hF) :=
  @Abelian.hasBinaryBiproducts _ _ (SheafOfModules.instAbelian _)

/-- The tensor product of modules on an algebraic space is additive in the first variable. -/
instance smallEtaleRingedSite_sheafTensor_additive :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      (smallEtaleRingedSite B S hS F hF).O).Additive :=
  DCAG.SheafOfModules.Tensor.sheafTensor_additive.{u + 1, u, u, u, u}
    (J := (smallEtaleRingedSite B S hS F hF).J) (smallEtaleRingedSite B S hS F hF).O

/-- The tensor product of modules on an algebraic space is additive in the second variable. -/
instance smallEtaleRingedSite_sheafTensor_obj_additive (M : Modules.{u, u} B S hS F hF) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      (smallEtaleRingedSite B S hS F hF).O).obj M).Additive :=
  DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{u + 1, u, u, u, u}
    (J := (smallEtaleRingedSite B S hS F hF).J) (smallEtaleRingedSite B S hS F hF).O M

/-- The total tensor complex of two complexes of modules on an algebraic space exists. -/
instance smallEtaleRingedSite_hasMapBifunctor_sheafTensor
    (K L : CochainComplex (Modules.{u, u} B S hS F hF) ℤ) :
    HomologicalComplex.HasMapBifunctor K L
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        (smallEtaleRingedSite B S hS F hF).O) (ComplexShape.up ℤ) :=
  DCAG.SheafOfModules.Tensor.hasMapBifunctor_sheafTensor
    (J := (smallEtaleRingedSite B S hS F hF).J) (smallEtaleRingedSite B S hS F hF).O K L

/-- The modules on the localized ringed site over $U$ form an abelian category. -/
instance (priority := high) smallEtaleRingedSite_over_abelian
    (U : (smallEtaleRingedSite B S hS F hF).C) :
    Abelian (RingedSite.Modules.{u + 1, u, u} ((smallEtaleRingedSite B S hS F hF).over U)) :=
  SheafOfModules.instAbelian _

/-- The modules over the slice of the sheaf of rings over $U$ form an abelian category. -/
instance (priority := high) smallEtaleRingedSite_over_abelian'
    (U : (smallEtaleRingedSite B S hS F hF).C) :
    Abelian (SheafOfModules.{u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O).over U)) :=
  SheafOfModules.instAbelian _

/-- The modules over the sheaf of rings of the slice over $U$ form an abelian category. -/
instance (priority := high) smallEtaleRingedSite_over_abelian''
    (U : (smallEtaleRingedSite B S hS F hF).C) :
    Abelian (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf ((smallEtaleRingedSite B S hS F hF).O.over U))) :=
  SheafOfModules.instAbelian _

/-- The modules on the localized ringed site over $U$ have binary biproducts. -/
instance smallEtaleRingedSite_over_hasBinaryBiproducts_modules
    (U : (smallEtaleRingedSite B S hS F hF).C) :
    HasBinaryBiproducts
      (RingedSite.Modules.{u + 1, u, u} ((smallEtaleRingedSite B S hS F hF).over U)) :=
  @Abelian.hasBinaryBiproducts _ _ (SheafOfModules.instAbelian _)

/-- The tensor product of modules on the localized ringed site over $U$ is additive in the first
variable. -/
instance smallEtaleRingedSite_over_sheafTensor_additive
    (U : (smallEtaleRingedSite B S hS F hF).C) :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      ((smallEtaleRingedSite B S hS F hF).over U).O).Additive :=
  DCAG.SheafOfModules.Tensor.sheafTensor_additive.{u + 1, u, u, u, u}
    (J := ((smallEtaleRingedSite B S hS F hF).over U).J)
    ((smallEtaleRingedSite B S hS F hF).over U).O

/-- The tensor product of modules on the localized ringed site over $U$ is additive in the second
variable. -/
instance smallEtaleRingedSite_over_sheafTensor_obj_additive
    (U : (smallEtaleRingedSite B S hS F hF).C)
    (M : RingedSite.Modules.{u + 1, u, u} ((smallEtaleRingedSite B S hS F hF).over U)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      ((smallEtaleRingedSite B S hS F hF).over U).O).obj M).Additive :=
  DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{u + 1, u, u, u, u}
    (J := ((smallEtaleRingedSite B S hS F hF).over U).J)
    ((smallEtaleRingedSite B S hS F hF).over U).O M

/-- The total tensor complex of two complexes of modules on the localized ringed site over $U$
exists. -/
instance smallEtaleRingedSite_over_hasMapBifunctor_sheafTensor
    (U : (smallEtaleRingedSite B S hS F hF).C)
    (K L : CochainComplex
      (RingedSite.Modules.{u + 1, u, u} ((smallEtaleRingedSite B S hS F hF).over U)) ℤ) :
    HomologicalComplex.HasMapBifunctor K L
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ((smallEtaleRingedSite B S hS F hF).over U).O) (ComplexShape.up ℤ) :=
  DCAG.SheafOfModules.Tensor.hasMapBifunctor_sheafTensor
    (J := ((smallEtaleRingedSite B S hS F hF).over U).J)
    ((smallEtaleRingedSite B S hS F hF).over U).O K L

/-- The tensor product of modules over the sheaf of rings of the slice over $U$ is additive in the
first variable. -/
instance smallEtaleRingedSite_O_over_sheafTensor_additive
    (U : (smallEtaleRingedSite B S hS F hF).C) :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      ((smallEtaleRingedSite B S hS F hF).O.over U)).Additive :=
  smallEtaleRingedSite_over_sheafTensor_additive B S hS F hF U

/-- The tensor product of modules over the sheaf of rings of the slice over $U$ is additive in the
second variable. -/
instance smallEtaleRingedSite_O_over_sheafTensor_obj_additive
    (U : (smallEtaleRingedSite B S hS F hF).C)
    (M : SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf ((smallEtaleRingedSite B S hS F hF).O.over U))) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      ((smallEtaleRingedSite B S hS F hF).O.over U)).obj M).Additive :=
  smallEtaleRingedSite_over_sheafTensor_obj_additive B S hS F hF U M

/-- The total tensor complex of two complexes of modules over the sheaf of rings of the slice over
$U$ exists. -/
instance smallEtaleRingedSite_O_over_hasMapBifunctor_sheafTensor
    (U : (smallEtaleRingedSite B S hS F hF).C)
    (K L : CochainComplex (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf ((smallEtaleRingedSite B S hS F hF).O.over U))) ℤ) :
    HomologicalComplex.HasMapBifunctor K L
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ((smallEtaleRingedSite B S hS F hF).O.over U)) (ComplexShape.up ℤ) :=
  smallEtaleRingedSite_over_hasMapBifunctor_sheafTensor B S hS F hF U K L

end AlgebraicGeometry.Space
