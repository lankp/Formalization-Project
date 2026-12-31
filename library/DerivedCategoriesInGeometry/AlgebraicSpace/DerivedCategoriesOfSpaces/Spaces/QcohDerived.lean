/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentDerivedPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; split in two; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Adjunction.Additive
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCokernels

/-!
# The derived category with quasi-coherent cohomology
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Having quasi-coherent cohomology sheaves, as a property of objects of `D(𝒪_Y)`. -/
abbrev QcohDerived (Y : AlgebraicSpaces B S hS) :
    ObjectProperty (DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2)) :=
  DerivedCategoryB.derivedCategoryB
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)))

/-- A cochain complex has quasi-coherent cohomology sheaves exactly when its image in the derived
category lies in `D_QCoh`. -/
theorem qcohDerived_Q_obj_iff {Y : AlgebraicSpaces B S hS}
    (K : CochainComplex (Modules.{u, u} B S hS Y.1 Y.2) ℤ) :
    QcohDerived B S hS Y (DerivedCategory.Q.obj K) ↔
      ∀ q : ℤ, (K.homology q).IsQuasicoherentOnSite :=
  ⟨fun h q => SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((DerivedCategory.homologyFunctorFactors _ q).app K) (h q),
    fun h q => SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((DerivedCategory.homologyFunctorFactors _ q).app K).symm (h q)⟩

end AlgebraicGeometry.Space

end
