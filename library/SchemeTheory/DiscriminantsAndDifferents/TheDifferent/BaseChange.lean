/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Different/TheDifferent/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatAlgebraBaseChange
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleFinite
public import SchemeTheory.DiscriminantsAndDifferents.TargetLocalization
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatBaseChange
public import SchemeTheory.DiscriminantsAndDifferents.DualizingBaseChange.Tower
public import SchemeTheory.DiscriminantsAndDifferents.SelfFactorization
public import Preliminaries.MoreOnAlgebra.Localization.Idempotent
public import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.FiniteOpenFactorizationExistence
public import Preliminaries.SheavesOnSpaces.Sheaves.Modules.ModuleGlueing.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiSeparated.LocalizedRestriction
public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic
public import Preliminaries.ModulesOnSites.Sheaf.CoherentIffFinitePresentation
public import SchemeTheory.Divisors.AssociatedPoints.SchemeTheoreticSupport
public import SchemeTheory.AlgebraicAndFormalGeometry.AlgebraizeAffine
public import SchemeTheory.PropertiesOfSchemes.FreeSections
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.LocalSections
public import Preliminaries.CommutativeAlgebra.Support.Basic

/-!
# Affine neighbourhoods in an open subset

Every point of a scheme lies in an affine open contained in a given open neighbourhood.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
open scoped AlgebraicGeometry TensorProduct

attribute [local implicit_reducible] SheafOfModules.unit PresheafOfModules.unit
  PresheafOfModules.presheaf TopCat.Sheaf structureSheafRing Scheme.Modules

universe u

namespace DCAG.Discriminant

attribute [local instance] algebraDualModule

/-! ### Affine neighbourhoods -/

section Gluing

/-- Every point of a scheme lies in an affine open contained in a given open neighbourhood. -/
theorem exists_affine_subset {Y : Scheme.{u}} (y : Y) (O : Y.Opens) (hy : y ∈ O) :
    ∃ V : Y.affineOpens, y ∈ V.1 ∧ V.1 ≤ O := by
  obtain ⟨-, ⟨V, hV, rfl⟩, hyV, hVO⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hy O.isOpen
  exact ⟨⟨V, hV⟩, hyV, hVO⟩

end Gluing

end DCAG.Discriminant

end
