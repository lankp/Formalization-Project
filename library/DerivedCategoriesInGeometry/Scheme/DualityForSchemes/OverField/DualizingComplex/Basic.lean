/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OverField.DualizingComplex.Defs
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.DualizingModuleOverFieldNagata
import Preliminaries.MoreOnAlgebra.DerivedCategory.Bridge.Basic

/-!
# The complex $f^!\mathcal{O}_{\operatorname{Spec}(k)}$ is dualizing
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits DCAG.Duality TopologicalSpace

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.FieldKernels

variable {k : Type u} [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))
  [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]

/-- The complex $f^!\mathcal{O}_{\operatorname{Spec}(k)}$ is a dualizing complex. -/
theorem isDualizingComplex_dualizingComplex [IsLocallyNoetherian Z] :
    IsDualizingComplex (dualizingComplex f) := by
  let hp := isFiniteTypeOverNoetherian_of_field f
  let ωS := derivedStructureSheafPlus (Spec (.of k))
  let 𝒦 := NormalizedOnOpens.ofShriek UpperShriek.nagata hp (isShriekable_of_field f) ωS
  obtain ⟨h, hu⟩ := isDualizingComplex_normalizedDualizingComplex_of_field k f
  obtain ⟨e, -⟩ := (hu 𝒦).exists
  have h' : @IsDualizingComplex Z _ (Scheme.Modules.hasDerivedCategory Z) 𝒦.complex.obj.obj :=
    @isDualizingComplex_of_iso Z _ (Scheme.Modules.hasDerivedCategory Z) _ _
      ((ObjectProperty.ι _ ⋙ ObjectProperty.ι _).mapIso e) h
  let c := DCAG.DerivedModel.schemeModulesComparison Z
  refine (isDualizingComplex_modelEquiv_iff (HasDerivedCategory.standard _)
    (Scheme.Modules.hasDerivedCategory Z) _).1 ?_
  exact @isDualizingComplex_of_iso Z _ (Scheme.Modules.hasDerivedCategory Z) _ _
    ((c.counitIso.app _).symm ≪≫
      (Scheme.Modules.schemeModulesComparisonFunctorIso Z).app (dualizingComplex f)) h'

end DCAG.FieldKernels
