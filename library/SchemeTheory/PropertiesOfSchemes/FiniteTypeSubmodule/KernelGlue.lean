/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteTypeSubmodule/KernelGlue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import SchemeTheory.Schemes.QcohLimits.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeExtension
public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjectAffine
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Locality
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.SliceRestriction
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.PresentationDescent
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.BasicOpenLocalization
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.Pushforward

/-!
# The two-chart case of the finite type extension lemma

-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.FiniteTypeSubmodule

/-! ### Two generalities about kernels and cokernels -/

section Generalities

variable {C : Type*} [Category C] [Limits.HasZeroMorphisms C]

/-- The cokernel of an epimorphism is a zero object. -/
theorem isZero_cokernel_of_epi [HasZeroObject C] {A B : C} (g : A ⟶ B) [Epi g] [HasCokernel g] :
    IsZero (cokernel g) := by
  have hπ : cokernel.π g = 0 := by
    rw [← cancel_epi g, cokernel.condition, comp_zero]
  have hid : 𝟙 (cokernel g) = 0 := by
    rw [← cancel_epi (cokernel.π g), Category.comp_id, hπ, comp_zero]
  exact IsZero.of_iso (isZero_zero C) ((idZeroEquivIsoZero _) hid)

end Generalities

/-! ### Sections of a module which vanishes on an open -/

/-- The sections of a zero module over any open vanish. -/
theorem subsingleton_sections_of_isZero {X : Scheme.{u}} {M : X.Modules} (h : IsZero M)
    (U : X.Opens) : Subsingleton Γ(M, U) := by
  have hid : Scheme.Modules.Hom.app (𝟙 M) U = Scheme.Modules.Hom.app (0 : M ⟶ M) U :=
    congrArg (fun φ : M ⟶ M => Scheme.Modules.Hom.app φ U) (h.eq_zero_of_tgt (𝟙 M))
  have hzero : ∀ z : Γ(M, U), z = 0 := by
    intro z
    simpa using congrArg (fun k : Γ(M, U) ⟶ Γ(M, U) => k.hom z) hid
  exact ⟨fun x y => by rw [hzero x, hzero y]⟩

end DCAG.AlgebraicGeometry.FiniteTypeSubmodule

end
