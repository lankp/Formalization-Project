/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/ClosedSubschemeQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.SubobjectSubmodule
public import SchemeTheory.CohomologyOfSchemes.InjectiveQcoh.IdealPowerQuasicoherent
public import Mathlib.Topology.Sheaves.Flasque
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.IdealPowerQuasicoherent
public import SchemeTheory.Divisors.AlgebraicGeometry.RegularImmersion.Basic
public import SchemeTheory.PropertiesOfSchemes.IdealSheafDataSubmodule

/-!
# The structure sheaf of a closed subscheme as a quotient

For an ideal sheaf `I` on a scheme `X` with closed subscheme `ι : V(I) ⟶ X`, the map
`𝒪_X ⟶ ι_* 𝒪_{V(I)}` is an epimorphism with kernel `I`.

## Main definitions

* `DCAG.ClosedSubscheme.structureSheafProjection`: the map
* `DCAG.ClosedSubscheme.unitSubmoduleIsoKernel`: its kernel is `I`

## Main results

* `DCAG.ClosedSubscheme.epi_structureSheafProjection`

## Implementation notes

`X.Modules` and `SheafOfModules X.ringCatSheaf` have separate category instances, so the category is
named as `(C := X.Modules)`.

## References

* [Stacks Project, Tag 01R8](https://stacks.math.columbia.edu/tag/01R8)
* [Stacks Project, Tag 08M3](https://stacks.math.columbia.edu/tag/08M3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.mono_submodule_ι
  DCAG.Algebraization.sectionsModuleΓ DCAG.Algebraization.sectionsModuleΓSheaf
  DCAG.Algebraization.sectionsSMulCommClassΓ

namespace DCAG.ClosedSubscheme

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The map `𝒪_X ⟶ ι_* 𝒪_{V(I)}` to the structure sheaf of the closed subscheme of `I`. It is an
abbreviation for `SheafOfModules.unitToPushforwardObjUnit`, whose lemmas apply. -/
abbrev structureSheafProjection :
    (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶
      (Scheme.Modules.pushforward I.subschemeι).obj
        (SheafOfModules.unit I.subscheme.ringCatSheaf) :=
  SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom

/-- The map `𝒪_X ⟶ ι_* 𝒪_{V(I)}` is locally surjective. -/
@[ega "I 4.1.7" "special case"]
theorem isLocallySurjective_structureSheafProjection :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map
        (structureSheafProjection I).val) := by
  constructor
  intro U s
  rw [Opens.mem_grothendieckTopology]
  intro x hx
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
  exact ⟨V, homOfLE hVU, I.subschemeι_app_surjective ⟨V, hV⟩ _, hxV⟩

/-- The map `𝒪_X ⟶ ι_* 𝒪_{V(I)}` is an epimorphism. -/
instance epi_structureSheafProjection : Epi (structureSheafProjection I) :=
  DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective _
    (isLocallySurjective_structureSheafProjection I)

/-- The ideal sheaf `I` is the kernel of `𝒪_X ⟶ ι_* 𝒪_{V(I)}`. -/
def unitSubmoduleIsoKernel :
    (I.unitSubmodule.toSheafOfModules : X.Modules) ≅
      kernel (C := X.Modules) (structureSheafProjection I) :=
  SheafOfModules.Submodule.kernelIso (structureSheafProjection I)

end DCAG.ClosedSubscheme
