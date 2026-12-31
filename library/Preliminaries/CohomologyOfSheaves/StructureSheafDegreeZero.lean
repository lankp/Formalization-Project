/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/StructureSheafDegreeZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Homology.SingleHomology
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.RingedSpaceComorphism
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType

/-!
# The comorphism of a closed immersion is an epimorphism

## Main results

* `AlgebraicGeometry.Scheme.Modules.epi_unitToPushforwardObjUnit`: for a closed immersion of
  schemes `i : Z ⟶ Y` the comorphism `𝒪_Y ⟶ i_*𝒪_Z` is an epimorphism of sheaves of modules.

## References

* [Stacks Project, Tag 0E2K](https://stacks.math.columbia.edu/tag/0E2K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

attribute [local instance] HasDerivedCategory.standard

/-- **The comorphism of a closed immersion of schemes is surjective, in the category of sheaves of
modules.** For a closed immersion `i : Z ⟶ Y` the canonical map `𝒪_Y ⟶ i_*𝒪_Z` is an
epimorphism of `𝒪_Y`-modules.

An epimorphism of sheaves of modules is a locally surjective morphism of the underlying presheaves
of abelian groups, and the map on sections of `SheafOfModules.unitToPushforwardObjUnit` is the map
on sections of the comorphism, whose local surjectivity is
`DCAG.ClosedImmersion.isLocallySurjective_c_toShHom`; the image sieves of
`CategoryTheory.Presheaf.imageSieve` are therefore the same sieves and the covering condition
transfers. -/
public theorem epi_unitToPushforwardObjUnit {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    [IsClosedImmersion i] :
    Epi (SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom) :=
  DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective _
    ⟨fun {V} s ↦ (DCAG.ClosedImmersion.isLocallySurjective_c_toShHom i).imageSieve_mem (U := V) s⟩

end AlgebraicGeometry.Scheme.Modules

end
