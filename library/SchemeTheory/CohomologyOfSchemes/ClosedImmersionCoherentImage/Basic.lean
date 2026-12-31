/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedImmersionCoherentImage/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasqueModulesAreAcyclic
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.DerivedSectionsOfAPushforward
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative
public import SchemeTheory.CohomologyOfSchemes.SheafOfModulesEnoughInjectives
public import SchemeTheory.CohomologyOfSchemes.CoherentSubquotients.Basic
public import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionTFAE.Basic

/-!
# Direct images of the structure sheaf and of ideals along a closed immersion

Let `i : W ⟶ X` be a closed immersion.

## Main definitions

* `AlgebraicGeometry.ClosedImmersionCoherentImage.unitToPushforwardUnit`: the morphism `𝒪_X ⟶ i_*
  𝒪_W`.

## Main results

* `AlgebraicGeometry.ClosedImmersionCoherentImage.epi_unitToPushforwardUnit`: this morphism is an
  epimorphism.
* `AlgebraicGeometry.ClosedImmersionCoherentImage.isCoherent_pushforward_unit`: if `X` is locally
  Noetherian, `i_* 𝒪_W` is coherent.
* `AlgebraicGeometry.ClosedImmersionCoherentImage.isCoherent_pushforward_ideal`: if `X` is locally
  Noetherian and `I` is a quasi-coherent ideal of `𝒪_W`, then `i_* I` is coherent.

## References

* [Stacks Project, Tag 01Y6](https://stacks.math.columbia.edu/tag/01Y6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.ClosedImmersionCoherentImage

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules
attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules.Hom

variable {W X : Scheme.{u}} (i : W ⟶ X)

/-- The morphism `𝒪_X ⟶ i_* 𝒪_W` of a morphism of schemes `i : W ⟶ X`. -/
noncomputable def unitToPushforwardUnit :
    SheafOfModules.unit X.ringCatSheaf ⟶
      (Scheme.Modules.pushforward i).obj (SheafOfModules.unit W.ringCatSheaf) :=
  SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom

/-- For a closed immersion `i : W ⟶ X`, the morphism `𝒪_X ⟶ i_* 𝒪_W` is an epimorphism. -/
theorem epi_unitToPushforwardUnit [IsClosedImmersion i] : Epi (unitToPushforwardUnit i) :=
  DCAG.AlgebraicGeometry.ClosedImmersionTFAE.epi_unitToPushforwardObjUnit_of_isClosedImmersion i

/-- The direct image of the structure sheaf along an affine morphism is quasi-coherent. -/
theorem isQuasicoherent_pushforward_unit [IsAffineHom i] :
    ((Scheme.Modules.pushforward i).obj (SheafOfModules.unit W.ringCatSheaf)).IsQuasicoherent :=
  @DCAG.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom
    _ _ i (SheafOfModules.unit W.ringCatSheaf) ‹_›
    (DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit W)

/-- The direct image of the structure sheaf along a closed immersion into a locally Noetherian
scheme is coherent. -/
theorem isCoherent_pushforward_unit [IsLocallyNoetherian X] [IsClosedImmersion i] :
    ((Scheme.Modules.pushforward i).obj (SheafOfModules.unit W.ringCatSheaf)).IsCoherent :=
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian i
  have : (SheafOfModules.unit W.ringCatSheaf).IsCoherent :=
    DCAG.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent W
  DCAG.AlgebraicGeometry.FiniteDirectImageCoherent.isCoherent_pushforward_of_isFinite i _

/-- A quasi-coherent ideal on a closed subscheme of a locally Noetherian scheme is coherent. -/
theorem isCoherent_ideal [IsLocallyNoetherian X] [IsClosedImmersion i]
    (I : (SheafOfModules.unit W.ringCatSheaf).Submodule) [I.toSheafOfModules.IsQuasicoherent] :
    I.toSheafOfModules.IsCoherent := by
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian i
  have : (SheafOfModules.unit W.ringCatSheaf).IsCoherent :=
    DCAG.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent W
  have : Mono I.ι := SheafOfModules.Submodule.instMonoι I
  exact DCAG.AlgebraicGeometry.CoherentSubquotients.isCoherent_of_mono I.ι

/-- The direct image of a quasi-coherent ideal along a closed immersion into a locally Noetherian
scheme is coherent. -/
theorem isCoherent_pushforward_ideal [IsLocallyNoetherian X] [IsClosedImmersion i]
    (I : (SheafOfModules.unit W.ringCatSheaf).Submodule) [I.toSheafOfModules.IsQuasicoherent] :
    ((Scheme.Modules.pushforward i).obj I.toSheafOfModules).IsCoherent :=
  have := isCoherent_ideal i I
  DCAG.AlgebraicGeometry.FiniteDirectImageCoherent.isCoherent_pushforward_of_isFinite i
    I.toSheafOfModules

end AlgebraicGeometry.ClosedImmersionCoherentImage

end
