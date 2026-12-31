/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/SmallEtalePerfectForward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtalePseudoCoherentForward
public import Preliminaries.CohomologyOnSites.Perfect.PerfectnessAlongAnExactFunctor

/-!
# The pullback of a perfect object to the small étale site is perfect

Let `S` be a scheme and `ε : (S_étale, 𝒪) ⟶ (S_Zar, 𝒪_S)` the morphism of ringed sites.  If an
object `E` of `D(𝒪_S)` is perfect, then so is `ε^*E`.

## Main definitions

* `AlgebraicGeometry.SmallEtale.IsPerfectZariski`: `E` is perfect.
* `AlgebraicGeometry.SmallEtale.IsPerfectSmallEtale`: `ε^*E` is perfect.

## Main results

* `AlgebraicGeometry.SmallEtale.isPerfectSmallEtale_of_isPerfectZariski`

## References

* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
* [Stacks Project, Tag 08H8](https://stacks.math.columbia.edu/tag/08H8)
* [Stacks Project, Tag 08HG](https://stacks.math.columbia.edu/tag/08HG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u d d'

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  [HasDerivedCategory.{d}
    (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf S.zariskiRingedSite.O))]
  [HasDerivedCategory.{d'} (SheafOfModules.{u} (structureSheaf B S hS))]

/-- The object `E` of `D(𝒪_S)` is perfect on the small Zariski ringed site of `S`. -/
public abbrev IsPerfectZariski
    (E : DerivedCategory
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf S.zariskiRingedSite.O))) :
    Prop :=
  S.zariskiRingedSite.IsPerfect E

/-- The object `ε^*E` is perfect on the small étale site of `S`, where `ε^*` is the exact functor to
modules on the small étale site, applied to `E` in `D(𝒪_S)`. -/
public abbrev IsPerfectSmallEtale
    (E : DerivedCategory
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf S.zariskiRingedSite.O))) :
    Prop :=
  let associated :
      SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf S.zariskiRingedSite.O) ⥤
        SheafOfModules.{u} (structureSheaf B S hS) := associatedModuleOfSheaf B S hS
  letI : associated.Additive := additive_associatedModuleOfSheaf B S hS
  letI : PreservesFiniteLimits associated := preservesFiniteLimits_associatedModuleOfSheaf B S hS
  letI : PreservesFiniteColimits associated :=
    preservesFiniteColimits_associatedModuleOfSheaf B S hS
  (smallEtaleRingedSite B S hS).IsPerfect (associated.mapDerivedCategory.obj E)

/-- If `E` in `D(𝒪_S)` is perfect, then `ε^*E` is perfect. -/
@[stacks 08HG "(1) ⇒ (2)"]
public theorem isPerfectSmallEtale_of_isPerfectZariski
    (E : DerivedCategory
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf S.zariskiRingedSite.O)))
    (hE : IsPerfectZariski S E) :
    IsPerfectSmallEtale B S hS E := by
  let G : ∀ V : S.Opens, _ := fun V ↦ SheafOfModules.pullback.{u} (sliceStructureMap B S hS V)
  have hη : ∀ V : S.Opens, _ :=
    fun V ↦ asIso (SheafOfModules.pullbackObjUnitToUnit.{u} (sliceStructureMap B S hS V))
  exact RingedSite.isPerfect_mapDerivedCategory_of_hypotheses
    (X := smallEtaleRingedSite B S hS)
    (Y := S.zariskiRingedSite)
    (opensToSmallEtale B S hS) (associatedModuleOfSheaf B S hS)
    G
    (additive_associatedModuleOfSheaf B S hS)
    (preservesFiniteLimits_associatedModuleOfSheaf B S hS)
    (preservesFiniteColimits_associatedModuleOfSheaf B S hS)
    (fun V ↦ SheafOfModules.pullback_additive (sliceStructureMap B S hS V))
    (preservesFiniteLimits_pullback_sliceStructureMap B S hS)
    (fun V ↦ PreservesColimitsOfSize.preservesFiniteColimits.{0, 0}
      (F := SheafOfModules.pullback.{u} (sliceStructureMap B S hS V)))
    inferInstance
    (coversTop_obj_opensToSmallEtale B S hS)
    hη
    (associatedModuleOverIso B S hS) E hE

end AlgebraicGeometry.SmallEtale
