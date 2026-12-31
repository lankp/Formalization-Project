/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/StrictlyPerfectRestriction/PullbackOnRingedSpaces.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.Topology.OpensMapFinal
import Preliminaries.Tags.StacksAttribute

/-!
# Pullback of strictly perfect complexes

Let `f : X ⟶ Y` be a morphism of ringed spaces. The pullback of modules along `f` takes `O_Y^{⊕ n}`
to `O_X^{⊕ n}`, and strictly perfect complexes to strictly perfect complexes.

## Main definitions

* `StrictlyPerfect.modulePullbackStructureModuleIso` and
  `StrictlyPerfect.modulePullbackFiniteFreeIso`: the pullback of a finite free module.

## Main results

* `StrictlyPerfect.isStrictlyPerfect_modulePullback`: the pullback of a strictly perfect complex.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open RingedSpaceModuleAdjunction

namespace StrictlyPerfect

universe u

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The pullback of the structure sheaf is the structure sheaf. -/
def modulePullbackStructureModuleIso :
    (modulePullback f).obj (structureModule Y) ≅ structureModule X :=
  haveI : (Opens.map f.hom.base).Final := DCAG.Topology.final_opensMap f.hom.base
  haveI : (SheafOfModules.pushforward (structureSheafHom f)).IsRightAdjoint :=
    modulePushforward_isRightAdjoint f
  (asIso (SheafOfModules.pullbackObjUnitToUnit (structureSheafHom f)) :
    (SheafOfModules.pullback (structureSheafHom f)).obj
        (SheafOfModules.unit (structureSheafRing Y)) ≅
      SheafOfModules.unit (structureSheafRing X))

/-- The pullback of `O_Y^{⊕ n}` is `O_X^{⊕ n}`. -/
def modulePullbackFiniteFreeIso (n : ℕ) :
    (modulePullback f).obj (finiteFree Y n) ≅ finiteFree X n :=
  letI F : OXMod.{u, u} Y ⥤ OXMod.{u, u} X := modulePullback f
  haveI : F.Additive := modulePullback_additive f
  (F.mapBiproduct (fun _ : Fin n ↦ structureModule Y)).trans
    (biproduct.mapIso fun _ ↦ modulePullbackStructureModuleIso f)

/-- The pullback of a strictly perfect complex is strictly perfect. -/
@[stacks 09U6]
theorem isStrictlyPerfect_modulePullback (K : CochainComplex (OXMod.{u, u} Y) ℤ)
    (hK : IsStrictlyPerfect K) :
    IsStrictlyPerfect
      (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  let F : OXMod.{u, u} Y ⥤ OXMod.{u, u} X := modulePullback f
  have : F.Additive := modulePullback_additive f
  isStrictlyPerfect_map F (modulePullbackStructureModuleIso f) hK

end StrictlyPerfect

end
