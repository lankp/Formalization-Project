/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/LeftDualSumResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.ExtensionByZeroGenerator
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.ExtensionByZeroSubcomplex
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.LeftDualBoundedAbove
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatCokernel
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Sheaf.FlatRetract
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
public import Preliminaries.SheavesOfModules.TensorAndDuals.FlatPullback
public import Preliminaries.SheavesOfModules.TensorExactness

/-!
# Resolutions by sums of extensions by zero

## Main definitions

* `DCAG.Cohomology.LeftDualPerfect.IsSumExt`: a sheaf of modules on a ringed space is a sum of
  extensions by zero `j_{U!} O_U`.

## Main results

* `DCAG.Cohomology.LeftDualPerfect.exists_epi_isSumExt`: every sheaf of modules is a quotient of
  such a sum.
* `DCAG.Cohomology.LeftDualPerfect.isFlat_of_isSumExt`: such a sum is flat.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open ExtensionByZeroModules DCAG.SheafOfModules.DerivedMonoidal ZeroObject

universe u

namespace DCAG.Cohomology.LeftDualPerfect

variable (X : RingedSpace.{u, u})

/-- The structure sheaf of a ringed space `X` as a sheaf of rings on the site of opens. It is
reducible since it only abbreviates this sheaf. -/
abbrev ringO : Sheaf (Opens.grothendieckTopology X.carrier) RingCat.{u} :=
  DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf

/-- A sheaf of `O_X`-modules is a sum of extensions by zero of structure sheaves of opens. -/
def IsSumExt : ObjectProperty (Mod X.sheaf) := fun F ↦
  ∃ (I : Type u) (U : I → Opens X.carrier) (ι : ∀ α, extUnit (ringO X) (U α) ⟶ F),
    Nonempty (IsColimit (Cofan.mk F ι))

/-- The category of sheaves of `O_X`-modules has a zero object. -/
instance : HasZeroObject (Mod X.sheaf) := inferInstance

/-- The zero sheaf of `O_X`-modules is a sum of extensions by zero, indexed by the empty type. -/
instance : (IsSumExt X).ContainsZero where
  exists_zero := ⟨(0 : Mod X.sheaf), isZero_zero _, PEmpty.{u + 1}, fun α ↦ α.elim,
    fun α ↦ α.elim, ⟨Cofan.IsColimit.mk _ (fun _ ↦ 0) (fun _ α ↦ α.elim)
      (fun _ _ _ ↦ (isZero_zero _).eq_of_src _ _)⟩⟩

/-- Every sheaf of `O_X`-modules is a quotient of a sum of extensions by zero of structure sheaves
of opens. -/
theorem exists_epi_isSumExt (F : Mod X.sheaf) :
    ∃ (G : Mod X.sheaf) (_ : IsSumExt X G) (p : G ⟶ F), Epi p := by
  obtain ⟨I, U, f, hf⟩ := DCAG.SheafOfModules.exists_epi_from_coproduct_jShriek_unit (ringO X) F
  exact ⟨_, ⟨I, U, Sigma.ι _, ⟨coproductIsCoproduct _⟩⟩, f, hf⟩

/-- A sum of extensions by zero of structure sheaves of opens is flat. -/
theorem isFlat_of_isSumExt {F : Mod X.sheaf} (h : IsSumExt X F) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.sheaf) F := by
  obtain ⟨I, U, ι, ⟨hc⟩⟩ := h
  exact DCAG.SheafOfModules.FlatRetract.isFlat_of_iso X.sheaf
    (hc.coconePointUniqueUpToIso (coproductIsCoproduct _)).symm
    (DCAG.SheafOfModules.FlatColimits.isFlat_coproduct.{u, u, u, u} (O := X.sheaf)
      (fun α ↦ extUnit (ringO X) (U α))
      fun α ↦ AlgebraicGeometry.SheafOfModules.isFlat_jShriek_unit (U α) X.sheaf)

end DCAG.Cohomology.LeftDualPerfect
