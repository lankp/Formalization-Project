/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/ChernCap42/DivisorOfSection.lean
StacksFrontier/AlgebraicGeometry/Chow/ChernComponent/Trivialization.lean
StacksFrontier/AlgebraicGeometry/Chow/MeromorphicCascade/Quasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Converse
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.StalkBasis

/-!
# Invertible modules on a scheme

## Main results

* `DCAG.ChernCap42.isInvertible_stacks_of_algebraicGeometry`: an invertible module on a scheme is
  invertible as a module on its ringed space.
* `DCAG.Divisors.isTrivializedNear_of_isInvertible`: an invertible module on a scheme is trivialized
  near every point.
* `DCAG.Divisors.isQuasicoherent_of_isInvertible`: an invertible module on a scheme is
  quasi-coherent.

## References

* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DCAG.SheafOfModules
  DCAG.SheafOfModules.TensorStalkRingedSpace Opposite TopologicalSpace
open DCAG.SheafOfModules.TensorStalkRingedSpace (ringStalk grpStalk grpGerm ringGerm)
open DCAG.SheafOfModules (tensorPairing stalkPairing)

namespace DCAG.ChernCap42

variable {X : Scheme.{u}}

/-- An invertible module on a scheme is invertible as a module on its ringed space. -/
theorem isInvertible_stacks_of_algebraicGeometry (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] :
    DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property L :=
  ‹DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L›

end DCAG.ChernCap42

namespace DCAG.Divisors

variable {X : Scheme.{u}} (L : X.Modules)

/-- An invertible module on a scheme is trivialized near every point. -/
theorem isTrivializedNear_of_isInvertible
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (x : X) :
    IsTrivializedNear L x := by
  have hinv : DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L := inferInstance
  obtain ⟨N, ⟨ψ⟩⟩ := (isInvertible_iff_exists_tensor_iso_unit
    (O := X.toRingedSpace.presheaf)
    (hO := (structureSheafRing X.toRingedSpace).property) L).mp hinv
  obtain ⟨U, hxU, s, b, hsb⟩ := exists_tensorPairing_eq_one_nhds ψ x
  refine ⟨U, hxU, s, fun y hyU ↦ ?_⟩
  have h := bijective_smul_grpGerm_of_tensorPairing_eq_one hsb y hyU
  exact h

end DCAG.Divisors

namespace DCAG.Divisors

/-- An invertible module on a scheme is quasi-coherent. -/
instance (priority := 100) isQuasicoherent_of_isInvertible {X : Scheme.{u}} (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] :
    L.IsQuasicoherent := by
  have _ := DCAG.ChernCap42.isInvertible_stacks_of_algebraicGeometry L
  have h := DCAG.SheafOfModules.Invertible.isFiniteLocallyFreeOfRank_one_of_isInvertible
    (X := X.toRingedSpace) L
  obtain ⟨q, hfree, -⟩ := h.exists_isFiniteLocallyFreeOfRankData
  have _ : q.IsLocallyFreeData := hfree
  exact q.quasiCoherentData.isQuasicoherent

end DCAG.Divisors
