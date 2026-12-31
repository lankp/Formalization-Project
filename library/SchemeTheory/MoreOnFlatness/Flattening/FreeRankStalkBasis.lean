/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/FreeRankStalkBasis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.Sheaf
public import Preliminaries.SheavesOfModules.StalkFreeBridge.StalkFree
public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.MoreOnFlatness.BaseChangeTransition
public import SchemeTheory.MoreOnFlatness.Flattening.FreeRankLocus
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import SchemeTheory.Varieties.Defs.Dimension.NoetherianFibre

/-!
# Bases of the stalks of finite locally free modules

## Main results

* `AlgebraicGeometry.exists_restrict_iso_free_le_of_freeAtPointOfRank`: a module that is free of
  rank `r` near a point is isomorphic to a free module of rank `r` on a neighbourhood in a given
  open.
* `AlgebraicGeometry.nonempty_basis_stalk_of_freeAtPointOfRank`: its stalk has a basis with `r`
  elements.

## References

* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
* [Stacks Project, Tag 05P2](https://stacks.math.columbia.edu/tag/05P2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- If the pullback of a module to an open is finite locally free of rank `r`, then so is its
restriction. -/
private theorem isFiniteLocallyFreeOfRank_restrict_of_invertible {X : Scheme.{u}}
    (F : X.Modules) (r : ℕ) (U : X.Opens)
    (h : DCAG.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback U.ι).obj F) r) :
    Scheme.Modules.IsFiniteLocallyFreeOfRank (F.restrict U.ι) r :=
  Scheme.Modules.IsFiniteLocallyFreeOfRank.of_iso
    ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app F).symm
    ((Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ r).mpr
      { exists_isFiniteLocallyFreeOfRankData := h.exists_isFiniteLocallyFreeOfRankData })

/-- Let `F` be free of rank `r` near `x`.  Every open that contains `x` contains a neighbourhood of
`x` on which `F` is isomorphic to the free module of rank `r`. -/
theorem exists_restrict_iso_free_le_of_freeAtPointOfRank {X : Scheme.{u}} (F : X.Modules)
    (x : X) (r : ℕ) (V : X.Opens) (hxV : x ∈ V) (h : FreeAtPointOfRank F x r) :
    ∃ W : X.Opens, x ∈ W ∧ W ≤ V ∧
      Nonempty (F.restrict W.ι ≅ SheafOfModules.free.{u} (ULift.{u} (Fin r))) := by
  obtain ⟨U, hxU, hdata⟩ := h
  have hdata' := invertibleRank_pullback_of_le F r (inf_le_left : U ⊓ V ≤ U) hdata
  have hres := isFiniteLocallyFreeOfRank_restrict_of_invertible F r (U ⊓ V) hdata'
  obtain ⟨W, hxW, hWle, hiso⟩ := DCAG.Modules.exists_restrict_iso_free_of_isOpenImmersion
    (U ⊓ V).ι F r ⟨x, ⟨hxU, hxV⟩⟩ hres
  refine ⟨W, hxW, ?_, hiso⟩
  refine hWle.trans ?_
  rw [Scheme.Opens.opensRange_ι]
  exact inf_le_right

/-- The stalk at `x` of a module that is free of rank `r` near `x` has a basis with `r` elements. -/
theorem nonempty_basis_stalk_of_freeAtPointOfRank {X : Scheme.{u}} (F : X.Modules) (x : X)
    (r : ℕ) (h : FreeAtPointOfRank F x r) :
    letI := DCAG.ModuleStalkSpecialization.stalkModule F x
    Nonempty (Module.Basis (Fin r) (X.presheaf.stalk x) (F.presheaf.stalk x)) := by
  obtain ⟨W, hxW, -, ⟨e⟩⟩ := exists_restrict_iso_free_le_of_freeAtPointOfRank F x r ⊤ trivial h
  obtain ⟨σ, hσ, ⟨eI⟩⟩ :=
    Scheme.Modules.exists_generatingSections_of_restrict_iso_of_rank F W r e
  have := hσ
  obtain ⟨erep⟩ := DCAG.StalkFreeBridge.nonempty_stalkLinearEquiv W F σ hxW
  exact ⟨(Module.Basis.ofRepr erep).reindex eI⟩

end AlgebraicGeometry
