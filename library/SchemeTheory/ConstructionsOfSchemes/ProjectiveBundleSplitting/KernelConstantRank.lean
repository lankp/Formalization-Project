/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundleSplitting/KernelConstantRank.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.Sheaf
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Rank
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleSplitting.KernelLocallyFree
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The rank of the kernel of an epimorphism onto an invertible sheaf

## Main results

* `DCAG.ProjectiveBundleSplitting.exists_isFiniteLocallyFreeOfRank_restrict`: a finite locally free
  sheaf has constant rank near each point.
* `DCAG.ProjectiveBundleSplitting.isFiniteLocallyFreeOfRank_kernel_of_epi_isInvertible_pred`: the
  kernel of an epimorphism from a finite locally free sheaf of rank `m + 1` onto an invertible sheaf
  is finite locally free of rank `m`.

## References

* [Stacks Project, Tag 0AYP](https://stacks.math.columbia.edu/tag/0AYP)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.ProjectiveBundleSplitting

/-- A finite locally free sheaf on a scheme has constant rank on a neighbourhood of each point. -/
theorem exists_isFiniteLocallyFreeOfRank_restrict {P : Scheme.{u}} (F : P.Modules)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} F) (x : P) :
    ∃ (U : P.Opens) (_ : x ∈ U) (r : ℕ),
      AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (F.restrict U.ι) r := by
  obtain ⟨U, hx, I, hI, ⟨ε⟩⟩ := (Scheme.Modules.isFiniteLocallyFree_iff F).mpr hF x
  have := hI
  exact ⟨U, hx, Nat.card I,
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{u, u, u} ε.symm
      (AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_free_of_equiv I (Nat.card I)
        (Finite.equivFin I))⟩

/-- Let `q : ℳ ⟶ ℒ` be an epimorphism with `ℳ` finite locally free of rank `m + 1` and `ℒ`
invertible. If the kernel has rank `r` on a nonempty open, then `r = m`. -/
theorem rank_restrict_kernel_eq_pred {P : Scheme.{u}} {M L : P.Modules} (q : M ⟶ L) (hq : Epi q)
    (hL : DCAG.SheafOfModules.IsInvertible P.presheaf P.ringCatSheaf.2 L)
    (m r : ℕ)
    (hM : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M (m + 1))
    (U : P.Opens) (x : P) (hx : x ∈ U)
    (hker : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((kernel q).restrict U.ι) r) :
    r = m := by
  have := hq
  set q' : (M.restrict U.ι) ⟶ (L.restrict U.ι) := (Scheme.Modules.restrictFunctor U.ι).map q
    with hq'
  have : Epi q' := by rw [hq']; infer_instance
  have hS : (ShortComplex.mk (kernel.ι q') q' (kernel.condition q')).ShortExact :=
    { exact := ShortComplex.exact_kernel q' }
  have : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (ShortComplex.mk (kernel.ι q') q' (kernel.condition q')).X₁ r :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{u, u, u}
      (PreservesKernel.iso (Scheme.Modules.restrictFunctor U.ι) q) hker
  have : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (ShortComplex.mk (kernel.ι q') q' (kernel.condition q')).X₂ (m + 1) :=
    (Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).mp
      (((Scheme.Modules.isFiniteLocallyFreeOfRank_iff M (m + 1)).mpr hM).restrict U.ι)
  have : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (ShortComplex.mk (kernel.ι q') q' (kernel.condition q')).X₃ 1 :=
    (Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).mp
      (((Scheme.Modules.isFiniteLocallyFreeOfRank_iff L 1).mpr
        (isFiniteLocallyFreeOfRank_one_of_isInvertible L hL)).restrict U.ι)
  have h := AlgebraicGeometry.SheafOfModules.rank_add_of_shortExact
    (ShortComplex.mk (kernel.ι q') q' (kernel.condition q')) hS r (m + 1) 1
    (⟨x, hx⟩ : U.toScheme)
  lia

/-- The kernel of an epimorphism from a finite locally free sheaf of rank `m + 1` onto an invertible
sheaf is finite locally free of rank `m`. -/
@[sga "6 I 1.3" "special case"]
theorem isFiniteLocallyFreeOfRank_kernel_of_epi_isInvertible_pred {P : Scheme.{u}}
    {M L : P.Modules} (q : M ⟶ L) (hq : Epi q)
    (hL : DCAG.SheafOfModules.IsInvertible P.presheaf P.ringCatSheaf.2 L)
    (m : ℕ)
    (hM : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M (m + 1)) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (kernel q) m := by
  have hfl : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} (kernel q) :=
    isFiniteLocallyFree_kernel_of_epi_isInvertible q hq hM.isFiniteLocallyFree hL
  choose U hx r hr using fun x : P ↦ exists_isFiniteLocallyFreeOfRank_restrict (kernel q) hfl x
  refine (Scheme.Modules.isFiniteLocallyFreeOfRank_iff (kernel q) m).mp ?_
  refine Scheme.Modules.isFiniteLocallyFreeOfRank_of_iSup_eq_top U ?_ fun x ↦ ?_
  · refine eq_top_iff.mpr fun y _ ↦ ?_
    rw [TopologicalSpace.Opens.mem_iSup]
    exact ⟨y, hx y⟩
  · have hrx : r x = m :=
      rank_restrict_kernel_eq_pred q hq hL m (r x) hM (U x) x (hx x) (hr x)
    exact (Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).mpr (hrx ▸ hr x)

end DCAG.ProjectiveBundleSplitting

end
