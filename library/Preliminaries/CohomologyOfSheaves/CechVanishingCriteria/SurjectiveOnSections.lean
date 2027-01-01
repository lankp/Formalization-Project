/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechElementChase/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.CechVanishingCriteria.OnABasisDegreeOne
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import Preliminaries.Tags.StacksAttribute
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.EpiMono

/-!
# Vanishing of the first Čech cohomology makes sections surjective

## Main results

* `epi_secF_map_g`: if the first Čech cohomology of the kernel vanishes for fine enough covers, a
  surjection of sheaves is surjective on sections ([Stacks, Tag 01EU]).

## References

* [Stacks Project, Tag 01EU](https://stacks.math.columbia.edu/tag/01EU)
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u w

namespace DCAG.Cohomology.Basis

attribute [local instance] hasProductsAddCommGrpCat

variable {X : Type u} [TopologicalSpace X]
  (R : Sheaf (Opens.grothendieckTopology X) RingCat)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{max u w}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{max u w}]

/-- **[Stacks, Tag 01EU].** Let `0 → F → G → H → 0` be a short exact sequence of sheaves of modules,
and let the first Čech cohomology of `F` vanish for a collection `Cov` of open covers.  If every
open cover of `W` is refined by a member of `Cov`, then `G(W) → H(W)` is surjective. -/
@[stacks 01EU]
theorem epi_secF_map_g {S : ShortComplex (SheafOfModules.{max u w} R)} (hS : S.ShortExact)
    {Cov : Set (OpenCover X)} (hCech : ∀ V ∈ Cov, CechCohomologyIsZero R S.X₁ V 1) (W : Opens X)
    (hCov : ∀ V : OpenCover X, V.carrier = W → ∃ V' ∈ Cov, V'.carrier = W ∧ V'.Refines V) :
    Epi ((secF R W).map S.g) := by
  refine (AddCommGrpCat.epi_iff_surjective _).2 fun s ↦ ?_
  let g := (SheafOfModules.toSheaf R).map S.g
  have := hS.epi_g
  have : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) g.hom :=
    (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat g).2 inferInstance
  obtain ⟨J, V, hle, hV, hsup⟩ := exists_opens_cover_of_mem_grothendieckTopology W
    (Presheaf.imageSieve g.hom s) (Presheaf.imageSieve_mem _ g.hom (U := op W) s)
  obtain ⟨V', hV', rfl, href⟩ := hCov ⟨J, W, V, hsup⟩ rfl
  choose σ hσ using href.2
  refine exists_sec_eq_of_cech_isZero (SheafOfModules.toSheaf R) S.f S.zero hS.fIsKernel V'
    (hCech V' hV') s (fun k ↦ res _ (hσ k) (Presheaf.localPreimage g.hom s _ (hV (σ k)))) fun k ↦ ?_
  rw [← res_sec]
  exact (congrArg _ (Presheaf.app_localPreimage g.hom s _ (hV (σ k)))).trans (res_res ..)

end DCAG.Cohomology.Basis
