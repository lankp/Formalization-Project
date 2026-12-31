/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechVanishingCriteria/OnABasisForAbelianSheaves.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Preliminaries.CohomologyOfSheaves.CechVanishingCriteria.OnABasis
public import Preliminaries.CohomologyOfSheaves.SectionsExact.RightDerivedSections
import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveAbelianSheaves
import Preliminaries.CohomologyOfSheaves.Locality.AbelianCohomologySheafOnSections

/-!
# Vanishing of cohomology of abelian sheaves from Čech vanishing on a basis

If a cofinal collection of covers by members of a basis `B`, with finite intersections in `B`, has
vanishing positive Čech cohomology with values in an abelian sheaf, then the higher cohomology of
the sheaf vanishes on every member of `B` ([Stacks, Tag 01EW]). This is the case `T = 𝟭` of
`isZero_Hobj_of_cech_isZero_on_basis`.

## Main results

* `cechAcyclicInjectives_id`: injective abelian sheaves are Čech acyclic.
* `isZero_rightDerived_sections_of_cech_isZero_on_basis`: the criterion for the right derived
  functors of sections.
* `cechToCohomologyOnBasis`: the criterion for Mathlib's `Sheaf.H'`.

## References

* [Stacks Project, Tag 01EW](https://stacks.math.columbia.edu/tag/01EW)
* [Stacks Project, Tag 09SZ](https://stacks.math.columbia.edu/tag/09SZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology.Basis (OpenCover abPresheaf Hobj)
open DCAG.Cohomology.AbelianColimit (abSections nonempty_H'functor_iso_rightDerived)

universe u

namespace DCAG.Cohomology.AbelianBasis

variable {X : Type u} [TopologicalSpace X]
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]

attribute [local instance] Basis.hasProductsAddCommGrpCat

/-! ### Abelian sheaves as coefficients -/

/-- The identity functor on abelian sheaves, read as a functor to the abelian sheaves on `X`:
the coefficient functor `T` of the general criterion, for abelian coefficients. -/
abbrev toSelf (X : Type u) [TopologicalSpace X] :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⥤
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  𝟭 _

omit [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}] in
/-- **Injective abelian sheaves are Čech-acyclic**: an injective abelian sheaf has vanishing
positive-degree Čech cohomology for every family of open subsets. -/
theorem cechAcyclicInjectives_id :
    BasisCycles.CechAcyclicInjectives (toSelf X) := by
  intro F hF κ Y q
  refine (BasisCycles.cechSurj_iff_isZero_homology Y (abPresheaf (toSelf X) F) q).2 ?_
  have := hF
  exact AbelianVanishing.isZero_cechComplex_homology_of_injective F Y (q + 1) (Nat.succ_pos q)

/-! ### The criterion for abelian sheaves -/

/-- **Vanishing of the right derived functors of sections of an abelian sheaf, from Čech vanishing
on a basis** ([Stacks, Tag 01EW], for abelian sheaves). Let `B` be a basis of open subsets of `X`
and let `Cov` be a collection of open covers by members of `B` whose finite intersections also lie
in `B`. If every open cover of a member of `B` is refined by a member of `Cov` covering it, and the
positive-degree Čech cohomology of the abelian sheaf `F` vanishes for every cover in `Cov`, then
`Hⁿ(V, F)` vanishes over every member `V` of `B` for `n > 0`. -/
theorem isZero_rightDerived_sections_of_cech_isZero_on_basis
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (B : Set (Opens X))
    (hB : Opens.IsBasis B) (Cov : Set (OpenCover X))
    (hCovBasis : ∀ W ∈ Cov, W.carrier ∈ B ∧ (∀ i, W.obj i ∈ B) ∧
      ∀ (p : ℕ) (s : Fin (p + 1) → W.ι), (⨅ k, W.obj (s k)) ∈ B)
    (hCovCofinal : ∀ V ∈ B, ∀ W : OpenCover X, W.carrier = V →
      ∃ W' ∈ Cov, W'.carrier = V ∧ W'.Refines W)
    (hCech : ∀ W ∈ Cov, ∀ n : ℕ, 0 < n →
      IsZero (((cechComplexFunctor W.obj).obj F.obj).homology n))
    (V : Opens X) (hV : V ∈ B) (n : ℕ) (hn : 0 < n) :
    IsZero (((abSections V).rightDerived n).obj F) :=
  have : (Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    DCAG.Cohomology.AbelianHigherDirectImage.abelianSheafWEqualsLocallyBijective
  BasisCycles.isZero_Hobj_of_cech_isZero_on_basis (toSelf X) cechAcyclicInjectives_id F B hB
    Cov hCovBasis hCovCofinal hCech V hV n hn

/-- **Vanishing of the cohomology `Sheaf.H'` of an abelian sheaf, from Čech vanishing on a basis.**
The hypotheses are those of `isZero_rightDerived_sections_of_cech_isZero_on_basis`. -/
theorem cechToCohomologyOnBasis (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (B : Set (Opens X)) (hB : Opens.IsBasis B) (Cov : Set (OpenCover X))
    (hCovBasis : ∀ W ∈ Cov, W.carrier ∈ B ∧ (∀ i, W.obj i ∈ B) ∧
      ∀ (p : ℕ) (s : Fin (p + 1) → W.ι), (⨅ k, W.obj (s k)) ∈ B)
    (hCovCofinal : ∀ V ∈ B, ∀ W : OpenCover X, W.carrier = V →
      ∃ W' ∈ Cov, W'.carrier = V ∧ W'.Refines W)
    (hCech : ∀ W ∈ Cov, ∀ n : ℕ, 0 < n →
      IsZero (((cechComplexFunctor W.obj).obj F.obj).homology n))
    (V : Opens X) (hV : V ∈ B) (n : ℕ) (hn : 0 < n) : IsZero (Sheaf.H'.{u, u, u} F n V) :=
  (isZero_rightDerived_sections_of_cech_isZero_on_basis F B hB Cov hCovBasis hCovCofinal
    hCech V hV n hn).of_iso ((nonempty_H'functor_iso_rightDerived V n).some.app F)

end DCAG.Cohomology.AbelianBasis

end
