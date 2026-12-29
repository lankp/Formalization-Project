/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechVanishingCriteria/OnABasisForAbelianSheaves.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.CechVanishingCriteria.OnABasis
public import Preliminaries.CohomologyOfSheaves.Locality.AbelianCohomologySheafOnSections
public import Preliminaries.CohomologyOfSheaves.AbelianFilteredColimits.FromCechVanishing

/-!
# Stacks 01EW for abelian sheaves

`DCAG.Ch20.Sec11.Tag01EWCycles` proves Stacks Tag 01EW for an arbitrary abelian category
`𝒜` of coefficients equipped with an exact functor `T` to the abelian sheaves on `X` whose
injective objects have Čech-acyclic underlying sheaves.  This file instantiates that development
at `𝒜 = Sheaf (Opens.grothendieckTopology X) AddCommGrpCat` and `T = 𝟭`, which gives Tag 01EW
for abelian sheaves and so discharges `DCAG.Cohomology.AbelianColimit.CechToCohomologyOnBasis`
— the single remaining mathematical input of abelian Stacks 01FF, and hence of the two
colimit-comparison clauses of Stacks 0A37.

Two things make the instantiation short.  The Čech acyclicity of the injective objects is
`DCAG.Cohomology.AbelianVanishing.isZero_cechComplex_homology_of_injective`, Stacks 09SZ
applied to an injective abelian sheaf, which is already available in this spelling.  And the passage
from the right-derived sections that Tag 01EW concludes about to Mathlib's native `Sheaf.H'` is
`DCAG.Cohomology.AbelianColimit.nonempty_H'functor_iso_rightDerived`.

## Main results

* `cechAcyclicInjectives_id`: abelian sheaves are admissible coefficients for Tag 01EW.
* `isZero_rightDerived_sections_of_cech_isZero_on_basis`: **Stacks 01EW for abelian sheaves**,
  concluded about right-derived sections.
* `cechToCohomologyOnBasis`: the same statement in the `Sheaf.H'` spelling, i.e.
  `DCAG.Cohomology.AbelianColimit.CechToCohomologyOnBasis X`.

## Implementation notes

The spelling is `Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}` with `X : Type u`
carrying a topology rather than `TopCat.Sheaf AddCommGrpCat.{u} X`: the latter is a
semireducible `def` over the former, and the `HasExt` and `HasExactColimitsOfShape` instances
behind `Sheaf.H'` are not found across that crossing.

Tag 01EW is stated for coefficients in `AddCommGrpCat.{max u w}`; here `w = u`, so the generic
development specialises with no universe gymnastics.  The one instance it needs that is not
found by search is `GrothendieckTopology.WEqualsLocallyBijective`, whose Mathlib instance fires
only when the coefficient universe is the universe of the site; it is supplied from
`DCAG.Cohomology.AbelianHigherDirectImage.abelianSheafWEqualsLocallyBijective`.

## References

* [Stacks Project, Tag 01EW](https://stacks.math.columbia.edu/tag/01EW)
* [Stacks Project, Tag 01FF](https://stacks.math.columbia.edu/tag/01FF)
* [Stacks Project, Tag 09SZ](https://stacks.math.columbia.edu/tag/09SZ)
* [Stacks Project, Tag 0A37](https://stacks.math.columbia.edu/tag/0A37)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology.Basis (OpenCover abPresheaf Hobj)
open DCAG.Cohomology.AbelianColimit (abSections H'functor CechToCohomologyOnBasis nonempty_H'functor_iso_rightDerived)

universe u

namespace DCAG.Cohomology.AbelianBasis

variable {X : Type u} [TopologicalSpace X]
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]

-- Mathlib v4.35.0: instance search for `HasProducts.{u} AddCommGrpCat.{u}` times out here;
-- supply it directly from `AddCommGrpCat.hasLimitsOfShape`.
local instance hasProductsAddCommGrpCat : HasProducts.{u} AddCommGrpCat.{u} :=
  fun _ => AddCommGrpCat.hasLimitsOfShape

/-! ### Abelian sheaves as coefficients for Stacks 01EW -/

/-- The identity functor on abelian sheaves, read as a functor to the abelian sheaves on `X`:
the coefficient functor of Tag 01EW for abelian coefficients. -/
abbrev toSelf (X : Type u) [TopologicalSpace X] :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⥤
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  𝟭 _

omit [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}] in
/-- **Abelian sheaves are admissible coefficients for Stacks 01EW**: an injective abelian sheaf
has vanishing positive-degree Čech cohomology for every family of open subsets, by Stacks 09SZ
through `DCAG.Cohomology.AbelianVanishing.isZero_cechComplex_homology_of_injective`. -/
theorem cechAcyclicInjectives_id :
    BasisCycles.CechAcyclicInjectives (toSelf X) := by
  intro F hF κ Y q
  refine (BasisCycles.cechSurj_iff_isZero_homology Y (abPresheaf (toSelf X) F) q).2 ?_
  have := hF
  exact AbelianVanishing.isZero_cechComplex_homology_of_injective F Y (q + 1) (Nat.succ_pos q)

/-! ### Stacks 01EW for abelian sheaves -/

/-- **Stacks Tag 01EW for abelian sheaves**, concluded about right-derived sections.  Let `B` be
a basis of open subsets of `X` and let `Cov` be a collection of open covers by members of `B`
whose finite intersections also lie in `B`.  If every open cover of a member of `B` is refined by
a member of `Cov` covering it, and the positive-degree Čech cohomology of the abelian sheaf `F`
vanishes for every cover in `Cov`, then `Hⁿ(V, F)` vanishes over every member `V` of `B` for
`n > 0`.

This is `DCAG.Cohomology.BasisCycles.isZero_Hobj_of_cech_isZero_on_basis` at `T = 𝟭`, with
`cechAcyclicInjectives_id` for its one coefficient-specific input. -/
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

/-- **Stacks Tag 01EW for abelian sheaves, in the `Sheaf.H'` spelling.**  This is
`DCAG.Cohomology.AbelianColimit.CechToCohomologyOnBasis X`: the property of the space that
`DCAG.Ch20.Sec16.Tag0A37Colimit2` isolates as the single remaining mathematical input of
abelian Stacks 01FF.  It holds for every space, with no hypotheses beyond the sheafification
instance that the statement itself carries.

The conclusion of `isZero_rightDerived_sections_of_cech_isZero_on_basis` is moved to native
cohomology by `nonempty_H'functor_iso_rightDerived`, the comparison of `Sheaf.H'` with
right-derived sections over `V`. -/
theorem cechToCohomologyOnBasis : CechToCohomologyOnBasis X := by
  intro F B hB Cov hCovBasis hCovCofinal hCech V hV n hn
  exact (isZero_rightDerived_sections_of_cech_isZero_on_basis F B hB Cov hCovBasis hCovCofinal
    hCech V hV n hn).of_iso ((nonempty_H'functor_iso_rightDerived V n).some.app F)

end DCAG.Cohomology.AbelianBasis

end
