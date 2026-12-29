/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/AbelianFilteredColimits/FromCechVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.AbelianFilteredColimits.NativeCohomologyAndColimits
public import Preliminaries.CohomologyOfSheaves.AbelianFilteredColimits.CechAcyclicityOfInjectives

/-!
# Stacks 01EW for abelian sheaves is the only remaining input of abelian Stacks 01FF

`DCAG.Ch20.Sec16.Tag0A37Colimits` proves Stacks 01FF for abelian sheaves —
`isIso_colimit_post_H'functor_of_isCompact` — modulo a single hypothesis `hvan`, the vanishing
of `Hⁿ⁺¹(U, colimᵢ Eᵢ)` for a filtered system `E` of injective abelian sheaves.
`DCAG.Ch20.Sec16.Tag0A37Vanishing` proves the Čech half of that vanishing for abelian
sheaves.  What stands between the two is the *engine* of Stacks 01EW: the passage from Čech
vanishing on a cofinal collection of covers to the vanishing of sheaf cohomology.  That engine
is available only in the sheaves-of-modules spelling
(`DCAG.Cohomology.BasisCycles.isZero_hgroup_of_cech_isZero_on_basis`).

This file records that engine as an explicit property of the space, `CechToCohomologyOnBasis`,
and discharges everything else: granted it, the vanishing input and hence abelian Stacks 01FF
follow.  So the abelian 01EW engine is the single remaining mathematical input, as a checked
implication.

## Main definitions

* `CechToCohomologyOnBasis X` is Stacks 01EW for abelian sheaves on `X`, stated exactly as the
  module-spelling tag states it, with `SheafOfModules R` replaced by
  `Sheaf (Opens.grothendieckTopology X) AddCommGrpCat` and `Hgroup R` by `Sheaf.H'`.

## Implementation notes

The spelling is `Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}` with `X : Type u`
carrying a topology, not `TopCat.Sheaf AddCommGrpCat.{u} X`: the latter is a semireducible `def`
over the former, and the `HasExt` and `HasExactColimitsOfShape` instances that `Sheaf.H'` and the
δ-functor induction need are not found across that crossing.  This is the spelling of both files
this one combines.

`CechToCohomologyOnBasis` keeps the basis hypothesis `Opens.IsBasis B` that the module-spelling
tag carries, even though the docstring of that tag records that its proof never uses it — the
cofinality hypothesis already supplies every cover the proof needs.  Keeping it costs the
consumer nothing here, because the only basis used is the quasi-compact opens and
`DCAG.Cohomology.Vanishing.isBasis_compactOpens` supplies the hypothesis; and it means an
eventual abelian 01EW can be stated as the tag states it.

The Čech hypothesis is discharged at `p = m + 1` rather than at a general positive `p`, because
`isZero_cechComplex_homology_colimit_of_injective` is stated in the successor form.

## References

* [Stacks Project, Tag 01EW](https://stacks.math.columbia.edu/tag/01EW)
* [Stacks Project, Tag 01FF](https://stacks.math.columbia.edu/tag/01FF)
* [Stacks Project, Tag 0A37](https://stacks.math.columbia.edu/tag/0A37)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology.Basis (OpenCover compactOpens)
open DCAG.Cohomology.Vanishing (compactCovers isBasis_compactOpens
  compactCovers_mem_compactOpens exists_compactCover_refines)

universe u

namespace DCAG.Cohomology.AbelianColimit

variable {X : Type u} [TopologicalSpace X]
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]

/-! ### Stacks 01EW for abelian sheaves, as a property of the space -/

/-- **Stacks 01EW for abelian sheaves**, as a property of the space `X`.  Let `B` be a basis of
open subsets of `X` and let `Cov` be a collection of open covers by members of `B` whose finite
intersections also lie in `B`.  If every open cover of a member of `B` is refined by a member of
`Cov` covering it, and the positive-degree Čech cohomology of `F` vanishes for every cover in
`Cov`, then the higher cohomology `Sheaf.H' F n V` vanishes over every member `V` of `B`.

This is the statement of `DCAG.Cohomology.BasisCycles.isZero_hgroup_of_cech_isZero_on_basis`
with `SheafOfModules R` replaced by abelian sheaves on the site of opens and `Hgroup R` by
Mathlib's native `Sheaf.H'`.  It is the single remaining mathematical input of abelian
Stacks 01FF, and hence of the two colimit-comparison clauses of Stacks 0A37. -/
def CechToCohomologyOnBasis (X : Type u) [TopologicalSpace X]
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}] : Prop :=
  ∀ (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (B : Set (Opens X)),
    Opens.IsBasis B → ∀ Cov : Set (OpenCover X),
    (∀ W ∈ Cov, W.carrier ∈ B ∧ (∀ i, W.obj i ∈ B) ∧
      ∀ (p : ℕ) (s : Fin (p + 1) → W.ι), (⨅ k, W.obj (s k)) ∈ B) →
    (∀ V ∈ B, ∀ W : OpenCover X, W.carrier = V →
      ∃ W' ∈ Cov, W'.carrier = V ∧ W'.Refines W) →
    (∀ W ∈ Cov, ∀ n : ℕ, 0 < n →
      IsZero (((cechComplexFunctor W.obj).obj F.obj).homology n)) →
    ∀ V ∈ B, ∀ n : ℕ, 0 < n → IsZero (Sheaf.H'.{u, u, u} F n V)

end DCAG.Cohomology.AbelianColimit

end
