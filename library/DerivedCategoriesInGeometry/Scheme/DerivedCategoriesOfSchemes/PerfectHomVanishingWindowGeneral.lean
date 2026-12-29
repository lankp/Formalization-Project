/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/PerfectHomVanishingWindowGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DualOfAPerfectComplex
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.HomFromAPerfectComplex
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Intersection.TorFormula.CoherentTorSheaves
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectHomVanishingWindow
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.QuasiCompactBounded
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedDualTensorIsoSheafHom

/-!
# A window of Hom-vanishing against a perfect complex, from perfectness alone

Let `X` be a quasi-compact and quasi-separated scheme and let `K` be a perfect object of
`D(𝒪_X)`. [Stacks, Tag 09M4] produces a window of cohomological degrees `[a, b]` such that an
object of `D_{QCoh}(𝒪_X)` with no cohomology in the window admits no nonzero morphism from `K`,
and deduces that `Ext^n(K, L)` vanishes for all but finitely many `n` when `L` is bounded.

`DCAG.DerivedQCoh.exists_window_subsingleton_hom_of_isPerfect` and
`DCAG.DerivedQCoh.finite_setOf_not_subsingleton_hom_shift_of_isPerfect` state the two parts
with the dual perfect complex of [Stacks, Tag 08DQ] and the boundedness above of `K` of
[Stacks, Tags 0BCJ and 08E8] taken as data. The two statements below are the general form: they
take only the hypotheses of the source — `X` quasi-compact and quasi-separated, `K` perfect —
and construct what those two carry.

The two statements take the derived global sections functor `RΓ(X, -)` as a parameter, through
which the proof runs; `DCAG.DerivedQCoh.exists_window_subsingleton_hom_of_isPerfect_qcqs` and
`DCAG.DerivedQCoh.finite_setOf_not_subsingleton_hom_shift_of_isPerfect_qcqs` in
`Scheme.DerivedCategoriesOfSchemes.Duality.DetectingBoundednessOfAPerfectComplex` instantiate it at
derived global sections, which exist for every scheme, and carry the tag.

## Main results

* `DCAG.DerivedQCoh.exists_window_subsingleton_hom_of_isPerfect_general`: part (1) of the tag
  from perfectness of `K` alone.

## Implementation notes

**What replaces the carried data.** The boundedness above of `K` is
`DCAG.AlgebraicGeometry.PerfectCohomology.exists_isLE_of_isPerfect`, the globalization of the
local statement [Stacks, Tag 0FEP] along quasi-compactness of `X`. The dual `K^∨` is written
down: it is `DCAG.SheafOfModules.derivedDual X.sheaf K`, the derived internal Hom into the
structure sheaf over the ringed site of opens of `X`. Its own boundedness above is
`DCAG.DerivedQCoh.exists_isLE_derivedDual`, which conjugates [Stacks, Tag 08JJ] through the
comparison of the ringed-site perfectness predicate of [Stacks, Tag 08G5] with the ringed-space
one of [Stacks, Tag 08CM] that the window is stated at.

Quasi-coherence of the cohomology sheaves of `K^∨ ⊗^𝐋 M` is
`AlgebraicGeometry.TorFormula.isQuasicoherent_homology_derivedTensor` applied to
`DCAG.DerivedQCoh.isQuasicoherent_homology_derivedDual`: the dual lies in `D_QCoh(𝒪_X)`, and
[Stacks, Tag 08DX] closes that subcategory under the derived tensor product.

The implication from vanishing of `H⁰(X, K^∨ ⊗^𝐋 M)` to vanishing of `Hom_{D(𝒪_X)}(K, M)`,
step (5) of the proof of [Stacks, Tag 08JJ], is
`DCAG.DerivedQCoh.subsingleton_hom_of_isZero_homology_derivedTensorDual`, in the one direction
consumed here. It identifies the pair of objects `M ⊗^𝐋 K^∨` and `R𝓗om(K, M)` through the
diagonal morphism of [Stacks, Tag 0BYS], which [Stacks, Tag 0ATN] part (1) inverts for perfect
`K`; the canonical map of [Stacks, Tag 08JD] is not used.

## References

* [Stacks Project, Tag 09M4](https://stacks.math.columbia.edu/tag/09M4)
* [Stacks Project, Tag 08DQ](https://stacks.math.columbia.edu/tag/08DQ)
* [Stacks Project, Tag 08DX](https://stacks.math.columbia.edu/tag/08DX)
* [Stacks Project, Tag 08JJ](https://stacks.math.columbia.edu/tag/08JJ)
* [Stacks Project, Tag 0ATN](https://stacks.math.columbia.edu/tag/0ATN)
* [Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Cohomology (sectionsFunctor)
open DCAG.Cohomology.TorAmplitude (derTensor)

universe u

namespace DCAG.DerivedQCoh

attribute [local instance 100000] HasDerivedCategory.standard

section MainGeneral

variable (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
  (RΓ : DerivedCategory X.Modules ⥤ DerivedCategory (ModuleCat.{u} Γ(X, ⊤)))
  (α : (sectionsFunctor X ⊤).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ RΓ)
  [RΓ.IsRightDerivedFunctor α (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))]
  (K : DerivedCategory X.Modules)

/-- The dual perfect complex data of a perfect object `K`, built from `derivedDual`. -/
private def dualData
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) K) :
    DualPerfectComplexData X RΓ K :=
  { dual := DCAG.SheafOfModules.derivedDual X.sheaf K
    upper := (DCAG.DerivedQCoh.exists_isLE_derivedDual X K hK).choose
    isLE_dual := (DCAG.DerivedQCoh.exists_isLE_derivedDual X K hK).choose_spec
    isQuasicoherent_derivedTensor := fun M hM =>
      AlgebraicGeometry.TorFormula.isQuasicoherent_homology_derivedTensor X _ M
        (fun j => isQuasicoherent_homology_derivedDual X K hK j) hM
    subsingleton_hom_of_isZero := fun M h =>
      subsingleton_hom_of_isZero_homology_derivedTensorDual X RΓ α K M hK h }

include α in
/-- **Stacks Project, Tag 09M4, part (1), from perfectness alone.** Let `X` be a quasi-compact
and quasi-separated scheme and let `K` be a perfect object of `D(𝒪_X)`. Then there are integers
`a ≤ b` such that every `L ∈ D_{QCoh}(𝒪_X)` whose cohomology sheaves vanish in the degrees
`a, a + 1, …, b` admits no nonzero morphism from `K`.

This is the general form of `DCAG.DerivedQCoh.exists_window_subsingleton_hom_of_isPerfect`:
the dual perfect complex of [Stacks, Tag 08DQ] and the boundedness above of `K` of
[Stacks, Tags 0BCJ and 08E8] are constructed from perfectness of `K` rather than taken as data,
so the hypotheses are exactly those of the source. -/
theorem exists_window_subsingleton_hom_of_isPerfect_general
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) K) :
    ∃ a b : ℤ, a ≤ b ∧
      ∀ L : DerivedCategory X.Modules,
        (∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj L).IsQuasicoherent) →
        (∀ i : ℤ, a ≤ i → i ≤ b → IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj L)) →
        Subsingleton (K ⟶ L) := by
  obtain ⟨bK, hKLE⟩ :=
    DCAG.AlgebraicGeometry.PerfectCohomology.exists_isLE_of_isPerfect X K hK
  exact exists_window_subsingleton_hom_of_isPerfect X RΓ α K hK (dualData X RΓ α K hK) bK hKLE

end MainGeneral

end DCAG.DerivedQCoh

end
