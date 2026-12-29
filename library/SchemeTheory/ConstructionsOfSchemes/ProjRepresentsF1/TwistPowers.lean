/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjRepresentsF1/TwistPowers.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.Statement
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import Preliminaries.SheavesOfModules.ProjTwistMono.Trivialized
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOfModules.Ample.AmpleCriteria

/-!
# The twists are tensor powers: from invertibility to surjectivity

`DCAG.AlgebraicGeometry.ProjRepresentsF1.TwistsAreTensorPowers` is the sole open mathematical
input to the canonicality clause of Tag 01O4, isolated by
`DCAG.AlgebraicGeometry.ProjRepresentsF1.isCanonicalTwistPair_iff`: the canonical comparison
out of the tensor algebra of the degree-one twist is an *isomorphism* in every nonnegative
degree. Degree one is free, by `isIso_pairTwistComparison_app_one`.

This file weakens what remains from an isomorphism to a **surjection**. Both sides of the
comparison are invertible sheaves of modules on the relative `Proj` — the target by the closed
sibling clause of this very tag, the source because the tensor powers of an invertible sheaf are
invertible — and an epimorphism between invertible sheaves of modules on a scheme is an
isomorphism. So `TwistsAreTensorPowers` holds as soon as the comparison is epi in each degree,
which is `twistsAreTensorPowers_iff_epi`.

## Main results

* `DCAG.AlgebraicGeometry.ProjRepresentsF1.isIso_twistMultiplicationMap_of_adjoin`: on an
  *absolute* `Proj` of a ring generated in degree one, the multiplication
  `𝒪(n) ⊗ 𝒪(m) ⟶ 𝒪(n + m)` is an isomorphism, in all integer degrees. This is the absolute
  shadow of the remaining gap, recorded here because it is the next input (see below).

## Implementation notes

**There are two unrelated tensor powers in this library, and only one of them is the bundle's.**
`SheafOfModules.tensorPower J F n` is `ℕ`-indexed, defined by the three-case recursion
`0 ↦ 𝒪`, `1 ↦ F`, `n + 2 ↦ F ⊗ (n + 1)`, and is the one the field `tensorPieceIso` of
`SheafOfModules.TensorExteriorSymmetricAlgebras` identifies the homogeneous pieces with.
`DCAG.SheafOfModules.TensorPower.tensorPower O hO L n` is `ℤ`-indexed, defined only for
invertible `L` as the image of the unit under a power of the tensoring autoequivalence, and it
is the one Tag 01CU's `DCAG.SheafOfModules.isInvertible_tensorPower` is about. That lemma
therefore does **not** apply here, and `isInvertible_tensorPowerNat` below is proved by its own
recursion over the bundle's three cases; the name carries `Nat` for exactly this reason. The
recursion is sound because `SheafOfModules.tensorPower J L (n + 2)` and
`DCAG.SheafOfModules.TensorSheafification.tensorSheaf X.presheaf X.ringCatSheaf.2 L
  (SheafOfModules.tensorPower J L (n + 1))`
are equal by `rfl`, as are `DCAG.SheafOfModules.TensorSheafification.structureSheaf X.presheaf
  X.ringCatSheaf.2` and
`X.ringCatSheaf`, so Tag 01CT's `isInvertible_tensorSheaf` applies to the successor case with no
transport.

**Three lemmas are applied with all arguments explicit.** `isInvertible_tensorSheaf`,
`isInvertible_of_iso` and `isIso_of_epi_of_isInvertible` carry their invertibility hypotheses as
instance arguments, and instance search does not find them: the sheaf of rings is reached as
`(sheafToPresheaf _ CommRingCat).obj X.sheaf` rather than as `X.presheaf`, and the class takes
the sheaf condition as a *value*, so two spellings of one proof do not match syntactically. This
is the same Category-instance mismatch recorded in
`StacksFrontier.AlgebraicGeometry.ProjRepresentsF1.TwistComparison`, met in its instance-argument
form rather than its `rw` form.

**The two invertibility classes both occur and neither can be dropped.** `F1Pair.invertible`
supplies `DCAG.SheafOfModules.IsInvertible`, which is the class Tag 01CU's tensor-power API is
stated for, so the induction runs there; `isIso_of_epi_of_isInvertible` consumes
`AlgebraicGeometry.SheafOfModules.IsInvertible`, which is the class
`TwistMapsInvertible.twistData_isInvertible` produces for the target. The crossing is done once,
in `isInvertibleModule_tensorPiece`, by
`DCAG.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible`.

## What remains, and what the next input is

**`TwistsAreTensorPowers` is not proved, and no project tag is attached in this directory.** What
this file leaves is epimorphy of the comparison in degree zero and in the degrees at least two.
The degrees at least two are no longer open: the induction over degrees, using the field
`tensorPieceIso_mul_left` of the bundle, is
`DCAG.AlgebraicGeometry.ProjRepresentsF1.isIso_hom_app_succ` of
`StacksFrontier.AlgebraicGeometry.ProjRepresentsF1.TensorAlgebraMul`, and its input on the twist
side is the multiplication clause of this same tag,
`DCAG.AlgebraicGeometry.TwistMapsInvertible.twistData_isIso_mulSheaf`. The bidegree `(1, k)`
compatibility between `tensorPieceIso` and the graded multiplication, which nothing in the
library stated, is `isIso_generatorMul_tensorGenerator` there. So what remains of
`TwistsAreTensorPowers` is **degree zero alone**, which is
`twistsAreTensorPowers_iff_isIso_app_zero`, and it holds as soon as the degree-zero twist is the
structure sheaf (`twistsAreTensorPowers_of_pieceZeroIsoUnit`).

The absolute multiplication statement `isIso_twistMultiplicationMap_of_adjoin` below is
therefore no longer the next input; it is recorded as the absolute shadow of the relative
multiplication clause, whose relative form is proved.

**The pair's `degreeOneSurjective` is no longer open, and of it this file supplies only the
covering family.** That clause is epimorphy of `π^* A₁ ⟶ 𝒪(1)`, and it is proved — for the
transpose of the homogeneous-section map of any twist datum of an algebra generated in degree
one — by `DCAG.AlgebraicGeometry.RelativeProjDegreeOne.epi_psiTranspose`. What this file
contributes to that proof is `iSup_basicOpen_degreeOne_eq_top` below, the covering family on a
chart, consumed through
`DCAG.AlgebraicGeometry.ProjDegreeOneTriv.exists_mem_basicOpen_degreeOne`.

Two claims of an earlier draft of this docstring are false, and are corrected here rather than
deleted, because each cost a later reader a search. The trivializing section of Tag 01MS *is*
identified with `degreeSection 𝒜 1 f`, by
`DCAG.AlgebraicGeometry.ProjDegreeOneTriv.degreeOneSection_eq_trivializingSection`, which also
reads off that a degree-one element freely generates `𝒪(1)` on its own standard open; the
identification is in a file of its own, which is why it is invisible to a grep of
`ProjTrivialization`. And the library's only epimorphy criterion for a morphism into a twisting
sheaf is not the Tag 01N0 comparison: the criterion the proof uses is the local one,
`DCAG.SheafOfModules.StalkEpiMono.epi_of_exists_sections`, which asks for a lift of each
section near each point and so needs neither a faithful pushforward nor an inducing base map.
What had genuinely been missing was the *relative* half — `ChartData.mapSection`, the chart
identification read on sections, was stated and used only at the top open of a chart, so no
absolute statement about a standard open could be carried through it. That is supplied by
`SchemeTheory.ConstructionsOfSchemes.RelativeProjDegreeOne.Chart`.

That is about *proving* `degreeOneSurjective` for the universal pair. The opposite direction —
*consuming* it, for an arbitrary pair on an arbitrary test scheme — is no longer open:
`StacksFrontier.AlgebraicGeometry.ProjRepresentsF1.DegreeOneCover` turns the clause into an open
cover of the test scheme on which a named degree-one image is a basis of `ℒ`
(`iSup_nonvanishingChart_pairGeneratingSections_eq_top`), whenever `𝒜₁` is generated by global
sections, and trivializes `ℒ` on each member.

## References

* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01CT](https://stacks.math.columbia.edu/tag/01CT)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01MW](https://stacks.math.columbia.edu/tag/01MW)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjInvertibleLocus
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjTwists

namespace DCAG.AlgebraicGeometry.ProjRepresentsF1

universe u w

/-! ### The absolute input -/

section Absolute

variable {R : Type u} {σ : Type w} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- **On an absolute `Proj` of a graded ring generated in degree one the multiplication of twists
is an isomorphism**, in all integer degrees: `𝒪(n) ⊗ 𝒪(m) ⟶ 𝒪(n + m)`.

Generation in degree one makes the degree-one ratio locus the whole of `Proj`, and the
multiplication maps are isomorphisms over the ratio locus. Both halves are proved elsewhere; this
composes them. The transport is the substitution of `1 * n` for `n`,
done after `revert` because the index occurs in the type of the morphism. -/
public theorem isIso_twistMultiplicationMap_of_adjoin
    (hgen : Algebra.adjoin (𝒜 0) (𝒜 1 : Set R) = ⊤) (n m : ℤ) :
    IsIso (twistMultiplicationMap 𝒜 n m) := by
  have key := DCAG.AlgebraicGeometry.TwistTensor.isIso_twistMultiplicationMap_of_ratioLocus_eq_top
      𝒜 (k := 1)
      (DCAG.AlgebraicGeometry.ProjTwistMono.ratioLocus_eq_top_of_adjoin_coe_degree_one 𝒜 hgen 1)
      n m
  revert key
  rw [Nat.cast_one, one_mul, one_mul]
  exact id

/-- **The standard opens of the homogeneous elements of degree one cover an absolute `Proj` of a
ring generated in degree one.**

This is Mathlib's `AlgebraicGeometry.Proj.iSup_basicOpen_eq_top'` instantiated at the inclusion
of `𝒜 1`, with the generating set at the spelling the relative-`Proj` statements use. The library
performs that instantiation inside the proof of
`DCAG.AlgebraicGeometry.ProjShared.ratioLocus_eq_top_of_adjoin_degree_one` and nowhere states
it on its own; it is recorded here because it is the covering family on which the degree-one
surjectivity of Tag 01O4's universal pair has to be checked. -/
public theorem iSup_basicOpen_degreeOne_eq_top
    (hgen : Algebra.adjoin (𝒜 0) (𝒜 1 : Set R) = ⊤) :
    (⨆ f : 𝒜 1, AlgebraicGeometry.Proj.basicOpen 𝒜 (f : R)) = ⊤ :=
  AlgebraicGeometry.Proj.iSup_basicOpen_eq_top' 𝒜 (fun f : 𝒜 1 => (f : R))
    (fun f => ⟨1, f.2⟩)
    (by rw [DCAG.AlgebraicGeometry.ProjTwistMono.range_coe_degree_one]; exact hgen)

end Absolute

end DCAG.AlgebraicGeometry.ProjRepresentsF1

end
