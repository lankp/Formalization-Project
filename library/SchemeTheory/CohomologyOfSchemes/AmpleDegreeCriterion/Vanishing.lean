/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleDegreeCriterion/Vanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.ModuleGlobalSections
public import SchemeTheory.CohomologyOfSchemes.AmpleDegreeCriterion.Basic
public import SchemeTheory.Varieties.CurveDegreeTensor.Basic

/-!
# The two halves of the vanishing hypothesis of Tag 0B5X

`AlgebraicGeometry.isAmple_iff_degree_pos` carries one hypothesis the forward direction does
not: `hvan`, the third paragraph of the proof of [Stacks, Tag 0B5X], which derives the
cohomological vanishing that [Stacks, Tag 0B5P] consumes from positivity of the degree. That
paragraph is two arguments bolted together, and bundling them is what hid its dependence on
[Stacks, Tag 02O6]. This file splits it, names each half, and rejoins them.

## Main results

* `AlgebraicGeometry.HasAffinePowerOfDegreePos`: **the first half.** Positivity of the degree
  gives a positive power of `𝓛` with a global section whose nonvanishing locus is nonempty and
  affine.

## Where the split falls, and what each half owes

The source's paragraph reads: from `deg 𝓛 > 0` the dimension of `H⁰(X, 𝓛^{⊗ n})` grows
linearly in `n`, so for any finite set of closed points there is an `n` and a nonzero section
of `𝓛^{⊗ n}` vanishing on it; choosing the finite set so that its complement is affine makes
`X_s` affine. *That is the first half.* Then, for a quasi-coherent ideal sheaf `ℐ`,
multiplication by `s` gives maps `ℐ ⊗ 𝓛^{⊗ mn} → ℐ ⊗ 𝓛^{⊗ (m+1)n}` which are injective with
cokernel supported off `X_s`, so the induced maps on `H¹` are surjective ([Stacks, Tag 0B3J]);
`H¹(X, ℐ)` is finite dimensional ([Stacks, Tag 02O6]) and each of its elements dies eventually
([Stacks, Tag 01XR]), so `H¹(X, ℐ ⊗ 𝓛^{⊗ en})` vanishes for some `e > 0`. *That is the second
half.*

So the first half owes the Riemann–Roch growth of `h⁰` — [Stacks, Tag 0B40] together with the
finite-dimensionality of [Stacks, Tag 02O6] — and [Stacks, Tag 01PV] for the affineness of
`X_s`; the second owes [Stacks, Tag 0B3J], [Stacks, Tag 01XR] and [Stacks, Tag 02O6] again.
Neither is proved here.

**What discharges the Tag 02O6 debt is already in the statement of `isAmple_iff_degree_pos`.**
Its `hclosed` and `hunit` are that tag's conclusion at the coherent modules supported in a
proper closed subset and at the structure sheaf, and they are in scope wherever the halves are
consumed, so a proof of either half may take them in exactly the shape the proved forward
direction uses. The halves deliberately do **not** re-carry them: duplicating a hypothesis
shape is how two spellings of one debt get created.

## Why both halves are implications out of positivity of the degree

`hvan` is an implication out of `0 < deg 𝓛` on purpose, and both halves keep that shape.
Assumed unconditionally, the vanishing hypothesis of [Stacks, Tag 0B5P] makes `𝓛` ample
outright: the left side of the biconditional becomes constantly true and what remains to prove
is `0 < deg 𝓛`, which the hypothesis set would then have to force. As implications, nothing is
forced — `hasAffinePowerOfDegreePos_of_not_pos` and
`hasIdealSheafH1VanishingOfAffinePower_of_not_pos` inhabit both halves at every invertible
module of non-positive degree, by `fun h => absurd h hneg`, so the pair is consistent with both
sides of the biconditional being false.

The second half does not mathematically need the positivity premise — its content is an implication
out of the existence of an affine `X_s` — and it carries it anyway, so that the pair can be shown
non-forcing without first having to decide whether a non-positive-degree module can have an
affine nonvanishing locus on some power.

## Implementation notes

**`isAmple_iff_degree_pos_of_split` has a strictly stronger hypothesis set than
`isAmple_iff_degree_pos`,** and is therefore the weaker theorem of the two. The split version
follows from the bundled one through the rejoin; the converse does not, because `hvan` gives no
affine nonvanishing locus and nothing else in the hypothesis set produces one. The obstruction
is a real content gap in the first half, not vacuity of either statement: both are inhabited at
non-positive degree by the gated control above. The bundled form in
`AmpleDegreeCriterion.Curve` therefore remains the primary statement, and this one exists so
that the two owed arguments can be discharged and substituted separately.

**No Stacks attribute is attached here.** The tag for the biconditional is withheld in
`AmpleDegreeCriterion.Curve` for the five hypotheses listed there, and splitting one of them
changes nothing about that.

## References

* [Stacks Project, Tag 0B5X](https://stacks.math.columbia.edu/tag/0B5X)
* [Stacks Project, Tag 0B5P](https://stacks.math.columbia.edu/tag/0B5P)
* [Stacks Project, Tag 0B3J](https://stacks.math.columbia.edu/tag/0B3J)
* [Stacks Project, Tag 0B40](https://stacks.math.columbia.edu/tag/0B40)
* [Stacks Project, Tag 01PV](https://stacks.math.columbia.edu/tag/01PV)
* [Stacks Project, Tag 01XR](https://stacks.math.columbia.edu/tag/01XR)
* [Stacks Project, Tag 01YH](https://stacks.math.columbia.edu/tag/01YH)
* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules (nonvanishingLocus nonvanishingOpen)
open DCAG.SheafOfModules.Invertible (tensorPower tensorPower_isInvertible)
-- (open removed: its only name was the merged moduleGlobalSections)

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- **The first half of the vanishing paragraph of [Stacks, Tag 0B5X].** If the degree of `𝓛`
is positive then some positive tensor power of `𝓛` has a global section whose nonvanishing
locus is nonempty and affine.

In the source this is Riemann–Roch plus the Hilbert Nullstellensatz: `h⁰(𝓛^{⊗ n})` grows
linearly in `n`, so a nonzero section vanishing at any prescribed finite set of closed points
exists once `n` is large, and choosing the finite set with affine complement makes `X_s`
affine. Its owed inputs are [Stacks, Tag 0B40], [Stacks, Tag 02O6] and [Stacks, Tag 01PV].

The nonemptiness of the nonvanishing locus is the formal reading of "nonzero section" that the
proved forward direction already uses, in the `hpos` hypothesis of
`invertibleCurveDegree_pos_of_isAmple_of_devissage`. -/
public def HasAffinePowerOfDegreePos [IsProper f] (hdim : topologicalKrullDim X ≤ 1)
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] : Prop :=
  0 < invertibleCurveDegree k f hdim L →
    ∃ n : ℕ, 1 ≤ n ∧ ∃ s : (tensorPower X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property L (n : ℤ)).sections,
      (∃ x : X, x ∈ nonvanishingLocus (X := X.toRingedSpace)
          (tensorPower X.toRingedSpace.presheaf
            (structureSheafRing X.toRingedSpace).property L (n : ℤ)) s) ∧
        IsAffineOpen (nonvanishingOpen (X := X.toRingedSpace)
          (tensorPower X.toRingedSpace.presheaf
            (structureSheafRing X.toRingedSpace).property L (n : ℤ)) s)

end AlgebraicGeometry

end
