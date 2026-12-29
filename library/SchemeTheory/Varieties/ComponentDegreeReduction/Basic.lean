/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ComponentDegreeReduction/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.ClosedPushforward.Coherent
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionEuler.Basic
public import SchemeTheory.CohomologyOfSchemes.EulerCharVanishing.Basic
public import SchemeTheory.PropertiesOfSchemes.FiberRank.Basic
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.Tags.StacksAttribute

/-!
# [Stacks, Tag 0AYW], paragraph 1: the reduction to the irreducible case

The proof of [Stacks, Tag 0AYW](https://stacks.math.columbia.edu/tag/0AYW) opens by reducing to
an irreducible `X`. For each one-dimensional irreducible component `Cᵢ` of `X` it forms the open
`Uᵢ = X ∖ (⋃_{j ≠ i} Cⱼ)`, takes `Xᵢ ⊆ X` to be the **scheme-theoretic closure** of `Uᵢ`
([Stacks, Tag 01RG]), and applies [Stacks, Tag 0AYU] to `X' = ∐ Xᵢ ⟶ X`. Since `Cᵢ` sits inside
`Xᵢ` with the multiplicity it has in `X`, the general case follows from the irreducible one.

## The schemes `Xᵢ` are already in Mathlib

`AlgebraicGeometry.Scheme.irreducibleComponent` is exactly that construction: the closed
subscheme of a Noetherian `X` cut out by `(irreducibleComponentOpen X Z).ι.ker`, the kernel of
the restriction to the complement of the union of the other irreducible components — i.e. the
scheme-theoretic image of `Uᵢ ↪ X`. It comes with `Scheme.irreducibleComponentι`, an
`IsClosedImmersion` instance, an `IrreducibleSpace` instance on the subscheme, and
`CategoryTheory.IsIso (X.irreducibleComponentι Z hZ)` when `X` is already irreducible — which is
paragraph 1's base case. Nothing of that has to be built here.

What this file supplies is the input that unlocks it and the arithmetic that consumes it.

## Main results

The elided prefix is `AlgebraicGeometry`.

* `isCoherent_of_isFiniteLocallyFreeOfRank`: a finite locally free module of constant rank on a
  locally Noetherian scheme is coherent.

## Implementation notes

**`𝒫` is taken as an extension, not as a biproduct.** The Stacks proof takes
`𝒫 = g_*𝒪_{X'}` for `X' = ∐ Xᵢ`, which for two components is the biproduct
`(i₁)_*𝒪_{Z₁} ⊞ (i₂)_*𝒪_{Z₂}`. The statement below assumes only a short exact sequence
`0 ⟶ (i₁)_*𝒪_{Z₁} ⟶ 𝒫 ⟶ (i₂)_*𝒪_{Z₂} ⟶ 0`, which the biproduct supplies through
`AlgebraicGeometry.biprodShortComplexSplitting`. That is weaker than being the biproduct, and it
is also what makes the proof possible: writing `⊞` for these two particular modules fails
`synthInstanceFailed` on `HasBinaryBiproduct` *even with that instance in the binder list*, while
the same `⊞` elaborates for two anonymous modules of the same type. Additivity of `χ` needs only
exactness, not splitness — `AlgebraicGeometry.eulerCharacteristic_add_of_shortExact_of_outer` —
and tensoring the sequence with the flat `ℰ` keeps it exact, so no distributivity of the tensor
product over a biproduct is needed anywhere. Mathlib's distributivity isomorphism
`CategoryTheory.rightDistributor` is therefore not needed here.

**The vanishing input of [Stacks, Tag 01XJ] is free here.**
`AlgebraicGeometry.exists_isZero_cohomologyOverField_of_isProper` gives one bound `N` uniformly
in the quasi-coherent module, and coherence implies quasi-coherence, so the `hvan` hypotheses of
the two-out-of-three additivity are discharged from `[IsProper f]` alone. Only the finite
dimensionality of [Stacks, Tag 02O6] is carried, in the same shape as in
`StacksFrontier/AlgebraicGeometry/CurveDegreeInvariance/Basic.lean`.

**No attribute for [Stacks, Tag 0AYW], [Stacks, Tag 0AYU] or [Stacks, Tag 01RG] is attached.**
Nothing here states one of those tags: the degree identities carry the two short exact sequences,
[Stacks, Tag 02O6] and clause (5) of [Stacks, Tag 0AYT] as hypotheses, and the component
construction is Mathlib's, not this file's.

**A general closed immersion lowers the dimension bound too**, and that statement is already
proved as `DCAG.ComponentIntersection.topologicalKrullDim_le_of_isClosedImmersion`
(`library/SchemeTheory/Varieties/IrreducibleComponentSubscheme/Basic.lean`); it is not
restated here, only used in the specialised form above.

**The components of [Stacks, Tag 0AYW] come in two flavours and they are different schemes.**
Paragraph 1's `Xᵢ` is the scheme-theoretic closure above, which is in general *not* reduced and
carries the multiplicity; paragraph 2's `Cᵢ` is the *reduced* induced structure
`(Scheme.IdealSheafData.vanishingIdeal ⟨closure {ξ}, _⟩).subscheme`, which is what the
`reducedComponent` declarations and `DCAG.ComponentIntersection` use. `Scheme.irreducibleComponent`
is the
former.

## References

* [Stacks Project, Tag 0AYW](https://stacks.math.columbia.edu/tag/0AYW)
* [Stacks Project, Tag 0AYU](https://stacks.math.columbia.edu/tag/0AYU)
* [Stacks Project, Tag 01RG](https://stacks.math.columbia.edu/tag/01RG)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-! ### Noetherianness, and the component subschemes it licenses -/

/-- **A finite locally free module of constant rank on a locally Noetherian scheme is
coherent**, by [Stacks, Tag 01XZ].

This is `AlgebraicGeometry.SheafOfModules.isCoherent_of_isFiniteLocallyFreeOfRank_of_isCurve`
with `[IsCurve k f]` weakened to `[IsLocallyNoetherian X]`, which is all that
[Stacks, Tag 01XZ] asks for. -/
theorem isCoherent_of_isFiniteLocallyFreeOfRank {X : Scheme.{u}} [IsLocallyNoetherian X]
    (E : X.Modules) (n : ℕ) [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E n] :
    SheafOfModules.IsCoherent E :=
  @DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X _ E
    (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{u, u, u} E n)

end AlgebraicGeometry

end
