/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperCoherentFiniteType/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ProperCoherentImage.Devissage
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionCoherentImage.Basic
public import SchemeTheory.CohomologyOfSchemes.QcohInduction.Basic
public import SchemeTheory.CohomologyOfSchemes.UniformVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic

/-!
# Higher direct images: coherence is finite type, and the dévissage reduction is lossless

[Stacks, Tag 02O5] asserts that for a proper morphism `f : X ⟶ S` to a locally Noetherian
scheme and a coherent `𝒪_X`-module `F`, every higher direct image `R ⁱ f_* F` is coherent, and
that the ordinary direct image `f_* F` is coherent. Neither assertion is proved here; the source
reaches them through Chow's lemma and the projective case of [Stacks, Tag 02O4], and neither of
those is available.

Two files already reduce Tag 02O5. `ProperCoherentImage.Basic` proves that the first assertion
is *equivalent* to its special case over an affine base, and `ProperCoherentImage.Devissage`
proves that the affine-base case *follows from* the integral-ideal case together with the
irreducible case of [Stacks, Tag 01YF]. This file does two further things.

**First, the kernel clause of coherence drops out of the statement entirely.** A proper morphism is
quasi-compact and quasi-separated, so `R ᵖ f_* F` is quasi-coherent for every `p : ℤ` by
[Stacks, Tag 01XJ]; and on a locally Noetherian scheme a quasi-coherent module is coherent as
soon as it is of finite type, by (2) ⇒ (1) of [Stacks, Tag 01XZ]. So for such `f` the predicate
`(R ᵖ f_* F).IsCoherent` is *equivalent* to `(R ᵖ f_* F).IsFiniteType`, and the whole statement is
equivalent to a statement about finite type alone. Nothing of the two conditions of
[Stacks, Tag 01BV] survives except the first.

**Second, `ProperCoherentImage.Devissage`'s reduction is in fact an equivalence.** Its
implementation notes record the converse as unavailable, for a reason they name: deriving the
integral-ideal case from the affine-base case needs the direct image of a quasi-coherent ideal
sheaf along a closed immersion to be coherent, and "neither *quasi-coherent of finite type on a
locally Noetherian scheme is coherent* nor *coherence of a pushforward along a closed immersion*
is proved in this repository". **Both of those are in fact available** — the first as
`DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isQuasicoherent_of_isFiniteType`, the
second, in exactly the needed form, as
`AlgebraicGeometry.ClosedImmersionCoherentImage.isCoherent_pushforward_submodule_unit` — so the
converse is a composition, and the dévissage route gives nothing away.

## Implementation notes

**Which coherence predicate.** As in `ProperCoherentImage.Basic`, the predicate here is the root
`SheafOfModules.IsCoherent` of
`library/Preliminaries/SheavesOfModules/Category/ModuleCat/Sheaf/CoherentFinitePresentation.lean`,
which is what
`F.IsCoherent` means for `F : X.Modules`. The namespace deliberately avoids a `Stacks.` prefix:
inside one, `SheafOfModules.IsCoherent` resolves to the separate constant
`DCAG.SheafOfModules.IsCoherent`. Verified by elaboration rather than assumed — both
`DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isQuasicoherent_of_isFiniteType` and
`AlgebraicGeometry.ClosedImmersionCoherentImage.isCoherent_pushforward_submodule_unit` print
their conclusion as the root constant under `pp.fullNames`, so no bridge along
`AlgebraicGeometry.CoherentAbelian.isCoherent_iff_stacksIsCoherent` is needed.

**Three instances that do not synthesize and are supplied by hand.** `QuasiCompact f` and
`QuasiSeparated f` *do* follow from `IsProper f` by instance search. These do not:
`IsLocallyNoetherian X` from `IsProper f` and `IsLocallyNoetherian S` (it is
`AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian`), `F.IsQuasicoherent` from
`F.IsCoherent` (it is the first half of
`DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent`), and
quasi-coherence of `R ᵖ f_* F`, where
`DCAG.AlgebraicGeometry.QuasicoherentPushforwardInduction.higherDirectImage_isQuasicoherent` is an
instance
but is not found through the `def` `Scheme.Modules`.

**The degree range.** `isCoherent_rightDerivedPlus_iff_isFiniteType` is stated for `p : ℤ`, not
for `p : ℕ`, because both of its inputs are: [Stacks, Tag 01XJ]'s quasi-coherence holds for every
integer, and the negative degrees are already known to be coherent outright by
`AlgebraicGeometry.CoherentAbelian.isCoherent_higherDirectImage_of_neg`. The assertions of Tag 02O5
are then the `ℕ`-indexed specialisations.

**Why `exists_isCoherent_rightDerivedPlus_of_le` needs no conditional hypothesis.** The bound
is produced by
`DCAG.AlgebraicGeometry.UniformVanishing.exists_isZero_rightDerived_pushforward`,
which quantifies the module *inside* the existential, so one bound serves every quasi-coherent
module at once; above it the higher direct image is a zero object, and a zero object is coherent
because coherence is a weak Serre class. It is therefore a genuinely unconditional fragment of
the tag's first assertion — but only a fragment: the degree is bounded below by an `n` that
depends on `f`, so it is not a covering set for the label, which quantifies over all `i : ℕ`.

**No tag is attached, and none is earned.** Both of [Stacks, Tag 02O5]'s labels — its "higher
direct images" label and its "ordinary direct image" label — name unconditional assertions over
all degrees. Every statement below either carries a hypothesis the tag lacks (the affine-base
case, the integral-ideal case, the irreducible case of [Stacks, Tag 01YF], or finite type of the
conclusion) or restricts the degree range. A labelled assertion may not carry a hypothesis the
tag lacks, so attaching either label here would record as proved something that is not.

## References

* [Stacks Project, Tag 02O5](https://stacks.math.columbia.edu/tag/02O5)
* [Stacks Project, Tag 02O4](https://stacks.math.columbia.edu/tag/02O4)
* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
* [Stacks Project, Tag 01Y6](https://stacks.math.columbia.edu/tag/01Y6)
* [Stacks Project, Tag 01YF](https://stacks.math.columbia.edu/tag/01YF)
* [Stacks Project, Tag 01BV](https://stacks.math.columbia.edu/tag/01BV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.ProperCoherentFiniteType

attribute [local instance] HasDerivedCategory.standard

/-! ### An unconditional fragment: coherence in all high degrees -/

/-- **A zero sheaf of modules is coherent.** Coherence is a weak Serre class, so it holds on any
object isomorphic to zero. -/
theorem isCoherent_of_isZero {S : Scheme.{u}} {M : S.Modules} (hM : IsZero M) : M.IsCoherent :=
  ObjectProperty.prop_of_isZero
    (P := fun N : SheafOfModules.{u} S.ringCatSheaf => N.IsCoherent) hM

end AlgebraicGeometry.ProperCoherentFiniteType

end
