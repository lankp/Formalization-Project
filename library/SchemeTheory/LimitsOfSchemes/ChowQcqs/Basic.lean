/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChowQcqs/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Connected
public import SchemeTheory.LimitsOfSchemes.ChowFiniteType.Basic
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.LimitsOfSchemes.CofilteredLimits.Basic
public import SchemeTheory.LimitsOfSchemes.ChowLemmaReduction
public import SchemeTheory.LimitsOfSchemes.ChowLemma
public import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.OneAffineOpenStep
public import SchemeTheory.LimitsOfSchemes.IndexHomUniverse
public import SchemeTheory.LimitsOfSchemes.SeparatedFinitePresentationEmbedding
public import SchemeTheory.MorphismsOfSchemes.Dominant.GenericPoints
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Chow's lemma over a quasi-compact quasi-separated base

Let `S` be quasi-compact and quasi-separated and let `f : X ⟶ S` be separated and of finite
type. **Chow's lemma** ([Stacks, Tag 0202]) produces a proper surjective `π : X' ⟶ X` with `X'`
immersed in a projective space over `S`, compatibly with the maps to `S`. When `X` has only
finitely many irreducible components, the **variant** [Stacks, Tag 0203] produces in addition a
dense open `U ⊆ X` over which `π` is an isomorphism.

Both are proved here from Chow's lemma over a *Noetherian* base ([Stacks, Tag 0200], formalized as
`AlgebraicGeometry.hasDenseChowModification`) by absolute Noetherian approximation.

## The two proofs

Tag 0202 needs nothing beyond base change. Reduction 1 replaces `X` by a scheme `Y` that is
separated and of finite presentation over `S` and into which `X` closed-immerses
([Stacks, Tag 01ZJ]); reduction 2 writes `S = lim Sᵢ` as a limit of Noetherian schemes with
affine transitions ([Stacks, Tag 01ZA]), descends `Y` to a separated `Yᵢ` of finite presentation
over a stage ([Stacks, Tag 01ZM] part (1) and [Stacks, Tag 01ZQ]), applies Tag 0200 there and
base changes the modification back. Both reductions are already available: the second is
`AlgebraicGeometry.hasChowModification_of_finitePresentation`, which carries Tag 0200 as the
hypothesis `AlgebraicGeometry.ChowOverNoetherianBase`, and that hypothesis is discharged here by
`AlgebraicGeometry.chowOverNoetherianBase`.

Tag 0203 cannot be had the same way, because **a dense open does not survive base change**: the
dense open of `Xᵢ` that Tag 0200 returns pulls back to an open of `X = S ×_{Sᵢ} Xᵢ` which need
not be dense. The Stacks proof therefore keeps the whole limit in play. Having descended `Y` to
`Y₁` over a stage `i₁`, it forms the inverse system `Yⱼ = Sⱼ ×_{S_{i₁}} Y₁` for `j ≥ i₁`, whose
limit is `Y`; the finitely many generic points of `X` have pairwise non-specializing images at
some stage `j` of that system, because non-specialization in a cofiltered limit of schemes with
affine transitions is witnessed at a stage. Tag 0200 is then applied not to `Yⱼ` but to the
**scheme-theoretic image** `Z` of `X ⟶ Yⱼ`: the generic points of `X` map to generic points of
`Z` ([Stacks, Tag 01RL] and the dominance of `X ⟶ Z`), so the dense open of `Z` contains all of
them, and its preimage in `X` contains every generic point of `X` and is therefore dense.

## Implementation notes

`AlgebraicGeometry.hasDenseChowModification_of_baseChange` is the transport step, and it is
stated with the hypothesis that `X ⟶ Z ×_T S` is an immersion rather than that `X ⟶ Z` is one:
that is what the closed immersion of Tag 01ZJ supplies after `Z` is replaced by a stage model,
and it is exactly what makes the pulled-back modification immerse into `ℙⁿ_S`. The
identification `ℙⁿ_T ×_T S ≅ ℙⁿ_S` is `AlgebraicGeometry.ProjectiveSpace.baseChangeIso`.

The inverse system `Yⱼ` and its limit cone are those of
`AlgebraicGeometry.pullbackDiagram` and `AlgebraicGeometry.isLimitPullbackCone` (Tag 01YZ),
indexed by `CategoryTheory.Over i₁`. They are nevertheless *respelled* here as a structure
literal definitionally equal to them, inheriting the functor and cone laws from the library
versions. The reason is transparency: `(pullbackDiagram D i₁ Y₁.hom).obj j` reaches
`Limits.pullback (D.map j.hom) Y₁.hom` only by unfolding semireducible definitions, so a
composite such as `a ≫ cE.π.app j` is not type-correct at reducible transparency and every
`rw` touching it fails. Written as a structure literal the same reductions are projections,
which `rw` can see.

For the same reason the pullback calculations below are done with explicit
`CategoryTheory.Limits.pullback.lift_fst` and `pullback.lift_snd` terms rather than `simp`:
those lemmas do not fire here, because the `simp`-normal form of a pullback would require
unfolding `CategoryTheory.Limits.getLimitCone`, whose definition this module does not expose.

## References

* [Stacks Project, Tag 0202](https://stacks.math.columbia.edu/tag/0202)
* [Stacks Project, Tag 0203](https://stacks.math.columbia.edu/tag/0203)
* [Stacks Project, Tag 0200](https://stacks.math.columbia.edu/tag/0200)
* [EGA II, Theorem 5.6.1(b)]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### Generic points -/

/-- **A dense open of a Noetherian space contains every generic point.** An irreducible
component has a nonempty open subset, which the dense open meets; a generic point of that
component lies in every open meeting the component. -/
theorem genericPoints_mem_of_dense {T : Type*} [TopologicalSpace T] [NoetherianSpace T]
    (V : Opens T) (hV : Dense (V : Set T)) (η : genericPoints T) : η.1 ∈ V := by
  obtain ⟨W, hW, hne, hsub⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ η.2
  obtain ⟨x, hxV, hxW⟩ := hV.exists_mem_open hW hne
  exact ((genericPoints.isGenericPoint η).mem_open_set_iff V.isOpen).2 ⟨x, hsub hxW, hxV⟩

end AlgebraicGeometry

end
