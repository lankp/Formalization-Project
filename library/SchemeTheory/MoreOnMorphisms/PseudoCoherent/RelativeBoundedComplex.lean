/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/RelativeBoundedComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.AffinePairLocality
public import Preliminaries.CohomologyOfSheaves.BoundedComplex
public import Preliminaries.SheavesOnSpaces.OneDimensionalLocal.Basic

/-!
# A locally bounded above complex with relatively pseudo-coherent terms

Let `f : X ⟶ S` be a morphism of schemes locally of finite type and let `𝓕` be a complex of
`𝒪_X`-modules which is bounded above on a neighbourhood of every point. If the term `𝓕ⁱ` is
`(m - i)`-pseudo-coherent relative to `S` for every `i`, then `𝓕` is `m`-pseudo-coherent relative
to `S`. This is Stacks 09UP.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isZero_restrict_iff_forall_isZero_stalk`: vanishing of the
  restriction of a sheaf of modules to an open subscheme is vanishing of its stalks at the points
  of that open.

## Implementation notes

The content of the tag is the passage from the sheaf-level statement Stacks 09V7, proved as
`AlgebraicGeometry.RingedSpace.isPseudoCoherentComplexFrom_of_locally_boundedAbove`, to the
relative one. As for Stacks 09UL, the reduction is not immediate from the definition of
Stacks 09UI, because each term of the complex comes with its own affine covers and closed
immersions while the conclusion has to be proved at a single one. Stacks 09UJ supplies both
halves of the fix: it turns relative `m`-pseudo-coherence into a condition at every compatible
pair of affine opens, and — through
`AlgebraicGeometry.Scheme.Hom.IsPseudoCoherentFromOnAffinePair.forall_isClosedImmersion`, which
is Stacks 09VC — into a condition at every closed immersion over such a pair. One closed
immersion `i : U ⟶ 𝔸ⁿ_V`, which exists by
`AlgebraicGeometry.exists_isClosedImmersion_affineSpace_resLE`, therefore serves for every term
at once.

At that closed immersion the local condition is sheaf-level `m`-pseudo-coherence of the derived
pushforward (`AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFromAfterPushforward_iff`), and
restriction along an open immersion and pushforward along a closed immersion are both exact, so
the composite carries `𝓕` to a complex `𝓕'` on `𝔸ⁿ_V` with `𝓕'ⁱ = i_*(𝓕ⁱ|_U)` and carries the
derived object `Q(𝓕)` to `Q(𝓕')`.

On `𝔸ⁿ_V` only the *globally* bounded above case of Stacks 09V7,
`AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_Q_of_boundedAbove`, is needed: `U` is affine,
hence quasi-compact, so the local bounds on `𝓕` can be replaced by one bound valid on all of `U`
by `AlgebraicGeometry.exists_isZero_restrict_of_isCompact`, and a zero module is carried to a zero
module by `i_*`. That replacement is where vanishing of a sheaf of modules is recognised as a
condition on stalks.

The derived categories are the ones provided by `CategoryTheory.HasDerivedCategory.standard`,
which is made a local instance; there is no global instance, so a user of these results makes the
same declaration.

## References

* [The Stacks Project, Lemma 36.61.9 (09UP)](https://stacks.math.columbia.edu/tag/09UP)
* [The Stacks Project, Definition 36.61.1 (09UI)](https://stacks.math.columbia.edu/tag/09UI)
* [The Stacks Project, Lemma 36.61.5 (09UJ)](https://stacks.math.columbia.edu/tag/09UJ)
* [The Stacks Project, Lemma 36.61.2 (09VC)](https://stacks.math.columbia.edu/tag/09VC)
* [The Stacks Project, Lemma 20.46.14 (09V7)](https://stacks.math.columbia.edu/tag/09V7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### Vanishing of a sheaf of modules on an open subscheme -/

namespace Scheme.Modules

/-- **Vanishing of the restriction of a sheaf of modules to an open subscheme is a condition on
stalks.** The restriction of `M` to `U` is a zero object exactly when the stalk of `M` at every
point of `U` vanishes, because restriction along an open immersion commutes with taking stalks
(`AlgebraicGeometry.Scheme.Modules.restrictStalkNatIso`) and a sheaf of modules with vanishing
stalks is a zero object (`AlgebraicGeometry.isZero_of_forall_isZero_stalk`). -/
public theorem isZero_restrict_iff_forall_isZero_stalk {X : Scheme.{u}} (U : X.Opens)
    (M : X.Modules) :
    IsZero ((restrictFunctor U.ι).obj M) ↔ ∀ x ∈ U, IsZero (M.presheaf.stalk x) := by
  refine ⟨fun h x hx => ?_, fun h => isZero_of_forall_isZero_stalk _ fun y =>
    (h (U.ι.base y) y.2).of_iso ((restrictStalkNatIso U.ι y).app M)⟩
  have h₁ := (Functor.map_isZero (TopCat.Presheaf.stalkFunctor Ab.{u} (⟨x, hx⟩ : U.toScheme))
    (Functor.map_isZero (toPresheaf U.toScheme) h)).of_iso
      ((restrictStalkNatIso U.ι (⟨x, hx⟩ : U.toScheme)).app M).symm
  exact h₁

end Scheme.Modules

end AlgebraicGeometry

end
