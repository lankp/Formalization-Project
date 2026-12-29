/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/LocalCompleteIntersection/Perfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Defs
public import SchemeTheory.MorphismsOfSchemes.FiniteTypeAtLocally
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.AffineLocal
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.Composition
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.Flat
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.RegularImmersion
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.FinitePresentation
public import Preliminaries.Tags.StacksAttribute

/-!
# Local complete intersection morphisms are perfect

A local complete intersection morphism of schemes is perfect, hence pseudo-coherent, hence
locally of finite presentation: this is **Stacks 069H**.

## Main results

Three auxiliary results of independent interest are proved on the way:

* `AlgebraicGeometry.appLE_opens_ι_comp`: restricting a morphism to an open subscheme of its
  source does not change the map on sections over an open of that subscheme.

## Implementation notes

The source proves part (3) first and deduces (2) and (1) from it, through the implications
"perfect `⇒` pseudo-coherent `⇒` locally of finite presentation"; those two implications are
`AlgebraicGeometry.pseudoCoherent_of_perfect` (the first conjunct of Stacks 067H) and Stacks
0682, so the deduction is reproduced verbatim here.

Part (3) is local on the source, because a local complete intersection morphism only factors as
a Koszul-regular immersion followed by a smooth morphism on a neighbourhood of each point. The
source appeals to Stacks 069D, which says that perfectness is fppf-local on the source; only the
Zariski case of that is needed, and it is `AlgebraicGeometry.perfect_of_forall_exists_open`. Its
proof runs the affine-local criterion of Stacks 0686 against the cover of the
source by those affine opens that sit inside some open on which the morphism is already known to
be perfect.

The index type in that proof is a subtype of `(U : X.Opens) × U.toScheme.Opens`, so that the
affine open of `X` is presented as `U.ι ''ᵁ W` for an affine open `W` of the open subscheme
`U.toScheme`. That is what makes `AlgebraicGeometry.appLE_opens_ι_comp` an equation between two
maps on sections rather than an equation modulo an `eqToHom`: the rings `Γ(U.toScheme, W)` and
`Γ(X, U.ι ''ᵁ W)` are the same by definition, whereas `Γ(U.toScheme, U.ι ⁻¹ᵁ W')` and
`Γ(X, W')` for an affine open `W'` of `X` inside `U` are only canonically isomorphic. For the
same reason the identity morphism produced by `AlgebraicGeometry.Scheme.Opens.ι_appLE` is
cancelled against a hypothesis written out at the one inequality it is applied to, rather than
by a general simp lemma: `CategoryTheory.homOfLE_refl` is stated for the abbreviation
`LE.le.hom` and so does not rewrite an occurrence of `CategoryTheory.homOfLE`.

The hypothesis of Stacks 069H is `AlgebraicGeometry.IsLocalCompleteIntersectionMorphism`, which
is Stacks 069F and is a plain predicate rather than a class, so the three results below take it
as an explicit argument and are not instances.

## References

* [The Stacks Project, Lemma 37.62.4 (069H)](https://stacks.math.columbia.edu/tag/069H)
* [The Stacks Project, Definition 37.62.2 (069F)](https://stacks.math.columbia.edu/tag/069F)
* [The Stacks Project, Lemma 37.61.1 (0686)](https://stacks.math.columbia.edu/tag/0686)
* [The Stacks Project, Lemma 37.61.5 (068A)](https://stacks.math.columbia.edu/tag/068A)
* [The Stacks Project, Lemma 37.61.7 (068C)](https://stacks.math.columbia.edu/tag/068C)
* [The Stacks Project, Lemma 37.61.4 (0689)](https://stacks.math.columbia.edu/tag/0689)
* [The Stacks Project, Lemma 37.61.14 (069D)](https://stacks.math.columbia.edu/tag/069D)
* [The Stacks Project, Lemma 37.60.3 (0682)](https://stacks.math.columbia.edu/tag/0682)
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open DCAG.AlgebraicGeometry.RegularIdealSheaf

namespace AlgebraicGeometry

universe u

/-- Restricting a morphism of schemes to an open subscheme `U` of its source does not change the
map on sections over an open `W` of `U`, viewed as the open `U.ι ''ᵁ W` of the source. -/
theorem appLE_opens_ι_comp {X S : Scheme.{u}} (f : X ⟶ S) (U : X.Opens)
    (V : S.Opens) (W : U.toScheme.Opens) (e : W ≤ (U.ι ≫ f) ⁻¹ᵁ V)
    (e' : U.ι ''ᵁ W ≤ f ⁻¹ᵁ V) :
    (U.ι ≫ f).appLE V W e = f.appLE V (U.ι ''ᵁ W) e' := by
  rw [← Scheme.Hom.appLE_comp_appLE U.ι f V (U.ι ''ᵁ W) W e'
    (by exact (U.ι.preimage_image_eq W).ge)]
  have key : ∀ (h : U.ι ''ᵁ W ≤ U.ι ''ᵁ W),
      f.appLE V (U.ι ''ᵁ W) e' ≫ X.presheaf.map (homOfLE h).op
        = f.appLE V (U.ι ''ᵁ W) e' := by
    intro h
    rw [show homOfLE h = 𝟙 (U.ι ''ᵁ W) from rfl]
    simp
  simp only [Scheme.Opens.ι_appLE]
  exact key _

end AlgebraicGeometry

end
