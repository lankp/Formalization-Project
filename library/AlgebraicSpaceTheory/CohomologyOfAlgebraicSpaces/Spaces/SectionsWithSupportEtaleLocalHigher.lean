/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SectionsWithSupportEtaleLocalHigher.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Relocalization
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SectionsWithSupportEtaleLocal
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Limits.IsConnected
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Mathlib.CategoryTheory.Sites.Pullback
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init

/-!
# Sections with support are étale-local in every degree

Let `f : X ⟶ Y` be an étale morphism of algebraic spaces over a scheme `S`.  Inverse image of
abelian sheaves along `f` is restriction along postcomposition of étale charts,
`AlgebraicGeometry.Space.etaleAbelianRestriction`, and
`library/AlgebraicSpaceTheory/CohomologyOfAlgebraicSpaces/Spaces/SectionsWithSupportEtaleLocal.lean`
identifies the
subsheaves of sections with support across it in degree zero.  This file extends that
identification to the right derived functors, in every degree, which is the sheaf-level
conclusion of **Stacks 0A4P**.

The source's argument is that an injective resolution of `F` pulls back to an injective
resolution of `f⁻¹F`, so the two inputs are that `f⁻¹` is exact and that it carries injective
abelian sheaves to injective abelian sheaves.  Both are proved here, the second one by
constructing the left adjoint `f_!` of `f⁻¹` and showing it exact.

## The left adjoint

`f_!` is Mathlib's `CategoryTheory.Functor.sheafPullbackConstruction.sheafPullback` along
`AlgebraicGeometry.Space.smallEtalePostcomp`, that is, sheafification of the left Kan extension.
Its exactness is the same fibrewise argument that
`StacksFrontier/CategoryTheory/Sites/Topos/LocalizationShriekExact.lean` runs for the projection
from the site of elements of a presheaf of sets, carried out here directly on the small étale
sites:

* for a chart `W` of `Y`, the comma category `CostructuredArrow j.op W` computing the Kan
  extension at `W` decomposes into connected components indexed by the `Y`-morphisms
  `ψ : W ⟶ X`, the component of `ψ` having the chart `(W, ψ)` of `X` as its initial object.
  That `(W, ψ)` *is* an étale chart of `X` is the cancellation property of étaleness
  (Stacks 03FV): `ψ` composed with `f` is étale and `f` is étale;
* so the discrete category on that set of morphisms is final in the comma category, the Kan
  extension at `W` is the coproduct `⨁_ψ G(W, ψ)`, and coproducts of abelian groups are exact
  (Grothendieck's axiom AB4);
* sheafification is exact, so `f_!` is left exact, hence preserves monomorphisms, hence its
  right adjoint `f⁻¹` preserves injective objects (Stacks 015Z).

## Main results

* `AlgebraicGeometry.Space.isEtaleChart_of_comp_etale`: **Stacks 03FV** for charts — a chart of
  `X` whose composite with `f` is an étale chart of `Y` is an étale chart of `X`.

## Implementation notes

The comparison is assembled from three pieces of homological algebra that are already in the
tree: `CategoryTheory.Functor.rightDerivedCompIso` pulls the exact functor `f⁻¹` out of a right
derived functor; `CategoryTheory.Functor.rightDerivedIsoOfNatIso` transports along the
degree-zero comparison `AlgebraicGeometry.Space.sectionsWithSupportEtaleRestrictionIso`; and
`DCAG.Cohomology.CompositeRightDerived.compRightDerivedNatIso` — Stacks 015Z — pushes `f⁻¹`
back in, which is where preservation of injectives is used.  The same three steps are
`DCAG.HigherPushforwardBaseChange.rightDerivedBaseChangeIso`.

What is proved here is the sheaf-level conclusion of Stacks 0A4P on the *ambient* small étale
site of `X`, in every degree, for an arbitrary set `T` of points of `Y` and, specialised,
for the inverse image of a subspace presented by a cartesian square.

The source states the sheaf identity on `Z = f⁻¹Z` rather than on the ambient site, and states
in addition the global identity `H^q_Z(Y, F) = H^q_{f⁻¹Z}(X, f⁻¹F)`.  Both need to move the
comparison across the closed immersions, that is the compatibility
`i_{f⁻¹Z}⁻¹ ∘ f⁻¹ ≅ k⁻¹ ∘ i_Z⁻¹` of inverse image along a closed immersion with restriction
along postcomposition, where `k : f⁻¹Z ⟶ Z` is the isomorphism the source assumes.  The
corresponding statement for sheaves of sets is
`AlgebraicGeometry.Space.smallEtaleInverseImageSquareIso`, Stacks 03LR's footnote; at abelian
coefficients it needs Stacks 03LQ at abelian coefficients.

The sheaf identity on `Z` is proved in
`StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleAbelianInverseImageSquare.lean`, as
`AlgebraicGeometry.Space.closedHigherSectionsWithSupportOnSubspaceIso`: Stacks 03LQ at abelian
coefficients is `AlgebraicGeometry.Space.smallToposMorphism_abelianInverseImageIso`, which
identifies `AlgebraicGeometry.Space.etaleAbelianRestriction` — the functor this file's
comparisons are stated in — with the inverse image of abelian sheaves along the morphism of
small étale topoi, and the footnote at abelian coefficients is
`AlgebraicGeometry.Space.smallEtaleAbelianInverseImageSquareIso`, so whiskering this file's
ambient comparison by inverse image along `i_{f⁻¹Z}` gives
`k⁻¹(H^q_Z(F)|_Z) = H^q_{f⁻¹Z}(f⁻¹F)|_{f⁻¹Z}` on `f⁻¹Z` — the source's statement with the
source's hypothesis on `k` removed rather than used.  Putting that hypothesis back in and
cancelling `k` gives the identity on `Z` itself,
`AlgebraicGeometry.Space.closedHigherSectionsWithSupportOnZIso`, which is the reading the
source states; the cancellation is two applications of the composition isomorphism of
Stacks 03G2, part (3) at abelian coefficients, at `inv k ≫ k = 𝟙 Z` and at `𝟙 Z ≫ i_Z = i_Z`,
and so needs no unit law for `AlgebraicGeometry.Space.smallToposMorphism`.

The global identity is proved in
`StacksFrontier/AlgebraicGeometry/Spaces/GlobalSectionsWithSupportEtaleExcision.lean`, as
`AlgebraicGeometry.Space.closedCohomologyWithSupportEtaleExcisionIso`.  It does not go through a
comparison `Γ(Y, i_*G) ≅ Γ(Z, G)` of global sections across a closed immersion, for which both
site-theoretic routes fail (see below).

What it needs is a covering of `Y` itself, and the small étale site has no object `Y` to cover —
its objects are étale scheme charts, so global sections there is a limit over the whole site and is
evaluation nowhere.  `StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleGlobalSectionsTerminal.lean`
supplies the missing move: `AlgebraicGeometry.Space.ΓTerminalNatIso` identifies global sections
over the small étale site of the restriction of a spaces-étale sheaf with its sections at the
terminal object `Y` of the spaces-étale site, naturally in the sheaf and at arbitrary
coefficients.  On the spaces-étale site of Stacks 03G0 both `X` and the open complement `Y ∖ Z`
*are* objects, and together they cover `Y`:
`AlgebraicGeometry.Space.isCovering_excisionCover` of
`StacksFrontier/AlgebraicGeometry/Spaces/ExcisionCoveringOverSubspace.lean`, where `|f|` reaches
every point of `Z` precisely because the source's `k` is an isomorphism — `f` itself is not
surjective.

So the global clause is the sheaf condition for that two-element covering, which is the
source's own excision argument.  Sections of `ℋ_Z(F)` over an object lying outside `Z` vanish,
so the second member of the covering and every overlap involving it contribute nothing, and the
only compatibility left is that two morphisms `V ⟶ X` over `Y` restrict a section of `ℋ_Z(F)`
over `X` to the same section over `V`.  That is where the hypothesis on `k` enters a second
time: by `AlgebraicGeometry.Space.eq_of_comp_eq_of_factorsThrough_subspace` the two morphisms
agree over `Z`, hence agree on the base change of the étale diagonal of `f`
(`AlgebraicGeometry.Space.isEtale_selfFibreDiagonal`), an object of the site through which
everything of `V` lying over `Z` factors; and the section vanishes on the open complement of
that part.

The two counterexamples below rule out the other reading, suggested by the source's phrasing,
in which the global clause is obtained from the sheaf identity on `Z` by comparing global
sections across the closed immersion.

*The dense-subsite route fails.* Base change of étale scheme
charts along a closed immersion is cover dense and locally full — that is Stacks 04E5,
`AlgebraicGeometry.Space.smallBaseChange_isCoverDense_of_isClosedImmersion` and
`AlgebraicGeometry.Space.smallBaseChange_isLocallyFull_of_isClosedImmersion` — but it is not
locally faithful.
Over a field, take `Y = 𝔸¹`, `Z = {0}`, and the two étale charts `U₁ = 𝔸¹ ⊔ (𝔸¹ ∖ {0})` and
`U₂ = 𝔸¹ ⊔ 𝔸¹` of `Y`, with `a` the first inclusion on both components of `U₁` and `b` the
first inclusion on the first component and the second on the second.  Then `a ≠ b`, their base
changes along `Z ⊂ Y` agree because `U₁ ×_Y Z = {0} ⊔ ∅` meets only the first component, and
the sieve on `U₁` of morphisms equalizing `a` and `b` is the sieve of morphisms through the
first component, which does not cover.  This is why
`AlgebraicGeometry.Space.thickeningChartBaseChange_isDenseSubsite` is stated for a *thickening*
and not for a closed immersion: as its own note records, local faithfulness there comes from
surjectivity on points, which is exactly the thickening hypothesis, and a `Z` with `|Z| = |Y|`
makes Stacks 0A4P vacuous.  For the same reason `smallBaseChange` is not final: finality would
say every étale chart of `Z` maps into the base change of a *single* étale chart of `Y`, a
global lifting statement of which Stacks 04E5 gives only the local form.

*The constant-sheaf route fails too.*
`Γ(X, i_*-) ≅ Γ(Z, -)` is true, and is equivalent by uniqueness of right adjoints to `i⁻¹`
carrying the constant sheaf to the constant sheaf.  The available construction of that
compatibility is
`DCAG.ConstantSheaf.overPullbackConstantSheafIso`, which gets it from
`CategoryTheory.Functor.pushforwardContinuousSheafificationCompatibility`: sheafification
commutes with restriction along a functor that is both continuous *and cocontinuous*.  Base
change of étale charts along a closed immersion is not cocontinuous.  Over a field with
`Y = 𝔸¹` and `Z = {0}`, the chart `U = 𝔸¹ ∖ {0}` of `Y` has `U ×_Y Z = ∅`; the empty sieve
covers `∅` in `Z_étale`, and its preimage under base change is the empty sieve on the nonempty
`U`, which does not cover.  That this must fail is visible in the conclusion the construction
would produce — `const_Y ≅ i_*(const_Z)`, which is false, the right-hand side being supported
on `Z`.

So what that route would need is the compatibility of `constantSheaf` with `sheafPullback` for a
functor that is continuous only, and *that* is a statement of a different kind from the one this
file proves: it asks the comma categories computing the left Kan extension to be locally connected,
whereas the fibre computation above says its own comma categories are *disconnected*, one
initial object per `Y`-morphism `W ⟶ X`, which is exactly why `f_!` is a coproduct over a
fibre and does not preserve constant sheaves.  The initial-object argument of this file
therefore does not transfer.
That gap is already there in degree zero; the global clause avoids it through the
terminal-object comparison above.

The hypothesis of the source that `f⁻¹Z → Z` is an isomorphism plays no part in what is proved
here, exactly as in the degree-zero file, and is therefore not assumed.

## References

* [Stacks Project, Tag 015Z](https://stacks.math.columbia.edu/tag/015Z)
* [Stacks Project, Tag 03F3](https://stacks.math.columbia.edu/tag/03F3)
* [Stacks Project, Tag 03FV](https://stacks.math.columbia.edu/tag/03FV)
* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
* [Stacks Project, Tag 0A4L](https://stacks.math.columbia.edu/tag/0A4L)
* [Stacks Project, Tag 0A4P](https://stacks.math.columbia.edu/tag/0A4P)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- **Stacks 03FV for charts.** Let `f : X ⟶ Y` be an étale morphism of algebraic spaces and let
`ψ` be a chart of `X` whose composite with `f` is an étale chart of `Y`. Then `ψ` is an étale
chart of `X`: a morphism between two presheaves étale over a third is étale. -/
theorem isEtaleChart_of_comp_etale (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    {L : BigFppfOver B S hS} (ψ : yoneda.obj L ⟶ X.1)
    (h : IsEtaleChart B S hS Y.1 (CostructuredArrow.mk (ψ ≫ f.hom))) :
    IsEtaleChart B S hS X.1 (CostructuredArrow.mk ψ) := by
  have hcomp : IsEtale B S hS (ψ ≫ f.hom) :=
    (isEtale_iff_presheaf_of_yoneda B S hS (ψ ≫ f.hom)).2 h
  exact (isEtale_iff_presheaf_of_yoneda B S hS ψ).1
    (isEtale_of_isEtale_over B S hS (isAlgebraicSpace_yoneda B S hS L) X.2 Y.2
      ψ (ψ ≫ f.hom) f.hom hcomp hf rfl)

/-! ### Exactness and preservation of injectives -/

/-- Inverse image of abelian sheaves along an étale morphism of algebraic spaces is additive:
it is restriction along a functor, so it is computed on sections. -/
instance etaleAbelianRestriction_additive (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    (etaleAbelianRestriction.{u + 1} B S hS f hf).Additive where
  map_add := by
    refine Sheaf.hom_ext ?_
    ext U x
    rfl

end AlgebraicGeometry.Space

end
