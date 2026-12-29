/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/Localization/LocalizedRepresentableSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.Relocalization
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom
public import Preliminaries.SitesAndSheaves.Sheaf.HasSheafComposeForgetRing
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.InducedTopology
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
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageAdjunction
public import Preliminaries.ModulesOnSites.LocalizationRingedSites.Morphism
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Subobject.Basic
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.AdjunctionForget
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.RingedToposComp
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardRightExact
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Preliminaries.SitesAndSheaves.SlicePost.Pushforward
public import Preliminaries.SitesAndSheaves.SlicePost.Continuous
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.LocallyCartesianClosed.Over
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.SitesAndSheaves.Localization.SheavesOverRepresentable
public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import Preliminaries.SitesAndSheaves.SlicePost.MorphismOfSitesGeneral
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageComposition
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Comma.Presheaf.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Sites.Limits
public import Preliminaries.SitesAndSheaves.RelocalizationMorphism
public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingImageAdjunction
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Preliminaries.ModulesOnSites.Localization.InverseImageComparison
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoiRing
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.RingTransport
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.ModuleTransport
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.InverseImage
public import Preliminaries.SitesAndSheaves.InfinitaryExtensive
public import Preliminaries.ModulesOnSites.UnitsSheafInverseImage
public import Preliminaries.SitesAndSheaves.Localization.Relocalize
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

/-!
# Stacks 04J7 part (4) read on the two localization squares

Let `(f, f♯) : (C, O) ⟶ (D, O')` be a morphism of ringed sites and `V` an object of `D`.
Stacks 04J9 compares the localization square of Stacks 04J1 with that of Stacks 04J8 through the
identifications of Stacks 04J3, and the source's proof cites two things: Stacks 04J7, that the
two localized morphisms `f'` agree, and Stacks 04J5, that the two relocalizations agree — each
together with its compatibility with the relevant square or triangle. This file supplies the
Stacks 04J7 half: the compatibility of Stacks 04J7 part (4) with the localization square of
Stacks 04J0 and that of Stacks 04IF, which is the hypothesis `hLocSquares` of
`AlgebraicGeometry.RingedSite.Hom.exists_relocalizedComparison`.

## Implementation notes

**Why there is a calculus of conjugates here.** A 2-isomorphism of ringed topoi is an
isomorphism of the *direct* images, while every comparison in sight is an isomorphism of the
*inverse* images; `AlgebraicGeometry.RingedToposHom.TwoIso.ofInverseImageIso` converts one to the
other by `CategoryTheory.conjugateEquiv`. Both sides of `hLocSquares` are vertical composites of
whiskered 2-isomorphisms, so to compare them each has to be rewritten as a *single* conjugate;
`CategoryTheory.conjugateEquiv_comp` and the whiskering and associator lemmas of Mathlib's mates
file do that factor by factor, and then `conjugateEquiv` being injective reduces the
compatibility to the identity of inverse images above.

**Why the pieces are stated abstractly.** The identifications in the `Pieces` section are stated
with every ringed topos and every morphism abstract, and that is load-bearing. At the concrete
localizations of Stacks 04J7 the same identifications make the elaborator rediscover, once per
occurrence, that the inverse image of a composite is the composite of the inverse images and
that the relocalization triangle of Stacks 04J4 is strict on inverse images — both true on the
nose, both requiring two towers of localization data to be unfolded — and it does not finish
inside its budget. Proved abstractly each check is syntactic and instantiating is substitution.

The identity whiskered out of the relocalization triangle, which looks like it could be dropped,
cannot: it is what carries the two spellings of the localization at `h_{u(V)}^#` onto each
other. It is removed only inside
`AlgebraicGeometry.RingedSite.Hom.representableLocalizationInverseImageIso_inv_comp_triangle`,
where that identification is paid for once.

**Why the inverse-image identity is not a lemma of its own.** Both sides of the compatibility
reach the identity only after their associators have been dropped, and that associator-free
spelling of the 04IF side cannot be *written down*: a composite in which
`(j_{F!}^{-1} ∘ f'^{-1})^{-1}` meets Stacks 04J7's comparison with no associator between them
makes `≫` ask the elaborator to identify the inverse image of a composite of morphisms of ringed
topoi with the composite of the inverse images, and whnf of
`(RingedTopos.localizationMorphism …).toToposHom.inverseImage` descends through the localization
equivalence to `Functor.leftAdjoint` and `Classical.choice` on the way. On this base,
that single `≫` costs about 200,000 heartbeats, so the *signature* of a lemma stating the
identity is already over the whole budget — 251,303 heartbeats for the 04J0-to-04IF identity and
287,878 for the 04IF side's associator cancellation — and no proof could have made either
compile. With the associators in place every such join is syntactic (79,516 for the two sides
together), so the identity is taken inside
`AlgebraicGeometry.RingedSite.Hom.locSquareCompareSite_eq_locSquareCompareTopos`, where both
composites arrive instantiated from `Hom.locSquareCompareSite_e_hom_eq` and
`Hom.locSquareCompareTopos_e_hom_eq` and the associator-free midpoints are produced by the
cancellation steps themselves rather than by any written type.

## References

* [Stacks Project, Tag 04J7](https://stacks.math.columbia.edu/tag/04J7)
* [Stacks Project, Tag 04J9](https://stacks.math.columbia.edu/tag/04J9)
* [Stacks Project, Tag 04IF](https://stacks.math.columbia.edu/tag/04IF)
* [Stacks Project, Tag 04J0](https://stacks.math.columbia.edu/tag/04J0)
* [Stacks Project, Tag 04J3](https://stacks.math.columbia.edu/tag/04J3)
* [Stacks Project, Tag 04J4](https://stacks.math.columbia.edu/tag/04J4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.RingedToposHom

universe u

namespace DCAG.CategoryTheory

open CategoryTheory

universe v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

/-- Transporting an adjunction along an isomorphism of its left adjoint and then comparing the
two right adjoints is conjugation along the inverse of that isomorphism. -/
theorem rightAdjointUniq_ofNatIsoLeft_left_hom {L₁ L₂ : A ⥤ B} {R₁ R₂ : B ⥤ A}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (e : L₁ ≅ L₂) :
    (Adjunction.rightAdjointUniq (adj₁.ofNatIsoLeft e) adj₂).hom =
      conjugateEquiv adj₁ adj₂ e.inv := by
  ext F
  simp [Adjunction.rightAdjointUniq]

end DCAG.CategoryTheory

namespace AlgebraicGeometry.RingedToposHom

universe v₁ u₁ w₁ v₂ u₂ w₂

variable {A : RingedTopos.{v₁, u₁, w₁}} {B : RingedTopos.{v₂, u₂, w₂}}
  [A.J.HasSheafCompose (forget RingCat.{w₁})]
  [B.J.HasSheafCompose (forget RingCat.{w₂})]
  [A.J.HasSheafCompose (forget₂ CommRingCat.{w₁} RingCat.{w₁})]
  [B.J.HasSheafCompose (forget₂ CommRingCat.{w₂} RingCat.{w₂})]

/-- A 2-isomorphism of morphisms of ringed topoi is determined by the underlying isomorphism of
direct images: the compatibility with the structure maps is a proposition. -/
@[ext]
theorem TwoIso.ext {p q : RingedToposHom A B} {s s' : TwoIso p q} (h : s.e = s'.e) : s = s' := by
  cases s
  cases s'
  cases h
  rfl

/-- A 2-isomorphism of morphisms of ringed topoi is determined by the forward direction of the
underlying isomorphism of direct images. -/
theorem TwoIso.ext_hom {p q : RingedToposHom A B} {s s' : TwoIso p q}
    (h : s.e.hom = s'.e.hom) : s = s' :=
  TwoIso.ext (Iso.ext h)

/-! ### The pieces of a pasted square, each spelled as a conjugate

A 2-isomorphism of ringed topoi built by `TwoIso.ofInverseImageIso` has for its transformation
the conjugate of the comparison of inverse images it was built from, and the calculus of
2-isomorphisms — vertical composition, the two whiskerings, the associator — matches the
calculus of conjugates factor by factor. The identifications below record that, once per
operation.

Each is stated with every ringed topos and every morphism abstract, and that is load-bearing
rather than tidy. The same identifications written at the concrete localizations of Stacks 04J7
make the elaborator rediscover, once per occurrence, that the inverse image of a composite is
the composite of the inverse images and that the relocalization triangle of Stacks 04J4 is a
strict identity on inverse images — both true on the nose, both requiring two towers of
localization data to be unfolded — and it does not finish inside its budget. Proved abstractly
each check is syntactic, and instantiating is substitution. -/

end AlgebraicGeometry.RingedToposHom

end
