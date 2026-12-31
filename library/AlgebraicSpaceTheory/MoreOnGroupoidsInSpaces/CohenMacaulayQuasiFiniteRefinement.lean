/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/CohenMacaulayQuasiFiniteRefinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSite
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.RefinementFromReachMap
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.LocalOnSourceTopologies.AffineCriteria
public import SchemeTheory.GroupoidSchemes.Stabilizer.EquivalenceRelationTrivial
public import SchemeTheory.MoreOnGroupoidSchemes.CohenMacaulaySliceBridge
public import SchemeTheory.MoreOnGroupoidSchemes.MaxSliceQuasiFinite
public import SchemeTheory.MoreOnGroupoidSchemes.QuasiFiniteSlice
public import SchemeTheory.MoreOnGroupoidSchemes.ReachMapCoproduct
public import SchemeTheory.MoreOnGroupoidSchemes.ReachMapFiniteTypePoints
public import SchemeTheory.MoreOnGroupoidSchemes.RelativeDimensionLocus
public import SchemeTheory.MoreOnMorphisms.Groupoids.Slicing.MaximalSlice
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange

/-!
# Step 3 of the proof of Stacks 0489 for the Cohen-Macaulay restriction

Steps 1 and 2 of the proof of [Stacks Project, Tag 0489] are joined in
`AlgebraicGeometry.exists_affine_slice_cohenMacaulayRestriction`: for the restriction `G₁` of
an equivalence-relation groupoid `G` with flat, locally finitely presented source and target to
the Cohen-Macaulay open `W` of [Stacks Project, Tag 0460], every finite type point `u` of `W`
has an affine slice `g_u : U'_u ⟶ W`, an immersion locally of finite presentation through `u`,
whose reach map `h_u` is flat, locally of finite presentation and locally quasi-finite.

Step 3 forms `U' = ∐_u U'_u` over those points and `g = ∐_u g_u`.  This module carries it out
and so produces a `DCAG.Groupoids.GroupoidScheme.QuasiFiniteRefinement` of `G₁` for the big
fppf site, which makes [Stacks Project, Tag 0489] unconditional for `G₁`.

Everything it needs is in place.  The three geometric properties of the total reach map follow
from those of the `h_u` because each is Zariski-local at the source
(`AlgebraicGeometry.reachMap_sigmaDesc_mem`); surjectivity follows because each `h_u` is flat
and locally of finite presentation, hence has open image, and that image contains `u`
(`AlgebraicGeometry.surjective_reachMap_sigmaDesc_of_finiteTypePoints`); the coproduct is an
object of the site because the `g_u` are monomorphisms into one scheme and the index type is a
set of points of it (`AlgebraicGeometry.Scheme.size_sigma_lt_of_mono`); the arrow scheme is
because `G₁` is an equivalence relation
(`AlgebraicGeometry.BigFppfSite.contains_arrows_of_isEquivalenceRelation`); and the whole
site-theoretic datum is assembled by
`AlgebraicGeometry.quasiFiniteRefinementOfReachMap`.

## Main results

* `AlgebraicGeometry.exists_quasiFiniteRefinement_cohenMacaulayRestriction`: **Step 3 of the
  proof of [Stacks Project, Tag 0489]** -- the Cohen-Macaulay restriction of an
  equivalence-relation groupoid whose object scheme belongs to the site admits a
  `QuasiFiniteRefinement`.

## Implementation notes

The index type is the subtype of finite type points of the object scheme of `G₁`, which lies in
`Type u` because the underlying space of a `Scheme.{u}` does; the family of slices is chosen
from the existential statement of Steps 1 and 2 by `choose`.

The restriction `G₁` is the canonical `AlgebraicGeometry.GroupoidScheme.restrict` of `G` along
the open immersion of the Cohen-Macaulay open, as in
`AlgebraicGeometry.exists_affine_slice_cohenMacaulayRestriction`, so the statements of the two
match without transport.  Its object scheme belongs to the site because the object scheme of
`G` does and an open of a scheme of the site is in the site
(`AlgebraicGeometry.Scheme.size_lt_of_isOpenImmersion`); the identification of
`G₁.objects` with the open is the field `objects_eq` of
`AlgebraicGeometry.GroupoidScheme.Restriction`.

What this module does *not* do is pass from `G₁` back to `G`.  The reach map of the open
immersion `W ⟶ U` is flat, locally of finite presentation and surjective -- surjectivity is
part (3) of [Stacks Project, Tag 0460],
`AlgebraicGeometry.source_from_target_surjective` -- so it is a covering and `W/R₁ ⟶ U/R` is
an isomorphism by [Stacks Project, Tag 02VH]; but it is not locally quasi-finite, so the open
immersion is not itself a `QuasiFiniteRefinement`, and composing the two refinements needs the
restriction of a restriction to be identified with a restriction.

## References

* [Stacks Project, Tag 0460](https://stacks.math.columbia.edu/tag/0460)
* [Stacks Project, Tag 02VH](https://stacks.math.columbia.edu/tag/02VH)
* [Stacks Project, Tag 0489](https://stacks.math.columbia.edu/tag/0489)
* [Stacks Project, Tag 04N0](https://stacks.math.columbia.edu/tag/04N0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Groupoids

universe u

namespace AlgebraicGeometry

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An equivalence relation in schemes with an affine slice at every finite type point of its
objects has a quasi-finite refinement: the coproduct of the slices. -/
private theorem nonempty_quasiFiniteRefinement_of_affine_slices (G₁ : GroupoidScheme S)
    [CategoryTheory.IsEquivalenceRelation G₁.target G₁.source] (hobj : B.Contains G₁.objects.left)
    (hfam : ∀ i : {x : G₁.objects.left // IsFiniteTypePoint x},
      ∃ (U' : Scheme.{u}) (g : U' ⟶ G₁.objects.left) (u' : U'),
        g u' = i.1 ∧ IsAffine U' ∧ IsImmersion g ∧ LocallyOfFinitePresentation g ∧
        Flat (pullback.snd g G₁.target.left ≫ G₁.source.left) ∧
        LocallyOfFinitePresentation (pullback.snd g G₁.target.left ≫ G₁.source.left) ∧
        LocallyQuasiFinite (pullback.snd g G₁.target.left ≫ G₁.source.left)) :
    Nonempty (GroupoidScheme.QuasiFiniteRefinement (BigFppfOver.topology B S hS)
      (Over.post (X := B.obj hS) B.inclusion) G₁) := by
  let : IsZariskiLocalAtSource (@Flat.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Flat)
  let : IsZariskiLocalAtSource (@LocallyOfFinitePresentation.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FinitePresentation)
  let : IsZariskiLocalAtSource (@LocallyQuasiFinite.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.QuasiFinite)
  have harrows : B.Contains G₁.arrows.left :=
    B.contains_arrows_of_isEquivalenceRelation G₁ hobj
  choose V q u' hpt haff himm hgl hflat hlfp hlqf using hfam
  -- the coproduct of the slices is an object of the site
  have hsigma : B.Contains (∐ V) := by
    refine Scheme.size_sigma_lt_of_mono B.cutoff_isStrongPrelimit hobj V q (fun i => ?_)
      (Cardinal.mk_subtype_le _)
    have := himm i
    infer_instance
  -- the total reach map
  have hflat' : Flat (pullback.snd (Sigma.desc q) G₁.target.left ≫ G₁.source.left) :=
    reachMap_sigmaDesc_mem (P := @Flat.{u}) G₁ q hflat
  have hlfp' : LocallyOfFinitePresentation
      (pullback.snd (Sigma.desc q) G₁.target.left ≫ G₁.source.left) :=
    reachMap_sigmaDesc_mem (P := @LocallyOfFinitePresentation.{u}) G₁ q hlfp
  have hlqf' : LocallyQuasiFinite
      (pullback.snd (Sigma.desc q) G₁.target.left ≫ G₁.source.left) :=
    reachMap_sigmaDesc_mem (P := @LocallyQuasiFinite.{u}) G₁ q hlqf
  have hsurj' : Surjective (pullback.snd (Sigma.desc q) G₁.target.left ≫ G₁.source.left) :=
    surjective_reachMap_sigmaDesc_of_finiteTypePoints G₁ q hflat hlfp
      (fun x hx => ⟨⟨x, hx⟩, u' ⟨x, hx⟩, hpt ⟨x, hx⟩⟩)
  exact ⟨quasiFiniteRefinementOfReachMap B S hS
    (Over.homMk (Sigma.desc q) : Over.mk (Sigma.desc q ≫ G₁.objects.hom) ⟶ G₁.objects)
    hobj hsigma harrows hflat' hlfp' hlqf' hsurj'⟩

/-- **Step 3 of the proof of [Stacks Project, Tag 0489].**

Let `G` be a groupoid scheme over `S` whose target and source are an internal equivalence
relation and are flat and locally of finite presentation, with object scheme belonging to the
big fppf site `B`.  Then the restriction `G₁` of `G` to the Cohen-Macaulay open of
[Stacks Project, Tag 0460] admits a
`DCAG.Groupoids.GroupoidScheme.QuasiFiniteRefinement` for the big fppf site over `S`: the
coproduct of the affine slices of [Stacks Project, Tag 04N0] over the finite type points of
that open. -/
theorem exists_quasiFiniteRefinement_cohenMacaulayRestriction (G : GroupoidScheme S)
    [CategoryTheory.IsEquivalenceRelation G.target G.source]
    [Flat G.source.left] [Flat G.target.left]
    [LocallyOfFinitePresentation G.source.left] [LocallyOfFinitePresentation G.target.left]
    (hU : B.Contains G.objects.left) :
    let W := cohenMacaulayOpen G
    let gW : Over.mk (W.ι ≫ G.objects.hom) ⟶ G.objects := Over.homMk W.ι
    Nonempty (GroupoidScheme.QuasiFiniteRefinement (BigFppfOver.topology B S hS)
      (Over.post (X := B.obj hS) B.inclusion) (GroupoidScheme.restrict G gW).groupoid) := by
  classical
  intro W gW
  set G₁ := (GroupoidScheme.restrict G gW).groupoid with hG₁
  have hrel : CategoryTheory.IsEquivalenceRelation G₁.target G₁.source :=
    isEquivalenceRelation_cohenMacaulayRestriction G
  -- the object scheme of the restriction is the Cohen-Macaulay open, hence in the site
  have hobj : B.Contains G₁.objects.left := by
    have h : G₁.objects.left = (W : Scheme.{u}) :=
      congrArg (fun T : Over S => T.left) (GroupoidScheme.restrict G gW).objects_eq
    rw [show B.Contains G₁.objects.left = B.Contains (W : Scheme.{u}) from by rw [h]]
    exact Scheme.size_lt_of_isOpenImmersion W.ι hU
  -- Steps 1 and 2: a slice at every finite type point of the Cohen-Macaulay open
  have hslice := exists_affine_slice_cohenMacaulayRestriction G
  have hfam : ∀ i : {x : G₁.objects.left // IsFiniteTypePoint x},
      ∃ (U' : Scheme.{u}) (g : U' ⟶ G₁.objects.left) (u' : U'),
        g u' = i.1 ∧ IsAffine U' ∧ IsImmersion g ∧ LocallyOfFinitePresentation g ∧
        Flat (pullback.snd g G₁.target.left ≫ G₁.source.left) ∧
        LocallyOfFinitePresentation (pullback.snd g G₁.target.left ≫ G₁.source.left) ∧
        LocallyQuasiFinite (pullback.snd g G₁.target.left ≫ G₁.source.left) := by
    intro i
    obtain ⟨U'', g, u', h₁, h₂, h₃, h₄, h₅, h₆, h₇, -⟩ := hslice i.1 i.2
    exact ⟨U'', g, u', h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  exact nonempty_quasiFiniteRefinement_of_affine_slices B S hS G₁ hobj hfam

end AlgebraicGeometry

end
