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
# A quasi-finite refinement of the Cohen-Macaulay restriction

Let `G` be a groupoid scheme with object scheme `U` whose source and target are flat, locally of
finite presentation and an equivalence relation. Let `W ⊆ U` be the Cohen-Macaulay open
(`AlgebraicGeometry.cohenMacaulayOpen`, [Stacks Project, Tag 0460]) and `G₁` the restriction of `G`
to `W`. For a morphism `g : U' ⟶ W` the *reach map* sends a pair of a point of `U'` and an arrow
with target `g u'` to the source of the arrow. The file constructs a morphism `g` whose reach map is
flat, locally of finite presentation, locally quasi-finite and surjective, a
`DCAG.Groupoids.GroupoidScheme.QuasiFiniteRefinement` of `G₁`. This is a step of [Stacks Project,
Tag 0489], by which the quotient sheaf of `G` is that of a groupoid with locally quasi-finite source
and target.

## Main results

* `AlgebraicGeometry.exists_quasiFiniteRefinement_cohenMacaulayRestriction`: the restriction of `G`
  to the Cohen-Macaulay open has a quasi-finite refinement, if `U` belongs to the big fppf site.

## Implementation notes

By `AlgebraicGeometry.exists_affine_slice_cohenMacaulayRestriction` every finite type point `u` of
`W` has an affine slice: an immersion `U'_u ⟶ W` through `u`, locally of finite presentation, whose
reach map is flat, locally of finite presentation and locally quasi-finite. The refinement is the
coproduct of these slices. The three properties are Zariski-local at the source
(`AlgebraicGeometry.reachMap_sigmaDesc_mem`), and the reach map is surjective since the reach maps
of the slices are open and their images contain the finite type points
(`AlgebraicGeometry.surjective_reachMap_sigmaDesc_of_finiteTypePoints`). The coproduct lies in the
site because the slices are monomorphisms into one scheme and are indexed by a set of its points
(`AlgebraicGeometry.Scheme.size_sigma_lt_of_mono`).

## References

* [Stacks Project, Tag 0460](https://stacks.math.columbia.edu/tag/0460)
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

/-- Let `G` be a groupoid scheme over `S` whose target and source are an internal equivalence
relation and are flat and locally of finite presentation, with object scheme belonging to the big
fppf site `B`. Then the restriction `G₁` of `G` to the Cohen-Macaulay open ([Stacks Project, Tag
0460]) admits a `DCAG.Groupoids.GroupoidScheme.QuasiFiniteRefinement` for the big fppf site over
`S`: the coproduct of affine slices ([Stacks Project, Tag 04N0]) over the finite type points of that
open.

This is a step of the proof of [Stacks Project, Tag 0489]. -/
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
