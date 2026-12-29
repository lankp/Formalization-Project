/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/ChangeOfSites/ChosenEtaleSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SetTheory.Topologies.Etale
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# The big étale site on the category of a chosen big fppf site

A big étale site may be built on the *same* category of schemes as any chosen big fppf
site: take as its covering families exactly those families selected by the fppf site which
are, in addition, étale coverings. This is the étale half of Stacks 03FF.

That these families satisfy the site axioms is proved by conjoining the fppf site's own
axioms with membership in Mathlib's étale precoverage: the isomorphism axiom holds because
a single isomorphism is an étale covering, the composition axiom because the étale
precoverage is stable under composition, and the base-change axiom because it is stable
under base change and the size-bounded category is closed under the fibre products the
axiom produces. Combinatorial cofinality is inherited from the fppf site: an étale covering
is an fppf covering, so it has a selected fppf representative, and being étale is invariant
under combinatorial equivalence because combinatorially equivalent families generate the
same presieve.

## Main definitions

* `AlgebraicGeometry.etaleCovering` is the restricted collection of covering families: the
  selected fppf coverings which are étale.

## Main results

* `AlgebraicGeometry.etaleCovering_isSite`: the restricted collection satisfies the site
  axioms, so it really is a big étale site and not merely a family of fppf subcoverings.
* `AlgebraicGeometry.etaleCovering_has_representative`: every étale covering of the common
  category is combinatorially equivalent to a selected one.
* `AlgebraicGeometry.isSite_and_precoverage`,
  `AlgebraicGeometry.map_mem_iff_of_combEquiv` and
  `AlgebraicGeometry.covering_has_representative`: the two statements above with the étale
  precoverage replaced by an arbitrary one, which is how the other coarse topologies on the
  same category are treated.
* `AlgebraicGeometry.schemePrecoverage_hasIsos`,
  `AlgebraicGeometry.schemePrecoverage_stableUnderComposition` and
  `AlgebraicGeometry.schemePrecoverage_stableUnderBaseChange`: the three stability properties
  that general step asks of the precoverage, for a precoverage cut out by a morphism property.

## Implementation notes

The common underlying category is `AlgebraicGeometry.BigFppfSite.Schemes` for an
arbitrarily chosen big fppf site `B`. Intersecting its selected coverings with the étale
covering predicate gives precisely the subset stipulated in the source; in particular the
size cutoff, the covering bound and all other choices made for the fppf site are retained.

The site axioms are proved once, in the general step `isSite_and_precoverage`, for the
families whose image in schemes lies in a precoverage with isomorphisms that is stable
under composition and base change; only the two stability properties of the étale
precoverage are topology-specific. The fibre products the base-change axiom needs come from
`AlgebraicGeometry.schemeSizeBelow_isClosedUnderLimitsOfShape_walkingCospan`, which makes
the inclusion into schemes preserve cospan limits.

## References

* [Stacks Project, Tag 03FF](https://stacks.math.columbia.edu/tag/03FF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

namespace AlgebraicGeometry

/-- The precoverage of jointly surjective families of `P`-morphisms is stable under
composition as soon as `P` is. -/
public lemma schemePrecoverage_stableUnderComposition
    (P : MorphismProperty Scheme.{u})
    [MorphismProperty.IsStableUnderComposition P] :
    (Scheme.precoverage P).IsStableUnderComposition := by
  unfold Scheme.precoverage
  infer_instance

/-- The precoverage of jointly surjective families of `P`-morphisms is stable under base
change as soon as `P` is. -/
public lemma schemePrecoverage_stableUnderBaseChange
    (P : MorphismProperty Scheme.{u})
    [MorphismProperty.IsStableUnderBaseChange P] :
    (Scheme.precoverage P).IsStableUnderBaseChange := by
  have : Scheme.IsJointlySurjectivePreserving P :=
    Scheme.isJointlySurjectivePreserving P
  unfold Scheme.precoverage
  infer_instance

/-- Conjoining a class of covering families satisfying the site axioms with the condition
that the image family lies in a precoverage with isomorphisms, stable under composition and
base change, again satisfies the site axioms. -/
public lemma isSite_and_precoverage {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) (P : Covering.{u, v, max u v} C → Prop)
    (Q : Precoverage D) (hP : IsSite P)
    [Precoverage.HasIsos Q] [Q.IsStableUnderComposition] [Q.IsStableUnderBaseChange]
    [PreservesLimitsOfShape WalkingCospan F] :
    IsSite (fun E : Covering.{u, v, max u v} C =>
      P E ∧ (E.2.map F).presieve₀ ∈ Q (F.obj E.1)) := by
  rcases hP with ⟨hPIso, hPComp, hPBC⟩
  refine ⟨?_, ?_, ?_⟩
  · intro U V f hf
    refine ⟨hPIso f, ?_⟩
    simpa [PreZeroHypercover.presieve₀, PreZeroHypercover.map,
      PreZeroHypercover.singleton, Presieve.ofArrows_pUnit] using
      Precoverage.HasIsos.mem_coverings_of_isIso (J := Q) (F.map f)
  · intro 𝒰 h𝒰 𝒱 h𝒱 htargets
    refine ⟨hPComp 𝒰 h𝒰.1 𝒱 (fun i => (h𝒱 i).1) htargets, ?_⟩
    have hComp := Q.comp_mem_coverings
      (fun i => F.map (𝒰.2.f i))
      (by simpa [PreZeroHypercover.map] using h𝒰.2)
      (fun i j => F.map ((𝒱 i).2.f j) ≫ F.map (eqToHom (htargets i)))
      (fun i => by
        have hi := (h𝒱 i).2
        let Ei : Q.ZeroHypercover (F.obj (𝒱 i).1) := ⟨(𝒱 i).2.map F, hi⟩
        have hf : Presieve.singleton (F.map (eqToHom (htargets i))) ∈
            Q (F.obj (𝒰.2.X i)) :=
          Precoverage.HasIsos.mem_coverings_of_isIso (J := Q) _
        have hi' := (Ei.pushforward (F.map (eqToHom (htargets i))) hf).mem₀
        simpa [Ei, PreZeroHypercover.presieve₀, PreZeroHypercover.pushforward,
          Precoverage.ZeroHypercover.pushforward, PreZeroHypercover.map] using hi')
    simpa [PreZeroHypercover.map, PreZeroHypercover.bind,
      PreZeroHypercover.pushforward, Functor.map_comp, Category.assoc] using hComp
  · intro 𝒰 h𝒰 V g
    obtain ⟨P₀, p₁, p₂, hp, hPcover⟩ := hPBC 𝒰 h𝒰.1 V g
    refine ⟨P₀, p₁, p₂, hp, hPcover, ?_⟩
    have hBC := Q.mem_coverings_of_isPullback
      (fun i => F.map (𝒰.2.f i))
      (by simpa [PreZeroHypercover.map] using h𝒰.2)
      (F.map g)
      (P := fun i => F.obj (P₀ i))
      (fun i => F.map (p₂ i)) (fun i => F.map (p₁ i))
      (fun i => Functor.map_isPullback F (hp i).flip)
    simpa [PreZeroHypercover.map] using hBC

/-- Combinatorially equivalent covering families have the same image presieve, so one of
them lies in a precoverage exactly when the other does. -/
public lemma map_mem_iff_of_combEquiv {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] (G : C ⥤ D) (K : Precoverage D)
    {E F : Covering.{u, v, max u v} C} (h : Covering.CombEquiv E F) :
    ((E.2.map G).presieve₀ ∈ K (G.obj E.1)) ↔
      ((F.2.map G).presieve₀ ∈ K (G.obj F.1)) := by
  rcases E with ⟨U, E⟩
  rcases F with ⟨V, F⟩
  change (∃ hUV : U = V,
    PreZeroHypercover.CombinatoriallyEquivalent (hUV ▸ E) F) at h
  rcases h with ⟨hUV, hEquiv⟩
  cases hUV
  have hp : (E.map G).presieve₀ = (F.map G).presieve₀ := by
    simpa [PreZeroHypercover.map] using
    congrArg (fun R : Presieve U => R.map G)
      (PreZeroHypercover.presieve₀_eq_of_combinatoriallyEquivalent hEquiv)
  exact ⟨fun h => hp ▸ h, fun h => hp.symm ▸ h⟩

/-- Every covering of the common category whose image lies in a precoverage below the fppf
precoverage has a representative among the families selected by the fppf site. -/
public lemma covering_has_representative (B : BigFppfSite.{u})
    (Q : Precoverage Scheme.{u})
    (hQ : Q ≤ Scheme.fppfPrecoverage)
    (E : Covering B.Schemes)
    (hE : (E.2.map B.inclusion).presieve₀ ∈ Q (B.inclusion.obj E.1)) :
    ∃ E' : Covering B.Schemes, B.IsCovering E' ∧
      (E'.2.map B.inclusion).presieve₀ ∈ Q (B.inclusion.obj E'.1) ∧
      Covering.CombEquiv E E' := by
  have hF : IsFppfCovering E := by
    change E.2.presieve₀ ∈ Scheme.fppfPrecoverage.comap B.inclusion E.1
    rw [Precoverage.mem_comap_iff]
    simpa [PreZeroHypercover.map] using hQ _ hE
  obtain ⟨E', hB, hCE⟩ := B.fppf_has_representative E hF
  exact ⟨E', by simpa [BigFppfSite.IsCovering] using hB,
    (map_mem_iff_of_combEquiv B.inclusion Q hCE).mp hE, hCE⟩

/-- The selected étale coverings on the underlying category of a chosen big fppf site: the
families selected by the fppf site which are étale coverings. -/
@[stacks 03FF "étale coverings"]
public abbrev etaleCovering (B : BigFppfSite.{u})
    (E : Covering B.Schemes) : Prop :=
  B.IsCovering E ∧ IsEtaleCovering E

/-- The étale precoverage of all schemes has isomorphisms and is stable under composition and
base change. -/
private theorem etalePrecoverage_hasIsos_and_stable :
    Scheme.etalePrecoverage.{u}.HasIsos ∧ Scheme.etalePrecoverage.{u}.IsStableUnderComposition ∧
      Scheme.etalePrecoverage.{u}.IsStableUnderBaseChange := by
  have : MorphismProperty.IsStableUnderComposition
      (@Etale : MorphismProperty Scheme.{u}) :=
    (inferInstance : MorphismProperty.IsMultiplicative
      (@Etale : MorphismProperty Scheme.{u})).toIsStableUnderComposition
  refine ⟨⟨fun {_ _} f hf => ?_⟩, ?_, ?_⟩
  · let _ : IsIso f := hf
    exact Scheme.etalePretopology.has_isos f
  · unfold Scheme.etalePrecoverage
    exact schemePrecoverage_stableUnderComposition _
  · unfold Scheme.etalePrecoverage
    exact schemePrecoverage_stableUnderBaseChange _

/-- **Stacks 03FF.** The étale subcollection of a chosen big fppf site satisfies the site
axioms. -/
@[stacks 03FF "étale site"]
public theorem etaleCovering_isSite (B : BigFppfSite.{u}) :
    IsSite (etaleCovering B) := by
  have ⟨_, _, _⟩ := etalePrecoverage_hasIsos_and_stable.{u}
  exact isSite_and_precoverage B.inclusion B.IsCovering
    Scheme.etalePrecoverage B.isSite

/-- **Stacks 03FF.** Every étale covering of the common category is combinatorially
equivalent to a selected étale covering. -/
@[stacks 03FF "étale covering representatives"]
public theorem etaleCovering_has_representative (B : BigFppfSite.{u})
    (E : Covering B.Schemes) (hE : IsEtaleCovering E) :
    ∃ E' : Covering B.Schemes,
      etaleCovering B E' ∧ Covering.CombEquiv E E' := by
  obtain ⟨E', hB, hEt, hCE⟩ := covering_has_representative B
    Scheme.etalePrecoverage Scheme.etalePrecoverage_le_fppfPrecoverage E hE
  exact ⟨E', ⟨hB, hEt⟩, hCE⟩

end AlgebraicGeometry

end
