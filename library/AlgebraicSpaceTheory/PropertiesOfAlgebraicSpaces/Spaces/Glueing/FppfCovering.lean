/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Glueing/FppfCovering.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Glueing.SheafCoproduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Glueing.SmallSite
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import Mathlib.CategoryTheory.Sites.Sieves.Functoriality
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairRelation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings

/-!
# Recognizing covering sieves and locally surjective maps on a big fppf site

Zariski open coverings are fppf coverings, so a jointly surjective family of open immersions
generates a covering sieve of a big fppf site. Conversely, a point of an object of the slice
over a scheme is in the image of some member of any covering sieve of it.
These facts turn the relative properties `surjective` and `étale` of a representable
transformation of presheaves into local surjectivity for the fppf topology, and back.

## Main results

* `AlgebraicGeometry.Space.open_cover_mem_bigFppf_topology`: a jointly surjective family of
  open immersions generates a covering sieve.
* `AlgebraicGeometry.Space.surjective_of_representable_locallySurjective` and
  `AlgebraicGeometry.Space.isLocallySurjective_of_surjective_etale` relate the relative
  properties to local surjectivity.

## Implementation notes

A covering family of the chosen bounded system is recovered from an arbitrary fppf covering
by `AlgebraicGeometry.BigFppfSite.fppf_has_representative`, which only gives a
combinatorially equivalent family; the two have the same associated presieve, which is what
the topology sees. To pass between the site and its slice, the sieve is transported along
`CategoryTheory.Sieve.overEquiv`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u})

/-- A jointly surjective family of open immersions into an object of a big fppf site
generates a covering sieve: it is a Zariski, hence fppf, covering. -/
theorem open_cover_mem_bigFppf_topology {X : Scheme.{u}} (hX : B.Contains X)
    {I : Type u} (Y : I → B.Schemes) (f : ∀ i, Y i ⟶ B.obj hX)
    (hopen : ∀ i, AlgebraicGeometry.IsOpenImmersion (B.inclusion.map (f i)))
    (hsurj : ∀ x : B.inclusion.obj (B.obj hX),
      ∃ i y, (B.inclusion.map (f i)).base y = x) :
    Sieve.generate (Presieve.ofArrows Y f) ∈ B.topology (B.obj hX) := by
  let E₀ : PreZeroHypercover.{u} (B.obj hX) := ⟨I, Y, f⟩
  let E : Covering.{u + 1, u, u + 1} B.Schemes :=
    ⟨B.obj hX, E₀.reindex Equiv.ulift.{u + 1, u}⟩
  have hz : (E.2.map B.inclusion).presieve₀ ∈
      Scheme.zariskiPrecoverage (B.inclusion.obj E.1) := by
    rw [Scheme.ofArrows_mem_precoverage_iff (P := @AlgebraicGeometry.IsOpenImmersion)]
    refine ⟨fun x => ?_, fun i => hopen i.down⟩
    obtain ⟨i, y, hy⟩ := hsurj x
    exact ⟨ULift.up i, y, hy⟩
  have hfp : IsFppfCovering E := by
    rw [IsFppfCovering, Precoverage.mem_comap_iff, ← PreZeroHypercover.presieve₀_map]
    exact Scheme.zariskiPrecoverage_le_fppfPrecoverage _ hz
  obtain ⟨⟨X', E'⟩, hE', hEquiv⟩ := B.fppf_has_representative E hfp
  have hpre : E.2.presieve₀ ∈ B.precoverage E.1 := by
    obtain ⟨hX', hComb⟩ := hEquiv
    dsimp only at hX'
    subst X'
    rw [PreZeroHypercover.presieve₀_eq_of_combinatoriallyEquivalent hComb]
    exact ⟨E', rfl, hE'⟩
  simpa only [E, PreZeroHypercover.presieve₀_reindex] using
    (Precoverage.generate_mem_toGrothendieck hpre)

variable (S : Scheme.{u}) (hS : B.Contains S)

/-- A jointly surjective family of open immersions into an object of the big fppf category over
`S` generates a covering sieve for the localized topology. -/
theorem generate_ofArrows_mem_topology_of_openCover {A : BigFppfOver B S hS}
    {I : Type u} (W : I → BigFppfOver B S hS) (j : ∀ i, W i ⟶ A)
    (hopen : ∀ i, _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (j i)))
    (hsurj : ∀ x : (BigFppfOver.toScheme B S hS).obj A,
      ∃ (i : I) (y : (BigFppfOver.toScheme B S hS).obj (W i)),
        ((BigFppfOver.toScheme B S hS).map (j i)).base y = x) :
    Sieve.generate (Presieve.ofArrows W j) ∈ BigFppfOver.topology B S hS A := by
  rw [BigFppfOver.topology, GrothendieckTopology.mem_over_iff, Sieve.overEquiv_generate,
    ← Sieve.overEquiv_generate, Sieve.overEquiv_ofArrows]
  exact open_cover_mem_bigFppf_topology B A.left.2 (fun i ↦ (W i).left) (fun i ↦ (j i).left)
    hopen hsurj

/-- A transformation of presheaves on the big fppf site over `S` which is surjective and
étale after every representable base change is locally surjective. -/
theorem isLocallySurjective_of_surjective_etale
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G)
    (hs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f)
    (he : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f) :
    Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) f := by
  refine ⟨fun {T} y => ?_⟩
  let ξ : yoneda.obj T ⟶ G := yonedaEquiv.symm y
  let q := hs.rep.snd ξ
  have hcover : Sieve.generate (Presieve.singleton q) ∈
      BigFppfOver.topology B S hS T := by
    rw [BigFppfOver.topology, B.topology.mem_over_iff, Sieve.overEquiv_generate,
      ← Sieve.arrows_generate_map_eq_functorPushforward, Sieve.generate_sieve,
      Presieve.map_singleton]
    exact singleton_mem_bigFppf_topology B q.left
      (hs.property_snd ξ) (he.property ξ (hs.rep.fst ξ) q (hs.rep.isPullback ξ))
  apply (BigFppfOver.topology B S hS).superset_covering _ hcover
  apply (Sieve.generate_le_iff _ _).mpr
  rintro _ _ ⟨⟩
  refine ⟨yonedaEquiv (hs.rep.fst ξ), ?_⟩
  have hw := congrArg yonedaEquiv (hs.rep.isPullback ξ).w
  rw [← yonedaEquiv_naturality ξ q] at hw
  simpa [ξ, yonedaEquiv_comp] using hw

end AlgebraicGeometry.Space

end
