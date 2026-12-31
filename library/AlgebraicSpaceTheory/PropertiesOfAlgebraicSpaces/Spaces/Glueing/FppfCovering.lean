/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Glueing/FppfCovering.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Glueing.SheafCoproduct
public import SchemeTheory.TopologiesOnSchemes.Fppf.Subcanonical
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairRelation

/-!
# Covering sieves and locally surjective maps on a big fppf site

A jointly surjective family of open immersions generates a covering sieve of a big fppf site. A
transformation of presheaves that is surjective and étale, in the sense of representable
transformations, is locally surjective.

## Main results

* `AlgebraicGeometry.Space.open_cover_mem_bigFppf_topology` and
  `AlgebraicGeometry.Space.generate_ofArrows_mem_topology_of_openCover`: families of open
  immersions, on the big fppf site and on its slice over `S`.
* `AlgebraicGeometry.Space.isLocallySurjective_of_surjective_etale`: surjective étale
  transformations are locally surjective.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u})

/-- A jointly surjective family of open immersions into an object of a big fppf site generates a
covering sieve. -/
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
    refine ⟨fun x ↦ ?_, fun i ↦ hopen i.down⟩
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

/-- A jointly surjective family of open immersions into an object of the big fppf site over `S`
generates a covering sieve. -/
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

/-- A transformation of presheaves on the big fppf site over `S` that is surjective and étale is
locally surjective. -/
theorem isLocallySurjective_of_surjective_etale
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G)
    (hs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f)
    (he : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f) :
    Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) f := by
  refine ⟨fun {T} y ↦ ?_⟩
  let ξ : yoneda.obj T ⟶ G := yonedaEquiv.symm y
  let q := hs.rep.snd ξ
  have hcover : Sieve.generate (Presieve.singleton q) ∈
      BigFppfOver.topology B S hS T := by
    rw [BigFppfOver.topology, B.topology.mem_over_iff, Sieve.overEquiv_generate,
      ← Sieve.arrows_generate_map_eq_functorPushforward, Sieve.generate_sieve,
      Presieve.map_singleton]
    exact AlgebraicGeometry.BigFppfSite.generate_singleton_mem_topology B q.left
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
