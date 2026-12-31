/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/PseudoCoherentMorphism/FppfDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.Composition
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.FiniteLocallyFreeDescent
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.FinitePresentation
public import SchemeTheory.MoreOnMorphisms.Topologies.Fppf.LocallyQuasiFiniteRefinement

/-!
# Pseudo-coherence is local on the source for the fppf topology

## Main results

* `AlgebraicGeometry.PseudoCoherent.isLocalAtSource_fppfPrecoverage`: pseudo-coherence of morphisms
  is local on the source for the fppf topology.

## References

* [Stacks Project, Tag 0699](https://stacks.math.columbia.edu/tag/0699)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A flat morphism locally of finite presentation is pseudo-coherent. -/
private theorem pseudoCoherent_of_flat_inf_locallyOfFinitePresentation {X Y : Scheme.{u}}
    {f : X ⟶ Y} (hf : (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) f) :
    PseudoCoherent f := by
  have : Flat f := hf.1
  have : LocallyOfFinitePresentation f := hf.2
  infer_instance

/-- A finite locally free morphism is pseudo-coherent. -/
private theorem pseudoCoherent_of_isFiniteLocallyFree {X Y : Scheme.{u}} {f : X ⟶ Y}
    (hf : DCAG.Morphisms.IsFiniteLocallyFree f) : PseudoCoherent f :=
  pseudoCoherent_of_flat_inf_locallyOfFinitePresentation
    ⟨DCAG.Morphisms.IsFiniteLocallyFree.flat _,
      DCAG.Morphisms.IsFiniteLocallyFree.locallyOfFinitePresentation _⟩

/-- Let a pseudo-coherent morphism `p` factor as `l ≫ q` with `q` and `q ≫ f` pseudo-coherent.  Then
`p ≫ f` is pseudo-coherent. -/
private theorem pseudoCoherent_comp_of_comp_eq {Z U X Y : Scheme.{u}} {p : Z ⟶ X} {l : Z ⟶ U}
    {q : U ⟶ X} (h : l ≫ q = p) (f : X ⟶ Y) [PseudoCoherent p] [PseudoCoherent q]
    [PseudoCoherent (q ≫ f)] : PseudoCoherent (p ≫ f) := by
  subst h
  have : PseudoCoherent l := pseudoCoherent_of_comp l q
  rw [Category.assoc]
  infer_instance

/-- Pseudo-coherence of morphisms of schemes is local on the source for the fppf topology. -/
@[stacks 0699]
instance PseudoCoherent.isLocalAtSource_fppfPrecoverage :
    MorphismProperty.IsLocalAtSource (@PseudoCoherent.{u} : MorphismProperty Scheme.{u})
      Scheme.fppfPrecoverage := by
  have hls : IsZariskiLocalAtSource (@PseudoCoherent.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.PseudoCoherent)
  have : MorphismProperty.RespectsIso (@PseudoCoherent.{u}) := hls.toRespects
  refine MorphismProperty.IsLocalAtSource.mk_of_iff_of_zeroHypercover fun f 𝒮 ↦ ?_
  have hmem (i : 𝒮.I₀) : PseudoCoherent (𝒮.f i) :=
    pseudoCoherent_of_flat_inf_locallyOfFinitePresentation (Scheme.Cover.map_prop 𝒮 i)
  refine ⟨fun hf i ↦ pseudoCoherent_comp (hf := hmem i) (hg := hf) _ _, fun hcomp ↦ ?_⟩
  obtain ⟨𝒰, W, g, 𝒲, T, h, hg, hh, -, hfac⟩ :=
    DCAG.Topologies.Fppf.exists_openCover_finiteLocallyFree_refinement _ 𝒮
  have key (j k) : PseudoCoherent (h j k ≫ (𝒲 j).f k ≫ g j ≫ 𝒰.f j ≫ f) := by
    obtain ⟨i, l, hl⟩ := hfac j k
    have := hmem i
    have : PseudoCoherent (𝒮.f i ≫ f) := hcomp i
    have : PseudoCoherent (h j k) := pseudoCoherent_of_isFiniteLocallyFree (hh j k).2
    have : PseudoCoherent (g j) := pseudoCoherent_of_isFiniteLocallyFree (hg j).2
    simpa only [Category.assoc] using pseudoCoherent_comp_of_comp_eq hl f
  exact IsZariskiLocalAtSource.of_openCover 𝒰 fun j ↦
    pseudoCoherent_of_comp_surjective_finiteLocallyFree (g j) _ (hg j).1 (hg j).2
      (IsZariskiLocalAtSource.of_openCover (𝒲 j) fun k ↦
        pseudoCoherent_of_comp_surjective_finiteLocallyFree (h j k) _ (hh j k).1 (hh j k).2
          (key j k))

end AlgebraicGeometry
