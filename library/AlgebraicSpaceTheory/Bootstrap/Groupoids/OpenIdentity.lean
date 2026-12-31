/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Representable/Bootstrap/FlatRelationQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.RestrictionComparison
public import Preliminaries.CommutativeAlgebra.Category.Ring.FinitePresentation
public import SchemeTheory.Descent.OpenSubsetFpqc
public import SchemeTheory.Descent.QuasiCoherent.TopologyComparison
public import SchemeTheory.Descent.Topologies.StandardCoveringDisjointUnion
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.FinerTopologies
public import SchemeTheory.EtaleCohomology.Topologies.StandardRefinement
public import SchemeTheory.GroupoidSchemes.FiniteFlatQuotient.ArrowDescentEffective
public import SchemeTheory.GroupoidSchemes.FiniteFlatQuotient.QuotientArrows
public import SchemeTheory.LimitsOfSchemes.General.Approximation
public import SchemeTheory.MoreOnMorphisms.Descent.SeparatedQuasiFiniteSchemeDescent
public import SchemeTheory.MorphismsOfSchemes.Syntomic.BaseChange
public import SchemeTheory.TopologiesOnSchemes.Smooth.StandardRefinement
public import SchemeTheory.TopologiesOnSchemes.Syntomic.StandardRefinement
public import SchemeTheory.TopologiesOnSchemes.Zariski.StandardCovering

/-!
# Groupoid schemes with open identity

Let `G` be a groupoid scheme that is an equivalence relation, with flat and locally finitely
presented source.  If its identity is an open immersion, its source and target are étale.  The
identity of a groupoid scheme `K` is an open immersion if the restriction of `K` along a faithfully
flat, quasi-compact morphism `q` is an equivalence relation in which the kernel pair of `q` is open.

## Main results

* `DCAG.Groupoids.GroupoidScheme.etale_source_of_isOpenImmersion_identity`: the source is étale if
  the identity is an open immersion.
* `DCAG.Groupoids.GroupoidScheme.isOpenImmersion_identity_of_isPullback`: the identity of `K` is an
  open immersion if the equivalence relation `G` is the restriction of `K` along a faithfully flat,
  quasi-compact morphism `q` and the kernel pair of `q` is open in the arrows of `G`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Groupoids.GroupoidScheme

variable {S : Scheme.{u}}

section OpenIdentity

variable (G : GroupoidScheme S) [Mono (groupoidPreRelation G)]

variable {G} in
/-- Two arrows of an equivalence relation with the same target and the same source are equal. -/
private theorem arrows_hom_ext {T : Over S} {a b : T ⟶ G.arrows}
    (ht : a ≫ G.target = b ≫ G.target) (hs : a ≫ G.source = b ≫ G.source) : a = b :=
  (cancel_mono (groupoidPreRelation G)).1 (prod.hom_ext (by simpa using ht) (by simpa using hs))

/-- For an equivalence relation `R`, the diagonal of the source is the base change of the identity
along `(a, b) ↦ a ∘ b⁻¹`. -/
private theorem exists_isPullback_diagonal_source :
    ∃ d : pullback G.source G.source ⟶ G.arrows,
      IsPullback (pullback.diagonal G.source) G.target d G.identity := by
  let d : pullback G.source G.source ⟶ G.arrows :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ G.inverse)
      (by rw [Category.assoc, G.target_inverse, pullback.condition]) ≫ G.comp
  have hdt : d ≫ G.target = pullback.fst G.source G.source ≫ G.target := by
    simp [d, G.target_comp]
  have hds : d ≫ G.source = pullback.snd G.source G.source ≫ G.target := by
    simp [d, G.source_comp, G.source_inverse]
  refine ⟨d, .mk' (arrows_hom_ext ?_ ?_) (fun T a b h _ ↦ ?_) fun T p q h ↦ ?_⟩
  · simp [hdt, G.target_identity]
  · simp [hds, G.source_identity]
  · simpa using h =≫ pullback.fst _ _
  · have ht : p ≫ pullback.fst _ _ ≫ G.target = q := by
      simpa [hdt, G.target_identity] using h =≫ G.target
    have hs : p ≫ pullback.snd _ _ ≫ G.target = q := by
      simpa [hds, G.source_identity] using h =≫ G.source
    have hp : p ≫ pullback.fst _ _ = p ≫ pullback.snd _ _ :=
      arrows_hom_ext (by simp [ht, hs]) (by simp [pullback.condition])
    exact ⟨p ≫ pullback.fst _ _, pullback.hom_ext (by simp) (by simp [hp]), by simp [ht]⟩

variable [IsOpenImmersion G.identity.left]

/-- If the identity of an equivalence relation is an open immersion, so is the diagonal of its
source. -/
theorem isOpenImmersion_diagonal_source : IsOpenImmersion (pullback.diagonal G.source.left) := by
  obtain ⟨d, hd⟩ := exists_isPullback_diagonal_source G
  have : IsOpenImmersion (pullback.diagonal G.source).left :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (hd.map (Over.forget S)).flip ‹_›
  have h := (IsPullback.of_hasPullback G.source G.source).map (Over.forget S)
  have he : (pullback.diagonal G.source).left ≫ h.isoPullback.hom =
    pullback.diagonal G.source.left :=
    pullback.hom_ext (by simp [← Over.comp_left]) (by simp [← Over.comp_left])
  exact he ▸ inferInstance

variable [Flat G.source.left] [LocallyOfFinitePresentation G.source.left]

/-- If the identity of a flat, locally finitely presented equivalence relation is an open immersion,
its source is étale. -/
theorem etale_source_of_isOpenImmersion_identity : Etale G.source.left :=
  have := isOpenImmersion_diagonal_source G
  Etale.of_formallyUnramified_of_flat _

/-- If the identity of a flat, locally finitely presented equivalence relation is an open immersion,
its target is étale. -/
theorem etale_target_of_isOpenImmersion_identity : Etale G.target.left := by
  have := etale_source_of_isOpenImmersion_identity G
  have := groupoidInverse_left_isIso G
  rw [← G.source_inverse, Over.comp_left]
  infer_instance

end OpenIdentity

section Descent

variable {G K : GroupoidScheme S} {q : G.objects ⟶ K.objects} {r : G.arrows ⟶ K.arrows}

/-- Let `G` be the restriction of `K` along `q`.  A property that is stable under base change and
composition passes from `q` to the map of arrows. -/
private theorem mapArrows_mem_of_isPullback (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] [P.IsStableUnderComposition]
    (h : IsPullback r (groupoidPreRelation G) (groupoidPreRelation K) (prod.map q q))
    (hq : P q.left) : P r.left :=
  P.of_isPullback (h.map (Over.forget S)).flip (prodMap_left_mem q q hq hq)

attribute [local instance] surjective_isStableUnderComposition

/-- Monomorphisms of schemes descend along faithfully flat, quasi-compact morphisms. -/
private theorem descendsAlong_monomorphisms :
    (MorphismProperty.monomorphisms Scheme.{u}).DescendsAlong
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  have := MorphismProperty.IsStableUnderBaseChange.inf (P := @Surjective.{u}) (Q := @Flat.{u})
  have := MorphismProperty.IsStableUnderBaseChange.inf (P := @Surjective.{u} ⊓ @Flat)
    (Q := @QuasiCompact)
  rw [← MorphismProperty.diagonal_isomorphisms]
  infer_instance

variable [Surjective q.left] [Flat q.left]

/-- If the restriction of a groupoid scheme `K` along a faithfully flat, quasi-compact morphism is
an equivalence relation, so is `K`. -/
theorem mono_groupoidPreRelation_of_isPullback [QuasiCompact q.left] [Mono (groupoidPreRelation G)]
    (h : IsPullback r (groupoidPreRelation G) (groupoidPreRelation K) (prod.map q q)) :
    Mono (groupoidPreRelation K) := by
  have := descendsAlong_monomorphisms.{u}
  have hq (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] [P.IsStableUnderComposition]
      (hP : P q.left) : P (prod.map q q).left := prodMap_left_mem q q hP hP
  have : Mono (groupoidPreRelation K).left :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := MorphismProperty.monomorphisms _)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (h.map (Over.forget S)).flip
      ⟨⟨hq @Surjective inferInstance, hq @Flat inferInstance⟩, hq @QuasiCompact inferInstance⟩
      inferInstance
  exact Over.mono_of_mono_left _

/-- Let `G` be the restriction of `K` along a faithfully flat, locally finitely presented morphism
`q`. A property that is local on the source for the fppf topology and holds for the source of `G`
followed by `q` holds for the source of `K`. -/
theorem source_mem_of_isPullback [LocallyOfFinitePresentation q.left]
    (P : MorphismProperty Scheme.{u})
    [P.IsLocalAtSource Scheme.fppfPrecoverage]
    (h : IsPullback r (groupoidPreRelation G) (groupoidPreRelation K) (prod.map q q))
    (hP : P (G.source ≫ q).left) : P K.source.left := by
  have : Surjective r.left := mapArrows_mem_of_isPullback @Surjective h inferInstance
  have : Flat r.left := mapArrows_mem_of_isPullback @Flat h inferInstance
  have : LocallyOfFinitePresentation r.left :=
    mapArrows_mem_of_isPullback @LocallyOfFinitePresentation h inferInstance
  have hs : r ≫ K.source = G.source ≫ q := by simpa using h.w =≫ prod.snd
  refine MorphismProperty.IsLocalAtSource.of_forall_comp (P := P)
    r.left.singleton_mem_fppfPrecoverage ?_
  rintro _ _ ⟨⟩
  exact (congrArg (fun f ↦ P f.left) hs).mpr hP

/-- Let the equivalence relation `G` be the restriction of `K` along a faithfully flat,
quasi-compact morphism `q`.  If the kernel pair of `q` is open in the arrows of `G`, the identity of
`K` is an open immersion. -/
theorem isOpenImmersion_identity_of_isPullback [QuasiCompact q.left] [Mono (groupoidPreRelation G)]
    (h : IsPullback r (groupoidPreRelation G) (groupoidPreRelation K) (prod.map q q))
    {R : Over S} (k : R ⟶ G.arrows) (hk : IsPullback (k ≫ G.target) (k ≫ G.source) q q)
    [IsOpenImmersion k.left] : IsOpenImmersion K.identity.left := by
  have : Surjective r.left := mapArrows_mem_of_isPullback @Surjective h inferInstance
  have : Flat r.left := mapArrows_mem_of_isPullback @Flat h inferInstance
  have : QuasiCompact r.left := mapArrows_mem_of_isPullback @QuasiCompact h inferInstance
  have hd := isPullback_prodLift_of_isPullback (.of_horiz_isIso
    ⟨(Category.id_comp q).trans (Category.comp_id q).symm⟩)
    (.of_vert_isIso ⟨(Category.comp_id q).trans (Category.id_comp q).symm⟩) hk
  have := mono_groupoidPreRelation_of_isPullback h
  have h' : IsPullback k ((k ≫ G.target) ≫ q) r K.identity := by
    have hG : k ≫ groupoidPreRelation G = prod.lift ((k ≫ G.target) ≫ 𝟙 _)
      ((k ≫ G.source) ≫ 𝟙 _) := by
      simp
    have hK : K.identity ≫ groupoidPreRelation K = prod.lift (𝟙 _) (𝟙 _) := by
      simp [K.target_identity, K.source_identity]
    rw [← hG, ← hK] at hd
    refine hd.of_right ((cancel_mono (groupoidPreRelation K)).1 ?_) h.flip
    rw [Category.assoc, h.w, ← Category.assoc, hd.w]
    simp only [Category.assoc]
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @IsOpenImmersion)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (h'.map (Over.forget S)) ⟨⟨‹_›, ‹_›⟩, ‹_›⟩ ‹_›

end Descent

end DCAG.Groupoids.GroupoidScheme

end
