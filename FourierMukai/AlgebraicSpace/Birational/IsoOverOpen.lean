/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Defs
public import StacksFrontier.AlgebraicGeometry.Spaces.OpenSubspaceCorrespondence
public import StacksFrontier.AlgebraicGeometry.Spaces.PointsBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.PointsOpenEmbedding
public import StacksFrontier.AlgebraicGeometry.Spaces.SubfunctorSectionLifting

/-!
# Morphisms which are isomorphisms over an open subspace

Let $f \colon Y \to X$ be a morphism of algebraic spaces and let $U \subseteq X$ be an open subspace
such that the projection $Y \times_X U \to U$ is an isomorphism.  Then $|f|$ restricts to a
homeomorphism from $|f|^{-1}(|U|)$ onto $|U|$.

## Main results

* `FourierMukai.AlgebraicSpace.isIso_pullback_snd_iff`: a morphism of presheaves is an isomorphism
  over a subpresheaf if and only if each section of the subpresheaf lifts uniquely.
* `FourierMukai.AlgebraicSpace.isIso_pullback_snd_of_isPullback`,
  `FourierMukai.AlgebraicSpace.isIso_pullback_snd_comp`,
  `FourierMukai.AlgebraicSpace.isIso_pullback_snd_of_comp`: base change, composition and
  cancellation.
* `FourierMukai.AlgebraicSpace.injOn_ptsMap_preimage`,
  `FourierMukai.AlgebraicSpace.range_pointsMap_ι_subset_range_ptsMap`,
  `FourierMukai.AlgebraicSpace.isOpen_image_ptsMap`,
  `FourierMukai.AlgebraicSpace.isPreirreducible_preimage_ptsMap`: the map on points over the open
  subspace.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 8.4.

## Tags

algebraic space, open subspace, isomorphism over an open subspace
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace FourierMukai.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Presheaves

variable {F F' G G' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A morphism of presheaves is an isomorphism over a subpresheaf if and only if each section of
the subpresheaf lifts uniquely. -/
theorem isIso_pullback_snd_iff (f : F ⟶ G) (U : Subfunctor G) :
    IsIso (pullback.snd f U.ι) ↔ ∀ T, ∀ t ∈ U.obj T, ∃! s, f.app T s = t := by
  refine ⟨fun h T t ht ↦ ?_, fun h ↦ isIso_pullback_snd_of_isIso_fromPreimage B S hS f U ?_⟩
  · refine existsUnique_app_eq_of_mem B S hS f U ?_ ht
    rw [← (Subfunctor.isPullback_fromPreimage U f).flip.isoPullback_hom_snd]
    infer_instance
  · refine (NatTrans.isIso_iff_isIso_app _).2 fun T ↦ (isIso_iff_bijective _).2 ⟨?_, ?_⟩
    · intro s s' hs
      exact Subtype.ext ((h T _ s.2).unique rfl (congrArg Subtype.val hs).symm)
    · intro t
      obtain ⟨s, hs, -⟩ := h T t.1 t.2
      exact ⟨⟨s, show f.app T s ∈ U.obj T from hs ▸ t.2⟩, Subtype.ext hs⟩

/-- An isomorphism over a subpresheaf is one over each smaller subpresheaf. -/
theorem isIso_pullback_snd_of_le {f : F ⟶ G} {U V : Subfunctor G}
    (hf : IsIso (pullback.snd f U.ι)) (hVU : V ≤ U) : IsIso (pullback.snd f V.ι) :=
  (isIso_pullback_snd_iff f V).2 fun T t ht ↦ (isIso_pullback_snd_iff f U).1 hf T t (hVU T ht)

/-- **Base change.**  If $f$ is an isomorphism over $U$, then its base change along $c$ is an
isomorphism over the inverse image of $U$ under $c$. -/
theorem isIso_pullback_snd_of_isPullback {c' : F' ⟶ F} {f' : F' ⟶ G'} {f : F ⟶ G} {c : G' ⟶ G}
    (sq : IsPullback c' f' f c) {U : Subfunctor G} (hf : IsIso (pullback.snd f U.ι)) :
    IsIso (pullback.snd f' (U.preimage c).ι) := by
  refine (isIso_pullback_snd_iff f' _).2 fun T t ht ↦ ?_
  have sqT := (Types.isPullback_iff _ _ _ _).1 (sq.map ((evaluation _ _).obj T))
  obtain ⟨s, hs, hs'⟩ := (isIso_pullback_snd_iff f U).1 hf T _ ht
  obtain ⟨w, hw, hw'⟩ := sqT.2.2 s t hs
  refine ⟨w, hw', fun v hv ↦ sqT.2.1 v w ⟨?_, hv.trans hw'.symm⟩⟩
  have hv' : c.app T (f'.app T v) = c.app T t := congrArg (c.app T) hv
  exact (hs' _ ((ConcreteCategory.congr_hom sqT.1 v).trans hv')).trans hw.symm

variable {H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {a : H ⟶ F} {f : F ⟶ G} {U : Subfunctor G}

/-- **Composition.**  If $f$ is an isomorphism over $U$ and $a$ is one over the inverse image of
$U$ under $f$, then the composite is an isomorphism over $U$. -/
theorem isIso_pullback_snd_comp (ha : IsIso (pullback.snd a (U.preimage f).ι))
    (hf : IsIso (pullback.snd f U.ι)) : IsIso (pullback.snd (a ≫ f) U.ι) := by
  refine (isIso_pullback_snd_iff _ _).2 fun T t ht ↦ ?_
  obtain ⟨s, hs, hs'⟩ := (isIso_pullback_snd_iff f U).1 hf T t ht
  obtain ⟨w, hw, hw'⟩ := (isIso_pullback_snd_iff a _).1 ha T s
    (show f.app T s ∈ U.obj T from hs ▸ ht)
  exact ⟨w, (congrArg (f.app T) hw).trans hs, fun v hv ↦ hw' v (hs' _ hv)⟩

/-- **Cancellation.**  If $f$ and the composite of $a$ and $f$ are isomorphisms over $U$, then $a$
is an isomorphism over the inverse image of $U$ under $f$. -/
theorem isIso_pullback_snd_of_comp (hf : IsIso (pullback.snd f U.ι))
    (haf : IsIso (pullback.snd (a ≫ f) U.ι)) : IsIso (pullback.snd a (U.preimage f).ι) := by
  refine (isIso_pullback_snd_iff a _).2 fun T s hs ↦ ?_
  obtain ⟨w, hw, hw'⟩ := (isIso_pullback_snd_iff _ U).1 haf T _ hs
  exact ⟨w, ((isIso_pullback_snd_iff f U).1 hf T _ hs).unique hw rfl,
    fun v hv ↦ hw' v (congrArg (f.app T) hv)⟩

end Presheaves

section Points

attribute [local instance] pointTopology

variable {X Y : AlgebraicSpaces B S hS} {f : Y ⟶ X} {U : Subfunctor X.1}

/-- The points of $Y \times_X U$ are the points of $Y$ over $|U|$. -/
theorem range_pointsMap_pullback_fst_ι (f : Y ⟶ X) (U : Subfunctor X.1) :
    Set.range (pointsMap B S hS _ (pullback.fst f.hom U.ι)) =
      ptsMap f ⁻¹' Set.range (pointsMap B S hS U.toFunctor U.ι) := by
  simpa only [Set.image_univ, Set.preimage_univ] using
    (preimage_image_pointsMap_of_isPullback B S hS
      (IsPullback.of_hasPullback f.hom U.ι).flip Set.univ).symm

/-- The points of the inverse image of $U$ under $f$ are the points of $Y$ over $|U|$. -/
theorem range_pointsMap_preimage_ι (f : Y ⟶ X) (U : Subfunctor X.1) :
    Set.range (pointsMap B S hS _ (U.preimage f.hom).ι) =
      ptsMap f ⁻¹' Set.range (pointsMap B S hS U.toFunctor U.ι) := by
  simpa only [Set.image_univ, Set.preimage_univ] using
    (preimage_image_pointsMap_of_isPullback B S hS
      (Subfunctor.isPullback_fromPreimage U f.hom) Set.univ).symm

/-- If $f$ is an isomorphism over the open subspace $U$, then $Y \times_X U \to X$ is an open
embedding on points, with image $|U|$. -/
theorem isOpenEmbedding_pointsMap_pullback_fst_comp (hU : IsOpenSubspace B S hS U)
    (hf : IsIso (pullback.snd f.hom U.ι)) :
    Topology.IsOpenEmbedding (pointsMap B S hS _ (pullback.fst f.hom U.ι ≫ f.hom)) ∧
      Set.range (pointsMap B S hS _ (pullback.fst f.hom U.ι ≫ f.hom)) =
        Set.range (pointsMap B S hS U.toFunctor U.ι) := by
  rw [pullback.condition]
  refine ⟨isOpenEmbedding_pointsMap B S hS _ (MorphismProperty.RespectsIso.precomp _ _ _ hU.2), ?_⟩
  have h : Function.Surjective (pointsMap B S hS _ (pullback.snd f.hom U.ι)) :=
    (pointsHomeomorphOfIso B S hS (asIso (pullback.snd f.hom U.ι))).surjective
  rw [pointsMap_comp, h.range_comp]

/-- If $f$ is an isomorphism over the open subspace $U$, then $|f|$ is injective on
$|f|^{-1}(|U|)$. -/
theorem injOn_ptsMap_preimage (hU : IsOpenSubspace B S hS U)
    (hf : IsIso (pullback.snd f.hom U.ι)) :
    Set.InjOn (ptsMap f) (ptsMap f ⁻¹' Set.range (pointsMap B S hS U.toFunctor U.ι)) := by
  rw [← range_pointsMap_pullback_fst_ι]
  rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ h
  refine congrArg _ ((isOpenEmbedding_pointsMap_pullback_fst_comp hU hf).1.injective ?_)
  simpa only [pointsMap_comp_apply] using h

/-- If $f$ is an isomorphism over the open subspace $U$, then $|U|$ lies in the image of $|f|$. -/
theorem range_pointsMap_ι_subset_range_ptsMap (hU : IsOpenSubspace B S hS U)
    (hf : IsIso (pullback.snd f.hom U.ι)) :
    Set.range (pointsMap B S hS U.toFunctor U.ι) ⊆ Set.range (ptsMap f) := by
  rw [← (isOpenEmbedding_pointsMap_pullback_fst_comp hU hf).2, pointsMap_comp]
  exact Set.range_comp_subset_range _ _

/-- If $f$ is an isomorphism over the open subspace $U$, then $|f|$ maps open subsets of
$|f|^{-1}(|U|)$ to open subsets of $|X|$. -/
theorem isOpen_image_ptsMap (hU : IsOpenSubspace B S hS U)
    (hf : IsIso (pullback.snd f.hom U.ι)) {W : Set (Pts Y)} (hW : IsOpen W)
    (hWU : W ⊆ ptsMap f ⁻¹' Set.range (pointsMap B S hS U.toFunctor U.ι)) :
    IsOpen (ptsMap f '' W) := by
  have h := (isOpenEmbedding_pointsMap_pullback_fst_comp hU hf).1.isOpenMap _
    (hW.preimage (continuous_pointsMap B S hS (pullback.fst f.hom U.ι)))
  rwa [pointsMap_comp, Set.image_comp, Set.image_preimage_eq_of_subset
    (hWU.trans (range_pointsMap_pullback_fst_ι f U).ge)] at h

/-- If $f$ is an isomorphism over the open subspace $U$ of an irreducible algebraic space, then
$|f|^{-1}(|U|)$ is irreducible or empty. -/
theorem isPreirreducible_preimage_ptsMap (hU : IsOpenSubspace B S hS U)
    (hf : IsIso (pullback.snd f.hom U.ι)) (hX : IrreducibleSpace (Pts X)) :
    IsPreirreducible (ptsMap f ⁻¹' Set.range (pointsMap B S hS U.toFunctor U.ι)) := by
  have h : IsPreirreducible (Set.univ : Set (points B S hS (pullback f.hom U.ι))) :=
    (PreirreducibleSpace.isPreirreducible_univ (X := Pts X)).preimage
      (isOpenEmbedding_pointsMap_pullback_fst_comp hU hf).1
  rw [← range_pointsMap_pullback_fst_ι, ← Set.image_univ]
  exact h.image _ (continuous_pointsMap B S hS _).continuousOn

end Points

end FourierMukai.AlgebraicSpace
