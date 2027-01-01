/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Localization.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.RegularLocusFlat
public import Preliminaries.Categories.Limits.PullbackComp
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.EtaleGerm
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.ResidueField.ClosedPoint

/-!
# Regularity of a proper morphism over an étale germ

Let `f : Y ⟶ S'` be a proper morphism to a Noetherian algebraic space and `(U, u)` an étale germ of
`(S', p)`.  Then `Y ×_{S'} Spec 𝒪_{U,u}` is regular if and only if `Y` is regular at every point
over `p`.  In particular, the points `p` for which this fibre product is regular for one, or for
every, étale germ form the complement of the image under `|f|` of the points where `Y` is not
regular.

## Main results

* `DCAG.AlgebraicSpace.EtaleGerm.isRegularSpace_pullback_localHom_iff`,
  `DCAG.AlgebraicSpace.setOf_isRegularSpace_pullback_localHom_eq`,
  `DCAG.AlgebraicSpace.isOpen_compl_image_compl_regularLocus`: for `f` proper, the base change of
  `Y` to the local ring of an étale germ at `p` is regular if and only if `Y` is regular at the
  points over `p`, and these `p` form an open set if the regular locus of `Y` is open (Lemma 8.1).

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Lemma 8.1.

## Tags

regular locus, étale germ, proper morphism, algebraic space
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

open DCAG.BaseChange

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {S' Y : AlgebraicSpaces B S hS} {f : Y ⟶ S'}

namespace EtaleGerm

variable {p : Pts S'} (s : EtaleGerm S' p)

/-- Let `(U, u)` be an étale germ of `(S', p)` and `Y` an algebraic space over `S'`.  Then
`Y ×_{S'} Spec 𝒪_{U,u}` is regular at a point if and only if `Y` is regular at its image. -/
theorem ptsMap_pullback_fst_localHom_mem_regularLocus_iff (f : Y ⟶ S')
    (y : Pts (pullback f s.localHom)) :
    ptsMap (pullback.fst f s.localHom) y ∈ regularLocus Y ↔
      y ∈ regularLocus (pullback f s.localHom) := by
  -- `h : Y ×_{S'} Spec 𝒪_{U,u} ⟶ Y ×_{S'} U`
  let h : pullback f s.localHom ⟶ pullback f s.hom :=
    pullback.mapOfComp f (stalkHom s.U s.point) s.hom
  have hfst : h ≫ pullback.fst f s.hom = pullback.fst f s.localHom :=
    pullback.mapOfComp_fst _ _ _
  have sq : IsPullback h (pullback.snd f s.localHom) (pullback.snd f s.hom)
      (representedSpaceMap B S hS (stalkObjectHom s.U s.point)) :=
    pullback.isPullback_mapOfComp f _ s.hom
  have : Flat ((BigFppfOver.toScheme B S hS).map (stalkObjectHom s.U s.point)) :=
    flat_fromSpecStalk _ s.point
  have : IsPreimmersion ((BigFppfOver.toScheme B S hS).map (stalkObjectHom s.U s.point)) :=
    inferInstanceAs (IsPreimmersion (Scheme.fromSpecStalk _ s.point))
  have he : ptsMap (pullback.fst f s.localHom) y = ptsMap (pullback.fst f s.hom) (ptsMap h y) :=
    (congrArg (fun k ↦ ptsMap k y) hfst.symm).trans (congrFun (pointsMap_comp B S hS _ _ _) y)
  rw [he]
  exact (ptsMap_mem_regularLocus_iff _ (isEtale_of_isPullback B S hS _ _ _ _
    (IsPullback.of_hasPullback f s.hom).flip s.isEtale_hom) _).trans
      (ptsMap_mem_regularLocus_iff_of_isPullback _ sq y)

/-- **Lemma 8.1** (`lem:germ_regular_locus`), the criterion.  Let `f : Y ⟶ S'` be a proper morphism
to a Noetherian algebraic space, and `(U, u)` an étale germ of `(S', p)`.  Then
`Y ×_{S'} Spec 𝒪_{U,u}` is regular if and only if `Y` is regular at every point over `p`.

Source statement: "Let $f\colon Y\to S$ be a proper morphism of Noetherian algebraic spaces.
Fix $p\in|S|$. Choose an \'{e}tale germ $s\colon (U,u)\to(S,p)$.
Then $Y\times_S\operatorname{Spec}(\mathcal{O}_{U,u})$ is regular if, and only if, $Y$ is regular at
every point of $|f|^{-1}(p)$."  The algebraic space `Y` is Noetherian because `f` is proper. -/
@[paper Lan26g "lem:germ_regular_locus"]
theorem isRegularSpace_pullback_localHom_iff (hS' : IsNoetherianSpace S')
    (hf : IsProperHom f) :
    IsRegularSpace (pullback f s.localHom) ↔
      ∀ y : Pts Y, ptsMap f y = p → y ∈ regularLocus Y := by
  have hsnd : IsProperHom (pullback.snd f s.localHom) := isProperHom_snd hf
  have hY := isNoetherianSpace_of_isProperHom _ (s.isNoetherianSpace_localSpace hS') hsnd
  refine ⟨fun h y hy ↦ ?_,
    fun h ↦ (isRegularSpace_iff_forall_isClosedPt hY).2 fun q hq ↦ ?_⟩
  · -- `y` and the closed point of `Spec 𝒪_{U,u}` lift to the fibre product
    obtain ⟨w, rfl, -⟩ := exists_points_of_isPullback B S hS (AlgebraicSpaces.isPullback_hom B S hS
      (IsPullback.of_hasPullback f s.localHom)) y ((pointsEquivScheme B S hS _).symm
        (IsLocalRing.closedPoint (((BigFppfOver.toScheme B S hS).obj s.U).presheaf.stalk s.point)))
      (hy.trans (s.ptsMap_representedSpaceMap_comp_hom _ _ Scheme.fromSpecStalk_closedPoint).symm)
    exact (s.ptsMap_pullback_fst_localHom_mem_regularLocus_iff f w).2
      ((isRegularSpace_iff_forall_isRegularAt hY.2.2).1 h w)
  · -- a closed point `q` lies over the closed point of `Spec 𝒪_{U,u}`, hence over `p`
    have hq' : IsClosedPt (ptsMap (pullback.snd f s.localHom) q) := by
      simpa [IsClosedPt] using isClosedMap_ptsMap_of_isProperHom _ hsnd _ hq
    have hp : ptsMap f (ptsMap (pullback.fst f s.localHom) q) = p :=
      (congrFun (pointsMap_comp B S hS _ _ _) q).symm.trans
        ((congrArg (fun k ↦ ptsMap k q) pullback.condition).trans
          ((congrFun (pointsMap_comp B S hS _ _ _) q).trans
            (SingularityCategory.ptsMap_localHom_of_isClosedPt s hq')))
    exact (s.ptsMap_pullback_fst_localHom_mem_regularLocus_iff f q).1 (h _ hp)

end EtaleGerm

/-- **Lemma 8.1** (`lem:germ_regular_locus`), the set of points.  Let `f : Y ⟶ S'` be a proper
morphism to a Noetherian algebraic space.  The points `p` of `|S'|` for which
`Y ×_{S'} Spec 𝒪_{U,u}` is regular for some étale germ `(U, u)` of `(S', p)`, and those for which it
is regular for every étale germ, are the points outside `|f|(|Y| ∖ reg(Y))`.

Source statement: "Let $f\colon Y\to S$ be a proper morphism of Noetherian algebraic spaces. Fix
$p\in|S|$. Choose an \'{e}tale germ $s\colon (U,u)\to(S,p)$. [...] In particular, if
$\operatorname{reg}(Y)$ is open, then the collection of $p\in|S|$ for which
$Y\times_S\operatorname{Spec}(\mathcal{O}_{U,u})$ is regular for some (equivalently, every)
\'{e}tale germ $(U,u)\to(S,p)$ is the open subset
$|S|\setminus|f|(|Y|\setminus\operatorname{reg}(Y))$." That the subset is open is
`DCAG.AlgebraicSpace.isOpen_compl_image_compl_regularLocus`; the equality holds for every
regular locus. -/
@[paper Lan26g "lem:germ_regular_locus" "(locus)"]
theorem setOf_isRegularSpace_pullback_localHom_eq (hS' : IsNoetherianSpace S')
    (hf : IsProperHom f) :
    {p | ∃ s : EtaleGerm S' p, IsRegularSpace (pullback f s.localHom)} =
        (ptsMap f '' (regularLocus Y)ᶜ)ᶜ ∧
      {p | ∀ s : EtaleGerm S' p, IsRegularSpace (pullback f s.localHom)} =
        (ptsMap f '' (regularLocus Y)ᶜ)ᶜ := by
  have h (p : Pts S') : p ∈ (ptsMap f '' (regularLocus Y)ᶜ)ᶜ ↔
      ∀ y : Pts Y, ptsMap f y = p → y ∈ regularLocus Y := by
    simp only [Set.mem_compl_iff, Set.mem_image, not_exists, not_and, not_imp_not]
  constructor
  · ext p
    refine Iff.trans ?_ (h p).symm
    obtain ⟨s₀⟩ := EtaleGerm.nonempty S' p
    exact ⟨fun ⟨s, hs⟩ ↦ (s.isRegularSpace_pullback_localHom_iff hS' hf).1 hs,
      fun hp ↦ ⟨s₀, (s₀.isRegularSpace_pullback_localHom_iff hS' hf).2 hp⟩⟩
  · ext p
    refine Iff.trans ?_ (h p).symm
    obtain ⟨s₀⟩ := EtaleGerm.nonempty S' p
    exact ⟨fun hs ↦ (s₀.isRegularSpace_pullback_localHom_iff hS' hf).1 (hs s₀),
      fun hp s ↦ (s.isRegularSpace_pullback_localHom_iff hS' hf).2 hp⟩

/-- **Lemma 8.1** (`lem:germ_regular_locus`), openness.  Let `f : Y ⟶ S'` be a proper morphism of
algebraic spaces such that `reg(Y)` is open.  Then `|S'| ∖ |f|(|Y| ∖ reg(Y))` is open.  The source
statement is quoted at `DCAG.AlgebraicSpace.setOf_isRegularSpace_pullback_localHom_eq`. -/
@[paper Lan26g "lem:germ_regular_locus" "(open)"]
theorem isOpen_compl_image_compl_regularLocus (hf : IsProperHom f)
    (h : IsOpen (regularLocus Y)) : IsOpen (ptsMap f '' (regularLocus Y)ᶜ)ᶜ :=
  (isClosedMap_ptsMap_of_isProperHom f hf _ h.isClosed_compl).isOpen_compl

end DCAG.AlgebraicSpace
