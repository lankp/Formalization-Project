/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiCompactFpqcLocalAtTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcTargetLocalityTransfer

/-!
# Quasi-compact morphisms are fpqc local on the base

## Main results

* `AlgebraicGeometry.Space.isQuasiCompactSpace_of_finite_jointly_surjective`: an algebraic space
  covered by finitely many quasi-compact ones is quasi-compact.
* `AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace_pullback_affine`: a morphism is
  quasi-compact if its base changes to the affine schemes over the target are quasi-compact.
* `AlgebraicGeometry.Space.quasiCompact_isLocalAtTarget_fpqc`: being quasi-compact is fpqc local on
  the base.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Points

attribute [local instance] pointTopology

/-- An algebraic space over `S` whose points are covered by the images of finitely many
quasi-compact algebraic spaces is quasi-compact. -/
theorem isQuasiCompactSpace_of_finite_jointly_surjective {I : Type w} [Finite I]
    {Fi : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hFi : ∀ i, IsAlgebraicSpace B S hS (Fi i)) (hG : IsAlgebraicSpace B S hS G)
    (f : ∀ i, Fi i ⟶ G) (hf : IsJointlySurjective B S hS Fi f)
    (hFiqc : ∀ i, IsQuasiCompactSpace B S hS (Fi i)) :
    IsQuasiCompactSpace B S hS G := by
  have _ (i : I) : CompactSpace (points B S hS (Fi i)) :=
    (isQuasiCompactSpace_iff_compactSpace_points B S hS (Fi i) (hFi i)).mp (hFiqc i)
  refine (isQuasiCompactSpace_iff_compactSpace_points B S hS G hG).mpr ⟨?_⟩
  rw [← hf]
  exact isCompact_iUnion fun i ↦ isCompact_range (continuous_pointsMap B S hS (f i))

/-- An affine scheme is a quasi-compact algebraic space. -/
theorem isQuasiCompactSpace_yoneda_of_isAffine (T : BigFppfOver B S hS)
    (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj T)) :
    IsQuasiCompactSpace B S hS (yoneda.obj T) := by
  have _ : IsAffine ((BigFppfOver.toScheme B S hS).obj T) := hT
  exact (isQuasiCompactSpace_iff_compactSpace_points B S hS (yoneda.obj T)
    (isAlgebraicSpace_yoneda B S hS T)).mpr (compactSpace_points_yoneda B S hS T)

end Points

/-- The composite of an isomorphism and a quasi-compact morphism is quasi-compact. -/
theorem isQuasiCompact_isIso_comp {F F' G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ⟶ F')
    [IsIso e] {f : F' ⟶ G} (hf : IsQuasiCompact B S hS f) :
    IsQuasiCompact B S hS (e ≫ f) :=
  isQuasiCompact_of_isPullback B S hS
    (IsPullback.of_horiz_isIso (fst := e) (snd := e ≫ f) (f := f) (g := 𝟙 G) ⟨by simp⟩) hf

/-- If the composite of an isomorphism `e` and `f` is quasi-compact, then so is `f`. -/
theorem isQuasiCompact_of_isIso_comp {F F' G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ⟶ F')
    [IsIso e] {f : F' ⟶ G} (hf : IsQuasiCompact B S hS (e ≫ f)) :
    IsQuasiCompact B S hS f := by
  simpa using isQuasiCompact_isIso_comp B S hS (inv e) hf

/-- The second projection of the fibre product of algebraic spaces over `S` is quasi-compact if and
only if that of the fibre product of presheaves is. -/
theorem quasiCompactMorphismProperty_pullback_snd_iff {X Y Z : AlgebraicSpaces B S hS}
    (f : X ⟶ Z) (g : Y ⟶ Z) :
    quasiCompactProperty B S hS (pullback.snd f g) ↔
      IsQuasiCompact B S hS (pullback.snd f.hom g.hom) := by
  have : (quasiCompactProperty B S hS).IsStableUnderBaseChange :=
    isQuasiCompact_isStableUnderBaseChange B S hS
  have : (quasiCompactProperty B S hS).RespectsIso :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact (quasiCompactProperty B S hS).pullback_snd_iff_of_isPullback
    (AlgebraicSpaces.isPullback_fiberProduct B S hS f g)

/-- The projection `F ×[H] G ⟶ G` is quasi-compact if the projection `G ×[H] F ⟶ G` is. -/
theorem isQuasiCompact_pullback_snd_of_fst {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ H)
    (g : G ⟶ H) (h : IsQuasiCompact B S hS (pullback.fst g f)) :
    IsQuasiCompact B S hS (pullback.snd f g) := by
  rw [← pullbackSymmetry_hom_comp_fst]
  exact isQuasiCompact_isIso_comp B S hS _ h

/-- A morphism `f : F ⟶ G` of algebraic spaces over `S` is quasi-compact if its base changes to the
affine schemes over `G` are quasi-compact algebraic spaces. -/
theorem isQuasiCompact_of_isQuasiCompactSpace_pullback_affine
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G)
    (hf : ∀ (T : BigFppfOver B S hS), IsAffine ((BigFppfOver.toScheme B S hS).obj T) →
      ∀ g : yoneda.obj T ⟶ G, IsQuasiCompactSpace B S hS (pullback g f)) :
    IsQuasiCompact B S hS f := by
  intro Z hZ hZqc k
  obtain ⟨U, a, haffine, hasurj, -⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS Z hZ).mp hZqc
  have hQ : IsAlgebraicSpace B S hS (pullback k f) :=
    isAlgebraicSpace_pullback B S hS k f hZ hF hG
  refine isQuasiCompactSpace_of_finite_jointly_surjective B S hS
    (I := PUnit.{1}) (Fi := fun _ ↦ pullback a (pullback.fst k f))
    (fun _ ↦ isAlgebraicSpace_pullback B S hS a (pullback.fst k f)
      (isAlgebraicSpace_yoneda B S hS U) hQ hZ)
    hQ (fun _ ↦ pullback.snd a (pullback.fst k f)) ?_ fun _ ↦
      isQuasiCompactSpace_of_iso B S hS
        (pullbackRightPullbackFstIso k f a).symm (hf U haffine (a ≫ k))
  rw [isJointlySurjective_const_iff]
  exact surjective_pointsMap_of_isPullback B S hS
    (IsPullback.of_hasPullback a (pullback.fst k f))
    ((presheafSurjective_iff_isSurjective_yoneda B S hS Z hZ U a).mp hasurj)

/-- A jointly surjective family of morphisms of schemes is jointly surjective on the points of the
associated algebraic spaces. -/
theorem exists_pointsMap_yonedaMap_eq_of_jointly_surjective {I : Type w}
    {T : BigFppfOver B S hS} {U : I → BigFppfOver B S hS} (g : ∀ i, U i ⟶ T)
    (hg : ∀ x : (BigFppfOver.toScheme B S hS).obj T,
      ∃ i, ∃ y, (BigFppfOver.toScheme B S hS).map (g i) y = x)
    (x : points B S hS (yoneda.obj T)) :
    ∃ i, ∃ y : points B S hS (yoneda.obj (U i)),
      pointsMap B S hS (yoneda.obj (U i)) (yoneda.map (g i)) y = x := by
  obtain ⟨i, y, hy⟩ := hg (pointsToScheme B S hS T x)
  exact ⟨i, (pointsEquivScheme B S hS (U i)).symm y,
    injective_pointsToScheme B S hS T (by
      rw [pointsToScheme_pointsMap_yoneda]
      exact congrArg ((BigFppfOver.toScheme B S hS).map (g i))
        ((pointsEquivScheme B S hS (U i)).apply_symm_apply y) |>.trans hy)⟩

/-- Let `f : F ⟶ G` and `h : H ⟶ G` be morphisms, and let `u : U ⟶ H` be a morphism from an affine
scheme such that `u ≫ h` factors through `g : G' ⟶ G`. If the base change of `f` along `g` is
quasi-compact, then `U ×[H] (H ×[G] F)` is a quasi-compact algebraic space. -/
private theorem isQuasiCompactSpace_pullback_of_comp_eq {F G G' H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : F ⟶ G) {g : G' ⟶ G} {h : H ⟶ G} {U : BigFppfOver B S hS} {u : yoneda.obj U ⟶ H}
    {a : yoneda.obj U ⟶ G'} (ha : a ≫ g = u ≫ h) (hf : IsQuasiCompact B S hS (pullback.snd f g))
    (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U)) :
    IsQuasiCompactSpace B S hS (pullback u (pullback.fst h f)) :=
  isQuasiCompactSpace_of_iso B S hS
    (pullbackSymmetry a (pullback.snd f g) ≪≫ pullbackLeftPullbackSndIso f g a ≪≫
      pullbackSymmetry f (a ≫ g) ≪≫ pullback.congrHom ha rfl ≪≫
      (pullbackRightPullbackFstIso h f u).symm)
    (hf (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)
      (isQuasiCompactSpace_yoneda_of_isAffine B S hS U hU) a)

/-- **Stacks 041L.** Being quasi-compact is local on the base for the fpqc topology on the
algebraic spaces over `S`. See also [SGA, 4 IV 8.5.5]. -/
@[stacks 041L]
instance quasiCompact_isLocalAtTarget_fpqc :
    (quasiCompactProperty B S hS).IsLocalAtTarget
      (Topology.precoverage.{u, v} .fpqc B S hS) := by
  have : (quasiCompactProperty B S hS).IsStableUnderBaseChange :=
    isQuasiCompact_isStableUnderBaseChange B S hS
  refine MorphismProperty.IsLocalAtTarget.mk_of_iff (P := quasiCompactProperty B S hS) ?_
  rintro X Y f _ ⟨I, Yi, gi, rfl, hcover⟩
  refine ⟨fun hf _ g _ _ ↦ (quasiCompactProperty B S hS).pullback_snd f g hf, fun hlocal ↦ ?_⟩
  refine isQuasiCompact_of_isQuasiCompactSpace_pullback_affine B S hS X.property Y.property
    f.hom fun T hT h ↦ ?_
  obtain ⟨U, _, hU, hfactor⟩ := hcover.2.2.2 ⟨T, hT⟩ h
  let uj (j : U.I₀) := (BigAffineFppf.inclusion B S hS).map (U.f j)
  have hTalg := isAlgebraicSpace_yoneda B S hS T
  have hQ := isAlgebraicSpace_pullback B S hS h f.hom hTalg X.property Y.property
  have hschemes (x : (BigFppfOver.toScheme B S hS).obj T) :
      ∃ j y, (BigFppfOver.toScheme B S hS).map (uj j) y = x := by
    rw [PreZeroHypercover.presieve₀, Presieve.map_ofArrows] at hU
    exact ((Scheme.ofArrows_mem_precoverage_iff _).1 hU.2).1 x
  refine isQuasiCompactSpace_of_finite_jointly_surjective B S hS
    (fun j ↦ isAlgebraicSpace_pullback B S hS (yoneda.map (uj j)) (pullback.fst h f.hom)
      (isAlgebraicSpace_yoneda B S hS _) hQ hTalg)
    hQ (fun j ↦ pullback.snd (yoneda.map (uj j)) (pullback.fst h f.hom)) ?_ fun j ↦ ?_
  · refine (isJointlySurjective_iff B S hS _ _).2 fun z ↦ ?_
    obtain ⟨j, y, hy⟩ := exists_pointsMap_yonedaMap_eq_of_jointly_surjective B S hS uj hschemes
      (pointsMap B S hS (pullback h f.hom) (pullback.fst h f.hom) z)
    obtain ⟨w, -, hw⟩ := exists_points_of_isPullback B S hS
      (IsPullback.of_hasPullback (yoneda.map (uj j)) (pullback.fst h f.hom)) y z hy
    exact ⟨j, w, hw⟩
  · obtain ⟨i, a, ha⟩ := hfactor j
    exact isQuasiCompactSpace_pullback_of_comp_eq B S hS f.hom ha
      ((quasiCompactMorphismProperty_pullback_snd_iff B S hS f (gi i)).1 (hlocal (gi i) (.mk i)))
      (U.X j).property

/-- Being quasi-compact is local on the base for the fppf topology on the algebraic spaces over
`S`. See also [SGA, 4 IV 8.5.5]. -/
instance isQuasiCompact_isLocalAtTarget_fppf :
    (quasiCompactProperty B S hS).IsLocalAtTarget
      (Topology.precoverage.{u, v} .fppf B S hS) :=
  .of_le (fppfPrecoverage_le_fpqcPrecoverage B S hS)

end AlgebraicGeometry.Space

end
