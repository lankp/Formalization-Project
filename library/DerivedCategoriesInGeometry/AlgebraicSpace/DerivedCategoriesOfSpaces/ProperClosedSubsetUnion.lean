/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Properness/ProperClosedSubsetUnion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.ClosedImmersionEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Size.BigFppfSite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.ClosedImmersionLocalCriterion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.ImmersionEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DiagonalProper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperClosedSubset
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspaceDescent
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import SchemeTheory.Divisors.QuasicoherentExtension.Basic
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.Schemes.FactorizationCriterion

/-!
# Finite unions of closed subsets proper over the base

Let `f : X ⟶ Y` be a morphism of algebraic spaces over `S`, locally of finite type.  A finite union
of closed subsets of `|X|` that are proper over `Y` is proper over `Y`.

## Main results

* `AlgebraicGeometry.Space.isProperOver_iUnion`

## References

* [Stacks Project, Tag 0CZH](https://stacks.math.columbia.edu/tag/0CZH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Comparison morphisms between fibre products -/

/-- In a cartesian square of presheaves on the big fppf site of `S`, a base change of a closed
immersion is a closed immersion. -/
private theorem isClosedImmersion_snd_of_isPullback
    {F G H P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : F ⟶ H} {g : G ⟶ H} {fst : P ⟶ F} {snd : P ⟶ G}
    (sq : IsPullback fst snd f g) (hf : IsClosedImmersion B S hS f) :
    IsClosedImmersion B S hS snd :=
  (MorphismProperty.relative_isStableUnderBaseChange
    (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))).of_isPullback sq hf

/-- A morphism `e : A' ⟶ A` over `Y` gives a morphism `W ×_Y A' ⟶ W ×_Y A` that respects the
projections and is the base change of `e`. -/
private theorem exists_pullback_comparison
    {W Y A A' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (g : W ⟶ Y) (f : A ⟶ Y) (e : A' ⟶ A) :
    ∃ r : pullback g (e ≫ f) ⟶ pullback g f,
      r ≫ pullback.fst g f = pullback.fst g (e ≫ f) ∧
        r ≫ pullback.snd g f = pullback.snd g (e ≫ f) ≫ e ∧
          IsPullback r (pullback.snd g (e ≫ f)) (pullback.snd g f) e := by
  refine ⟨pullback.lift (pullback.fst g (e ≫ f)) (pullback.snd g (e ≫ f) ≫ e)
    (by rw [Category.assoc]; exact pullback.condition), pullback.lift_fst _ _ _,
    pullback.lift_snd _ _ _, ?_⟩
  apply IsPullback.of_right (p := pullback.lift_snd _ _ _)
    (t := IsPullback.of_hasPullback g f)
  simpa only [Category.assoc, pullback.lift_fst] using IsPullback.of_hasPullback g (e ≫ f)

/-- A morphism `e : A' ⟶ A` over `Y` gives a morphism `A' ×_Y W ⟶ A ×_Y W` that respects the
projections and is the base change of `e`. -/
private theorem exists_pullback_comparison'
    {W Y A A' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (g : W ⟶ Y) (f : A ⟶ Y) (e : A' ⟶ A) :
    ∃ r : pullback (e ≫ f) g ⟶ pullback f g,
      r ≫ pullback.fst f g = pullback.fst (e ≫ f) g ≫ e ∧
        r ≫ pullback.snd f g = pullback.snd (e ≫ f) g ∧
          IsPullback (pullback.fst (e ≫ f) g) r e (pullback.fst f g) := by
  refine ⟨pullback.lift (pullback.fst (e ≫ f) g ≫ e) (pullback.snd (e ≫ f) g)
    (by rw [Category.assoc]; exact pullback.condition), pullback.lift_fst _ _ _,
    pullback.lift_snd _ _ _, ?_⟩
  apply IsPullback.flip
  apply IsPullback.of_right (p := pullback.lift_fst _ _ _)
    (t := (IsPullback.of_hasPullback f g).flip)
  simpa only [Category.assoc, pullback.lift_snd] using
    (IsPullback.of_hasPullback (e ≫ f) g).flip

/-! ### Properness from a finite jointly surjective family -/

/-- If the morphisms `e i : A i ⟶ A` are jointly surjective on points, then so are the morphisms
`W ×_Y A i ⟶ W ×_Y A`. -/
private theorem iUnion_range_pointsMap_eq_univ_of_jointlySurjective
    {A Y W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hA : IsAlgebraicSpace B S hS A) (hY : IsAlgebraicSpace B S hS Y)
    (hW : IsAlgebraicSpace B S hS W)
    {ι : Type v} (Ai : ι → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hAi : ∀ i, IsAlgebraicSpace B S hS (Ai i)) (e : ∀ i, Ai i ⟶ A)
    (hcover : ∀ z : points B S hS A, ∃ i x, pointsMap B S hS (Ai i) (e i) x = z)
    (f : A ⟶ Y) (g : W ⟶ Y)
    (r : ∀ i, pullback g (e i ≫ f) ⟶ pullback g f)
    (hr : ∀ i, IsPullback (r i) (pullback.snd g (e i ≫ f)) (pullback.snd g f) (e i)) :
    ⋃ i, Set.range (pointsMap B S hS (pullback g (e i ≫ f)) (r i)) = Set.univ := by
  refine Set.eq_univ_of_forall fun p ↦ ?_
  obtain ⟨i, zi, hzi⟩ := hcover (pointsMap B S hS (pullback g f) (pullback.snd g f) p)
  have hPalg : IsAlgebraicSpace B S hS (pullback g f) :=
    isAlgebraicSpace_pullback B S hS g f hW hA hY
  have hPialg : IsAlgebraicSpace B S hS (pullback g (e i ≫ f)) :=
    isAlgebraicSpace_pullback B S hS g (e i ≫ f) hW (hAi i) hY
  have hsq : IsPullback
      (ObjectProperty.homMk (r i) :
        (⟨pullback g (e i ≫ f), hPialg⟩ : AlgebraicSpaces B S hS) ⟶ ⟨pullback g f, hPalg⟩)
      (ObjectProperty.homMk (pullback.snd g (e i ≫ f)) :
        (⟨pullback g (e i ≫ f), hPialg⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Ai i, hAi i⟩)
      (ObjectProperty.homMk (pullback.snd g f) :
        (⟨pullback g f, hPalg⟩ : AlgebraicSpaces B S hS) ⟶ ⟨A, hA⟩)
      (ObjectProperty.homMk (e i) :
        (⟨Ai i, hAi i⟩ : AlgebraicSpaces B S hS) ⟶ ⟨A, hA⟩) :=
    IsPullback.of_map_of_faithful (ObjectProperty.ι _) (hr i)
  obtain ⟨p', hp', -⟩ := exists_point_of_isPullback B S hS hsq p zi hzi.symm
  exact Set.mem_iUnion.mpr ⟨i, p', hp'⟩

/-- Let finitely many morphisms `e i : A i ⟶ A` be jointly surjective on points.  If each `A i ⟶ Y`
is quasi-compact, then so is `A ⟶ Y`. -/
private theorem isQuasiCompact_of_finite_cover
    {A Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hA : IsAlgebraicSpace B S hS A) (hY : IsAlgebraicSpace B S hS Y)
    {ι : Type v} [Finite ι] (Ai : ι → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hAi : ∀ i, IsAlgebraicSpace B S hS (Ai i)) (e : ∀ i, Ai i ⟶ A)
    (hcover : ∀ z : points B S hS A, ∃ i x, pointsMap B S hS (Ai i) (e i) x = z)
    (f : A ⟶ Y) (hqc : ∀ i, IsQuasiCompact B S hS (e i ≫ f)) :
    IsQuasiCompact B S hS f := by
  intro W hW hWqc g
  choose r _hrfst _hrsnd hrsq using fun i ↦ exists_pullback_comparison B S hS g f (e i)
  refine (isQuasiCompactSpace_iff_compactSpace_points B S hS (pullback g f)
    (isAlgebraicSpace_pullback B S hS g f hW hA hY)).mpr (isCompact_univ_iff.mp ?_)
  rw [← iUnion_range_pointsMap_eq_univ_of_jointlySurjective B S hS hA hY hW Ai hAi e hcover
    f g r hrsq]
  refine isCompact_iUnion fun i ↦ ?_
  have : CompactSpace (points B S hS (pullback g (e i ≫ f))) :=
    (isQuasiCompactSpace_iff_compactSpace_points B S hS (pullback g (e i ≫ f))
      (isAlgebraicSpace_pullback B S hS g (e i ≫ f) hW (hAi i) hY)).mp (hqc i W hW hWqc g)
  exact isCompact_range (continuous_pointsMap B S hS (r i))

/-- Let finitely many morphisms `e i : A i ⟶ A` be jointly surjective on points.  If each `A i ⟶ Y`
is universally closed, then so is `A ⟶ Y`. -/
private theorem universallyClosed_of_finite_cover
    {A Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hA : IsAlgebraicSpace B S hS A) (hY : IsAlgebraicSpace B S hS Y)
    {ι : Type v} [Finite ι] (Ai : ι → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hAi : ∀ i, IsAlgebraicSpace B S hS (Ai i)) (e : ∀ i, Ai i ⟶ A)
    (hcover : ∀ z : points B S hS A, ∃ i x, pointsMap B S hS (Ai i) (e i) x = z)
    (f : A ⟶ Y) (hclosed : ∀ i, UniversallyClosed B S hS (e i ≫ f)) :
    UniversallyClosed B S hS f := by
  intro W hW g C hC
  choose r hrfst _hrsnd hrsq using fun i ↦ exists_pullback_comparison B S hS g f (e i)
  have hcov := iUnion_range_pointsMap_eq_univ_of_jointlySurjective B S hS hA hY hW Ai hAi e
    hcover f g r hrsq
  have himage : pointsMap B S hS (pullback g f) (pullback.fst g f) '' C =
      ⋃ i, pointsMap B S hS (pullback g (e i ≫ f)) (pullback.fst g (e i ≫ f)) ''
        (pointsMap B S hS (pullback g (e i ≫ f)) (r i) ⁻¹' C) := by
    have hfst : ∀ i, pointsMap B S hS (pullback g (e i ≫ f)) (pullback.fst g (e i ≫ f)) =
        pointsMap B S hS (pullback g f) (pullback.fst g f) ∘
          pointsMap B S hS (pullback g (e i ≫ f)) (r i) := fun i ↦ by
      rw [← hrfst i, pointsMap_comp]
    simp_rw [hfst, Set.image_comp, Set.image_preimage_eq_inter_range]
    rw [← Set.image_iUnion, ← Set.inter_iUnion, hcov, Set.inter_univ]
  rw [himage]
  exact isClosed_iUnion_of_finite fun i ↦
    hclosed i W hW g _ (hC.preimage (continuous_pointsMap B S hS (r i)))

/-! ### Finite unions -/

/-- Let `e : A' ⟶ A` be a closed immersion and `f : A ⟶ Y` a morphism such that `e ≫ f` is
separated. Then `A' ⟶ A ×_Y A` is a closed immersion. -/
private theorem isClosedImmersion_comp_diagonal {A A' Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (e : A' ⟶ A) (f : A ⟶ Y) (he : IsClosedImmersion B S hS e) (hf : IsSeparated B S hS (e ≫ f)) :
    IsClosedImmersion B S hS (e ≫ pullback.diagonal f) := by
  obtain ⟨m₂, hm₂fst, hm₂snd, hm₂sq⟩ := exists_pullback_comparison B S hS f f e
  obtain ⟨m₁, hm₁fst, hm₁snd, hm₁sq⟩ := exists_pullback_comparison' B S hS (e ≫ f) f e
  have heq : pullback.diagonal (e ≫ f) ≫ m₁ ≫ m₂ = e ≫ pullback.diagonal f := by
    apply pullback.hom_ext <;> simp [hm₁fst, hm₂fst, hm₂snd, reassoc_of% hm₁snd]
  rw [← heq]
  exact isClosedImmersion_comp B S hS _ _ hf (isClosedImmersion_comp B S hS m₁ m₂
    (isClosedImmersion_snd_of_isPullback B S hS hm₁sq he)
    (isClosedImmersion_snd_of_isPullback B S hS hm₂sq.flip he))

/-- Let `eᵢ : Aᵢ ⟶ A` be finitely many closed immersions of algebraic spaces that are jointly
surjective on points, and let `f : A ⟶ Y` be locally of finite type.  If all `eᵢ ≫ f` are proper,
then `f` is proper. -/
private theorem isProper_of_finite_cover {A Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hA : IsAlgebraicSpace B S hS A) (hY : IsAlgebraicSpace B S hS Y)
    {ι : Type v} [Finite ι] (Ai : ι → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hAi : ∀ i, IsAlgebraicSpace B S hS (Ai i)) (e : ∀ i, Ai i ⟶ A)
    (he : ∀ i, IsClosedImmersion B S hS (e i))
    (hcover : ∀ z : points B S hS A, ∃ i x, pointsMap B S hS (Ai i) (e i) x = z)
    (f : A ⟶ Y) (hf : IsLocallyOfFiniteType B S hS f) (hp : ∀ i, IsProper B S hS (e i ≫ f)) :
    IsProper B S hS f := by
  have hD : IsAlgebraicSpace B S hS (pullback f f) :=
    isAlgebraicSpace_pullback B S hS f f hA hA hY
  refine ⟨isSeparated_of_diagonal_charts B S hS f
      (presheaf_locallyOfFiniteType_pullbackDiagonal B S hS f hA)
      ((presheaf_universallyClosed_iff B S hS
          (relativelyRepresentable_pullbackDiagonal B S hS f hA)).2
        (universallyClosed_of_finite_cover B S hS hA hD Ai hAi e hcover (pullback.diagonal f)
          fun i ↦ universallyClosed_of_isClosedImmersion B S hS (hAi i) hD _
            (isClosedImmersion_comp_diagonal B S hS (e i) f (he i) (hp i).1))),
    ⟨hf, isQuasiCompact_of_finite_cover B S hS hA hY Ai hAi e hcover f fun i ↦ (hp i).2.1.2⟩,
    universallyClosed_of_finite_cover B S hS hA hY Ai hAi e hcover f fun i ↦ (hp i).2.2⟩

/-- For closed subsets `T' ⊆ T` of the points of `X`, the reduced closed subspace on `T'` maps to
that on `T` by a closed immersion over `X`. -/
private theorem exists_isClosedImmersion_reducedClosedSubspace
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {T' T : Set (points B S hS X)} (hT' : IsClosed T') (hT : IsClosed T) (h : T' ⊆ T) :
    ∃ w : (reducedClosedSubspace B S hS X hX T' hT').toFunctor ⟶
        (reducedClosedSubspace B S hS X hX T hT).toFunctor,
      IsClosedImmersion B S hS w ∧
        w ≫ (reducedClosedSubspace B S hS X hX T hT).ι =
          (reducedClosedSubspace B S hS X hX T' hT').ι := by
  have hZ' := isClosedSubspace_reducedClosedSubspace B S hS X hX T' hT'
  obtain ⟨w, hw⟩ := (exists_lift_reducedClosedSubspace_iff_pointsMap_range_subset B S hS X hX
    T hT hZ'.1 (hasEtaleLocalProperty_isReduced_reducedClosedSubspace B S hS X hX T' hT')
    (reducedClosedSubspace B S hS X hX T' hT').ι).2
      ((range_pointsMap_ι_reducedClosedSubspace B S hS X hX T' hT').trans_subset h)
  exact ⟨w, isClosedImmersion_of_comp_of_isSeparated B S hS w _ (by rw [hw]; exact hZ'.2)
    (isSeparated_of_isClosedImmersion B S hS _
      (isClosedSubspace_reducedClosedSubspace B S hS X hX T hT).2), hw⟩

/-- A finite union of closed subsets of the points of `X`, each proper over `Y`, is proper over
`Y`. -/
@[stacks 0CZH]
theorem isProperOver_iUnion {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (f : X ⟶ Y) (hf : IsLocallyOfFiniteType B S hS f)
    {ι : Type v} [Finite ι] (T : ι → Set (points B S hS X))
    (hT : ∀ i, IsClosed (T i))
    (hproper : ∀ i, IsProperOver B S hS hX hY f hf (T i) (hT i)) :
    IsProperOver B S hS hX hY f hf (⋃ i, T i) (isClosed_iUnion_of_finite hT) := by
  have hU : IsClosed (⋃ i, T i) := isClosed_iUnion_of_finite hT
  let Z : Subfunctor X := reducedClosedSubspace B S hS X hX (⋃ i, T i) hU
  let Zi : ι → Subfunctor X := fun i ↦ reducedClosedSubspace B S hS X hX (T i) (hT i)
  have hZAlg : IsAlgebraicSpace B S hS Z.toFunctor :=
    (isClosedSubspace_reducedClosedSubspace B S hS X hX (⋃ i, T i) hU).1
  choose u huCI hu using fun i ↦ exists_isClosedImmersion_reducedClosedSubspace B S hS hX (hT i) hU
    (Set.subset_iUnion T i)
  have hcover : ∀ z : points B S hS Z.toFunctor, ∃ i zi,
      pointsMap B S hS (Zi i).toFunctor (u i) zi = z := by
    intro z
    obtain ⟨i, hzT⟩ := Set.mem_iUnion.mp
      ((range_pointsMap_ι_reducedClosedSubspace B S hS X hX (⋃ i, T i) hU).subset ⟨z, rfl⟩)
    obtain ⟨zi, hzi⟩ :=
      (range_pointsMap_ι_reducedClosedSubspace B S hS X hX (T i) (hT i)).superset hzT
    refine ⟨i, zi, pointsMap_injective_of_mono B S hS Z.ι ?_⟩
    rw [← pointsMap_comp_apply, hu i]
    exact hzi
  refine isProper_of_finite_cover B S hS hZAlg hY (fun i ↦ (Zi i).toFunctor)
    (fun i ↦ (isClosedSubspace_reducedClosedSubspace B S hS X hX (T i) (hT i)).1) u huCI hcover
    (Z.ι ≫ f) (isLocallyOfFiniteType_comp B S hS hZAlg hX hY Z.ι f
      (isLocallyOfFiniteType_ι_reducedClosedSubspace B S hS X hX (⋃ i, T i) hU) hf) fun i ↦ ?_
  rw [← Category.assoc, hu i]
  exact hproper i

end AlgebraicGeometry.Space
