/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformOverAdmissibleOpen.lean,
OpenImmersionAfterAdmissibleBlowup.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupCompositeCentre
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeIdealOfQuasiCompactOpen
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FlatteningMorphism
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.OpenImmersionDenseOpen
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.BlowupPropernessAndStrictTransformImageUnconditional

/-!
# Open immersions after a blowup

Let `f : X ⟶ A` be a separated morphism of algebraic spaces that is an isomorphism over an open
subspace `U` of `A`. There is a blowup of `A` in a closed subspace that does not meet `U` such that
the strict transform of `X` is an open subspace.

## Main results

* `isIso_pullbackSnd_strictTransformSpaceToBlowUp`: the strict transform of `X` is an isomorphism
  over the inverse image of `U`.
* `isSchemeTheoreticallyDense_preimage_of_isBlowupAlong_of_isSchemeTheoreticallyDense`: the inverse
  image of a scheme-theoretically dense open subspace in a blowup is scheme-theoretically dense.
* `exists_isBlowupAlong_isOpenImmersion_strictTransformSpaceToBlowUp`: the strict transform is an
  open immersion for some blowup if `A` is quasi-compact and quasi-separated, `U` quasi-compact and
  `f` of finite type.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 087F
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section StrictTransform

variable {A X A' : AlgebraicSpaces B S hS} (f : X ⟶ A) (b : A' ⟶ A)

/-- The strict transform of a separated morphism is separated. -/
theorem isSeparated_strictTransformSpaceToBlowUp (E : Subfunctor A'.1)
    (hf : IsSeparated B S hS f.hom) :
    IsSeparated B S hS (strictTransformSpaceToBlowUp B S hS f b E).hom :=
  isSeparated_comp B S hS _ _
    (isSeparated_of_isClosedImmersion B S hS _ (strictTransform B S hS f b E).2.2)
    (isSeparated_pullback B S hS _ b.hom hf)

/-- The strict transform of a morphism of finite type is of finite type. -/
private theorem isFiniteType_strictTransformSpaceToBlowUp (E : Subfunctor A'.1)
    (hf : IsFiniteType B S hS f.hom) :
    IsFiniteType B S hS (strictTransformSpaceToBlowUp B S hS f b E).hom :=
  isFiniteType_comp' B S hS _ _ (strictTransformPullback B S hS f b).2 A'.2
    (isFiniteType_of_isClosedImmersion B S hS _ (strictTransform B S hS f b E).2.2)
    ((isFiniteType_isStableUnderBaseChange B S hS).of_isPullback
      (AlgebraicSpaces.isPullback_fiberProduct B S hS f b) hf)

/-! ### The strict transform over the open subspace -/

/-- An open subspace that does not meet a closed subspace `Z` is contained in the complement of
`Z`. -/
theorem le_openComplementOfClosedSubspace (Z : ClosedSubspaces B S hS A.1)
    (U : OpenSubspaces B S hS A.1)
    (hUZ : Disjoint (subspacePointSet B S hS A.1 U.1) (subspacePointSet B S hS A.1 Z.1)) :
    U.1 ≤ (openComplementOfClosedSubspace B S hS A Z).1 := by
  refine (openSubspacesOrderIso B S hS A.1 A.2).le_iff_le.1 (?_ :
    subspacePointSet B S hS A.1 U.1 ⊆
      subspacePointSet B S hS A.1 (openComplementOfClosedSubspace B S hS A Z).1)
  rw [subspacePointSet_openComplement]
  exact hUZ.subset_compl_right

/-- The part of `X ×_A A'` over the inverse image of an open subspace that does not meet the centre
of the blowup is contained in the strict transform. -/
private theorem range_pullbackFst_preimage_le_strictTransform (Z : ClosedSubspaces B S hS A.1)
    (hb : IsBlowupAlong B S hS Z b) (U : OpenSubspaces B S hS A.1)
    (hUZ : Disjoint (subspacePointSet B S hS A.1 U.1) (subspacePointSet B S hS A.1 Z.1)) :
    Subfunctor.range (pullback.fst (strictTransformPullbackToBlowUp B S hS f b).hom
        (U.1.preimage b.hom).ι) ≤
      (strictTransform B S hS f b (Z.1.preimage b.hom)).1 := by
  refine le_trans ?_ (preimage_openComplement_le_strictTransform_of_isBlowupAlong B S hS f b Z hb)
  rintro T _ ⟨y, rfl⟩
  have hw : (strictTransformPullbackToSource B S hS f b).hom ≫ f.hom =
      (strictTransformPullbackToBlowUp B S hS f b).hom ≫ b.hom :=
    congrArg InducedCategory.Hom.hom (AlgebraicSpaces.isPullback_fiberProduct B S hS f b).w
  have h : pullback.fst (strictTransformPullbackToBlowUp B S hS f b).hom (U.1.preimage b.hom).ι ≫
      (strictTransformPullbackToSource B S hS f b).hom ≫ f.hom =
        (pullback.snd _ _ ≫ U.1.fromPreimage b.hom) ≫ U.1.ι := by
    rw [hw, pullback.condition_assoc, Category.assoc, Subfunctor.fromPreimage_ι]
  refine le_openComplementOfClosedSubspace Z U hUZ T
    (?_ : (_ ≫ _ ≫ f.hom).app T y ∈ U.1.obj T)
  rw [h]
  exact ((pullback.snd _ _ ≫ U.1.fromPreimage b.hom).app T y).2

/-- If `X` is an isomorphism over `U`, then `X ×_A A'` is an isomorphism over the inverse image
of `U`. -/
private theorem isIso_pullbackSnd_strictTransformPullbackToBlowUp (U : OpenSubspaces B S hS A.1)
    (hf : IsIso (pullback.snd f.hom U.1.ι)) :
    IsIso (pullback.snd (strictTransformPullbackToBlowUp B S hS f b).hom
      (U.1.preimage b.hom).ι) := by
  have sq := (IsPullback.of_hasPullback (pullback.snd f.hom b.hom)
    (U.1.preimage b.hom).ι).paste_horiz (IsPullback.of_hasPullback f.hom b.hom)
  rw [← (Subfunctor.isPullback_preimage b.hom U.1).w] at sq
  have hw := sq.w.trans (Category.assoc _ _ _).symm
  exact (IsPullback.of_right (by rwa [pullback.lift_fst]) (pullback.lift_snd _ _ hw)
    (IsPullback.of_hasPullback f.hom U.1.ι)).isIso_snd_of_isIso

/-- Let `b : A' ⟶ A` be the blowup in a closed subspace that does not meet the open subspace `U`. If
`X` is an isomorphism over `U`, then its strict transform is an isomorphism over the inverse image
of `U`. -/
theorem isIso_pullbackSnd_strictTransformSpaceToBlowUp (Z : ClosedSubspaces B S hS A.1)
    (hb : IsBlowupAlong B S hS Z b) (U : OpenSubspaces B S hS A.1)
    (hUZ : Disjoint (subspacePointSet B S hS A.1 U.1) (subspacePointSet B S hS A.1 Z.1))
    (hf : IsIso (pullback.snd f.hom U.1.ι)) :
    IsIso (pullback.snd (strictTransformSpaceToBlowUp B S hS f b (Z.1.preimage b.hom)).hom
      (U.1.preimage b.hom).ι) := by
  set j := (U.1.preimage b.hom).ι
  set p := (strictTransformPullbackToBlowUp B S hS f b).hom
  set i := (strictTransform B S hS f b (Z.1.preimage b.hom)).1.ι
  have hp : IsIso (pullback.snd p j) :=
    isIso_pullbackSnd_strictTransformPullbackToBlowUp f b U hf
  obtain ⟨h, hh⟩ : ∃ h, h ≫ i = pullback.fst p j :=
    ⟨_, Subfunctor.lift_ι _ (range_pullbackFst_preimage_le_strictTransform f b Z hb U hUZ)⟩
  change IsIso (pullback.snd (i ≫ p) j)
  have hs : (inv (pullback.snd p j) ≫ h) ≫ i ≫ p = 𝟙 _ ≫ j := by
    rw [Category.assoc, reassoc_of% hh, pullback.condition, IsIso.inv_hom_id_assoc,
      Category.id_comp]
  have hm : pullback.snd (i ≫ p) j ≫ inv (pullback.snd p j) =
      pullback.lift (pullback.fst (i ≫ p) j ≫ i) (pullback.snd (i ≫ p) j)
        (by rw [Category.assoc, pullback.condition]) := by
    rw [IsIso.comp_inv_eq, pullback.lift_snd]
  refine ⟨pullback.lift _ _ hs, pullback.hom_ext ?_ ?_, pullback.lift_snd _ _ hs⟩
  · rw [Category.assoc, pullback.lift_fst, Category.id_comp, reassoc_of% hm, ← cancel_mono i,
      Category.assoc, hh, pullback.lift_fst]
  · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]

/-! ### Scheme-theoretic density -/

/-- The restriction of an étale morphism over an open subspace is étale. -/
theorem isEtale_fromPreimage_of_isOpenSubspace {V Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hV : IsAlgebraicSpace B S hS V) (hY : IsAlgebraicSpace B S hS Y) (φ : V ⟶ Y)
    (hφ : IsEtale B S hS φ) (C : Subfunctor Y) (hC : IsOpenSubspace B S hS C) :
    IsEtale B S hS (C.fromPreimage φ) :=
  isEtale_of_isPullback_of_isAlgebraicSpace B S hS (Subfunctor.isPullback_preimage φ C)
    (isOpenSubspace_preimage B S hS φ C hY hV hC).1 hC.1 hV hY hφ

/-- Let `W` be an open subspace of `V` with scheme-theoretic closure `V` and `Y` a subfunctor of
`V`. If the scheme-theoretic closure of `Y ∩ W` in `W` is `W`, then that of `Y` is `V`. -/
private theorem schemeTheoreticClosure_eq_top_of_preimage_open
    {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hV : IsAlgebraicSpace B S hS V) (W : Subfunctor V)
    (hW : IsOpenSubspace B S hS W) (hWd : schemeTheoreticClosure B S hS W = ⊤) (Y : Subfunctor V)
    (hY : schemeTheoreticClosure B S hS (Y.preimage W.ι) = ⊤) :
    schemeTheoreticClosure B S hS Y = ⊤ := by
  have hle : schemeTheoreticClosure B S hS (Y.preimage W.ι) ≤ _ :=
    schemeTheoreticImageSubfunctor_le_preimage B S hS hW.1 hV
      (Subfunctor.isPullback_preimage W.ι Y).w.symm
  rw [hY] at hle
  refine top_unique (hWd ▸ schemeTheoreticImageSubfunctor_le B S hS W.ι
    (isClosedSubspace_schemeTheoreticImageSubfunctor B S hS Y.ι hV) ?_)
  rintro T _ ⟨w, rfl⟩
  exact hle T (Set.mem_univ w)

/-- The inverse image of a scheme-theoretically dense subfunctor in a blowup is scheme-theoretically
dense. -/
theorem isSchemeTheoreticallyDense_preimage_of_isBlowupAlong_of_isSchemeTheoreticallyDense
    (Z : ClosedSubspaces B S hS A.1) (hb : IsBlowupAlong B S hS Z b) (U : Subfunctor A.1)
    (hU : IsSchemeTheoreticallyDense B S hS U) :
    IsSchemeTheoreticallyDense B S hS (U.preimage b.hom) := by
  set W := openComplementOfClosedSubspace B S hS A Z
  have hCd : IsSchemeTheoreticallyDense B S hS (W.1.preimage b.hom) :=
    isSchemeTheoreticallyDense_preimage_of_isBlowupAlong W Z hb
      (by rw [subspacePointSet_openComplement, compl_compl])
  have hCo : IsOpenSubspace B S hS (W.1.preimage b.hom) :=
    isOpenSubspace_preimage B S hS b.hom W.1 A.2 A'.2 W.2
  have hCe : IsEtale B S hS ((W.1.preimage b.hom).ι ≫ b.hom) := by
    have := isIso_fromPreimage_openComplement hb
    rw [← (Subfunctor.isPullback_preimage b.hom W.1).w]
    exact isEtale_comp B S hS (isEtale_of_isIso B S hS _) (isEtale_ι_of_isOpenSubspace W.2)
  intro V hV φ hφ
  set C := W.1.preimage b.hom
  have hVC := isOpenSubspace_preimage B S hS φ C A'.2 hV hCo
  refine schemeTheoreticClosure_eq_top_of_preimage_open hV (C.preimage φ) hVC (hCd hV φ hφ) _ ?_
  have hψ : IsEtale B S hS ((C.preimage φ).ι ≫ φ ≫ b.hom) := by
    rw [← Category.assoc, ← (Subfunctor.isPullback_preimage φ C).w, Category.assoc]
    exact isEtale_comp B S hS (isEtale_fromPreimage_of_isOpenSubspace hV A'.2 φ hφ C hCo) hCe
  have h := hU hVC.1 _ hψ
  rwa [Subfunctor.preimage_comp, Subfunctor.preimage_comp] at h

/-! ### Open immersions -/

variable {f b}

/-- Let `U` be a scheme-theoretically dense open subspace of `A` with quasi-compact inclusion that
does not meet the centre of the blowup `A'` and `X` separated over `A` and an isomorphism over `U`.
If the strict transform of `X` is flat and locally of finite type, then it is an open immersion. -/
private theorem isOpenImmersion_strictTransformSpaceToBlowUp {Z : ClosedSubspaces B S hS A.1}
    (hb : IsBlowupAlong B S hS Z b) {U : OpenSubspaces B S hS A.1}
    (hUZ : Disjoint (subspacePointSet B S hS A.1 U.1) (subspacePointSet B S hS A.1 Z.1))
    (hUqc : IsQuasiCompact B S hS U.1.ι) (hU : IsSchemeTheoreticallyDense B S hS U.1)
    (hf : IsSeparated B S hS f.hom) (hfU : IsIso (pullback.snd f.hom U.1.ι))
    (hflat : IsFlat B S hS (strictTransformSpaceToBlowUp B S hS f b (Z.1.preimage b.hom)).hom)
    (hft : IsLocallyOfFiniteType B S hS
      (strictTransformSpaceToBlowUp B S hS f b (Z.1.preimage b.hom)).hom) :
    IsOpenImmersion B S hS
      (strictTransformSpaceToBlowUp B S hS f b (Z.1.preimage b.hom)).hom :=
  isOpenImmersion_of_isIso_pullback_snd B S hS
    (strictTransformSpace B S hS f b (Z.1.preimage b.hom)).2 A'.2 _ (U.1.preimage b.hom)
    (isOpenSubspace_preimage B S hS b.hom U.1 A.2 A'.2 U.2)
    (isSeparated_strictTransformSpaceToBlowUp f b _ hf) hft hflat
    (isIso_pullbackSnd_strictTransformSpaceToBlowUp f b Z hb U hUZ hfU)
    (isQuasiCompact_of_isPullback B S hS (Subfunctor.isPullback_preimage b.hom U.1) hUqc)
    (isSchemeTheoreticallyDense_preimage_of_isBlowupAlong_of_isSchemeTheoreticallyDense b Z hb
      U.1 hU)

/-- Let `A''` be the blowup of `A'` in `Z'`, and the blowup of `A` in a composite centre `Y`.  If
the strict transform of the strict transform of `X` is an open immersion into `A''`, then so is the
strict transform of `X`. -/
private theorem isOpenImmersion_strictTransformSpaceToBlowUp_comp {A'' : AlgebraicSpaces B S hS}
    {c : A'' ⟶ A'} {Z Y : ClosedSubspaces B S hS A.1} {Z' : ClosedSubspaces B S hS A'.1}
    (hb : IsBlowupAlong B S hS Z b) (hc : IsBlowupAlong B S hS Z' c)
    (hY : IsCompositeCentre B S hS b Z Z' Y) (hcb : IsBlowupAlong B S hS Y (c ≫ b))
    (h : IsOpenImmersion B S hS (strictTransformSpaceToBlowUp B S hS
      (strictTransformSpaceToBlowUp B S hS f b (Z.1.preimage b.hom)) c (Z'.1.preimage c.hom)).hom) :
    IsOpenImmersion B S hS
      (strictTransformSpaceToBlowUp B S hS f (c ≫ b) (Y.1.preimage (c ≫ b).hom)).hom := by
  obtain ⟨k, j, -, hk, hj⟩ := exists_strictTransformSpace_comp_iso B S hS f b c Z Z' Y hb hc hY hcb
  have heq : strictTransformSpaceToBlowUp B S hS f (c ≫ b) (Y.1.preimage (c ≫ b).hom) =
      j.inv ≫ strictTransformSpaceToBlowUp B S hS
        (strictTransformSpaceToBlowUp B S hS f b (Z.1.preimage b.hom)) c (Z'.1.preimage c.hom) := by
    rw [Iso.eq_inv_comp]
    exact ((reassoc_of% hj) _).trans (congrArg (_ ≫ ·) hk)
  have : IsIso j.inv.hom := ⟨⟨j.hom.hom, by simp, by simp⟩⟩
  rw [heq]
  exact isOpenImmersion_comp B S hS _ _ (isOpenImmersion_of_isIso B S hS _) h

end StrictTransform

/-! ### Existence -/

variable {A X : AlgebraicSpaces B S hS}

/-- A quasi-compact open subspace of a quasi-compact and quasi-separated algebraic space is the
complement of a closed subspace of finite presentation. -/
private theorem exists_isFinitePresentation_subspacePointSet_eq_compl
    (hAqc : IsQuasiCompactSpace B S hS A.1)
    (hAqs : IsAbsolutelyQuasiSeparated B S hS A.1) (U : OpenSubspaces B S hS A.1)
    (hU : IsQuasiCompactSpace B S hS U.1.toFunctor) :
    ∃ Z : ClosedSubspaces B S hS A.1, IsFinitePresentation B S hS Z.1.ι ∧
      subspacePointSet B S hS A.1 Z.1 = (subspacePointSet B S hS A.1 U.1)ᶜ := by
  obtain ⟨I, ⟨hIqc, hIft⟩, hI⟩ :=
    hasFiniteTypeQuasicoherentIdealZeroLocus_of_isQuasiCompactSpace B S hS A hAqc hAqs U.2 hU
  obtain ⟨Z, rfl⟩ := exists_definingIdealSheaf_eq_of_isCartesianOnAffineCharts B S hS A I
    (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS A.1 A.2 _ hIqc)
  refine ⟨Z, (isFinitePresentation_iff_isFiniteTypeOnSite_kernelIdealSheaf B S hS
    (subspaceInclusion B S hS A Z) Z.2.2).2 ?_, ?_⟩
  · rwa [kernelIdealSheaf_eq_definingIdealSheaf]
  · rw [subspacePointSet, range_pointsMap_ι_eq_idealZeroLocus B S hS A Z, ← hI]

/-- Let `b : A' ⟶ A` be the blowup in a closed subspace whose complement is `U`, `c : A'' ⟶ A'` a
blowup in a closed subspace that does not meet the inverse image of `U`, both of finite
presentation, and `A` quasi-compact and quasi-separated.  Then `c ≫ b` is the blowup of `A` in a
composite centre of finite presentation that does not meet `U`. -/
private theorem exists_isCompositeCentre_disjoint {A' A'' : AlgebraicSpaces B S hS}
    (hAqc : IsQuasiCompactSpace B S hS A.1)
    (hAqs : IsAbsolutelyQuasiSeparated B S hS A.1) {U : OpenSubspaces B S hS A.1}
    {b : A' ⟶ A} {c : A'' ⟶ A'} {Z : ClosedSubspaces B S hS A.1} {Z' : ClosedSubspaces B S hS A'.1}
    (hb : IsBlowupAlong B S hS Z b) (hZfp : IsFinitePresentation B S hS Z.1.ι)
    (hUZ : Disjoint (subspacePointSet B S hS A.1 U.1) (subspacePointSet B S hS A.1 Z.1))
    (hc : IsBlowupAlong B S hS Z' c) (hZ'fp : IsFinitePresentation B S hS Z'.1.ι)
    (hUZ' : Disjoint (subspacePointSet B S hS A'.1 (U.1.preimage b.hom))
      (subspacePointSet B S hS A'.1 Z'.1)) :
    ∃ Y : ClosedSubspaces B S hS A.1, IsFinitePresentation B S hS Y.1.ι ∧
      Disjoint (subspacePointSet B S hS A.1 U.1) (subspacePointSet B S hS A.1 Y.1) ∧
        IsCompositeCentre B S hS b Z Z' Y ∧ IsBlowupAlong B S hS Y (c ≫ b) := by
  have : HasSheafify (BigFppfOver.topology B S hS) (Type u) := BigFppfOver.hasSheafify_type B S hS
  obtain ⟨Y, hYfp, hY, hYb⟩ := exists_isCompositeCentre_isBlowupAlong hb hZfp hc hZ'fp
    (hasSecondCentre hAqc hAqs hZfp hb)
  refine ⟨Y, hYfp, ?_, hY, hYb⟩
  have hYpts : subspacePointSet B S hS A.1 Y.1 = subspacePointSet B S hS A.1 Z.1 ∪
      pointsMap B S hS A'.1 b.hom '' subspacePointSet B S hS A'.1 Z'.1 := hY
  rw [subspacePointSet_preimage] at hUZ'
  rw [hYpts, Set.disjoint_union_right]
  exact ⟨hUZ, Set.disjoint_image_right.2 hUZ'⟩

/-- An algebraic space `A` that is quasi-compact and quasi-separated has, for every quasi-compact
open subspace `U`, a blowup `A'` in a closed subspace of finite presentation that does not meet `U`
in which the inverse image of `U` is quasi-compact and scheme-theoretically dense, with `A'`
quasi-compact and quasi-separated. -/
private theorem exists_isBlowupAlong_isSchemeTheoreticallyDense
    (hAqc : IsQuasiCompactSpace B S hS A.1) (hAqs : IsAbsolutelyQuasiSeparated B S hS A.1)
    (U : OpenSubspaces B S hS A.1) (hUqc : IsQuasiCompactSpace B S hS U.1.toFunctor) :
    ∃ (A' : AlgebraicSpaces B S hS) (b : A' ⟶ A) (Z : ClosedSubspaces B S hS A.1),
      IsFinitePresentation B S hS Z.1.ι ∧
        Disjoint (subspacePointSet B S hS A.1 U.1) (subspacePointSet B S hS A.1 Z.1) ∧
          IsBlowupAlong B S hS Z b ∧ IsSchemeTheoreticallyDense B S hS (U.1.preimage b.hom) ∧
            IsQuasiCompactSpace B S hS A'.1 ∧ IsAbsolutelyQuasiSeparated B S hS A'.1 ∧
              IsQuasiCompact B S hS (U.1.preimage b.hom).ι := by
  obtain ⟨Z, hZfp, hZU⟩ := exists_isFinitePresentation_subspacePointSet_eq_compl hAqc hAqs U hUqc
  obtain ⟨A', b, hb⟩ := exists_isBlowupAlong Z
  have hbp := isProper_of_isBlowupAlong_of_isFinitePresentation B S hS Z b hZfp hb
  exact ⟨A', b, Z, hZfp, hZU ▸ disjoint_compl_right, hb,
    isSchemeTheoreticallyDense_preimage_of_isBlowupAlong U Z hb hZU,
    isQuasiCompactSpace_source_of_isQuasiCompact B S hS A.2 hAqc hbp.isFiniteType.2,
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS A'.2 hAqs
      (isQuasiSeparated_of_isSeparated B S hS hbp.isSeparated),
    isQuasiCompact_of_isPullback B S hS (Subfunctor.isPullback_preimage b.hom U.1)
      ((isQuasiCompact_iff_isQuasiCompactSpace_openSubspace B S hS A hAqc hAqs U).2 hUqc)⟩

/-- Let `f : X ⟶ A` be a morphism of finite type and separated, with `A` quasi-compact and
quasi-separated, that is an isomorphism over a quasi-compact open subspace `U` of `A`.  There is a
blowup of `A` in a closed subspace of finite presentation that does not meet `U` such that the
inverse image of `U` is scheme-theoretically dense and the strict transform of `X` is an open
immersion. -/
@[stacks 087F]
theorem exists_isBlowupAlong_isOpenImmersion_strictTransformSpaceToBlowUp
    (f : X ⟶ A) (U : OpenSubspaces B S hS A.1)
    (hAqc : IsQuasiCompactSpace B S hS A.1) (hAqs : IsAbsolutelyQuasiSeparated B S hS A.1)
    (hUqc : IsQuasiCompactSpace B S hS U.1.toFunctor)
    (hft : IsFiniteType B S hS f.hom) (hsep : IsSeparated B S hS f.hom)
    (hiso : IsIso (pullback.snd f.hom U.1.ι)) :
    ∃ (A' : AlgebraicSpaces B S hS) (b : A' ⟶ A) (Z : ClosedSubspaces B S hS A.1),
      IsFinitePresentation B S hS Z.1.ι ∧
        Disjoint (subspacePointSet B S hS A.1 U.1) (subspacePointSet B S hS A.1 Z.1) ∧
          IsBlowupAlong B S hS Z b ∧
            IsSchemeTheoreticallyDense B S hS (U.1.preimage b.hom) ∧
              IsOpenImmersion B S hS
                (strictTransformSpaceToBlowUp B S hS f b (Z.1.preimage b.hom)).hom := by
  obtain ⟨A₁, b₁, Z₁, hZ₁, hUZ₁, hb₁, hU₁, hA₁qc, hA₁qs, hU₁qc⟩ :=
    exists_isBlowupAlong_isSchemeTheoreticallyDense hAqc hAqs U hUqc
  let U₁ : OpenSubspaces B S hS A₁.1 :=
    ⟨U.1.preimage b₁.hom, isOpenSubspace_preimage B S hS b₁.hom U.1 A.2 A₁.2 U.2⟩
  have hf₁sep := isSeparated_strictTransformSpaceToBlowUp f b₁ (Z₁.1.preimage b₁.hom) hsep
  have hf₁ft := isFiniteType_strictTransformSpaceToBlowUp f b₁ (Z₁.1.preimage b₁.hom) hft
  have hf₁iso := isIso_pullbackSnd_strictTransformSpaceToBlowUp f b₁ Z₁ hb₁ U hUZ₁ hiso
  obtain ⟨A₂, b₂, Z₂, hZ₂, hUZ₂, hb₂, hflat, -⟩ :=
    exists_isBlowupAlong_isFlat_isFinitePresentation_strictTransformSpaceToBlowUp _ U₁ hA₁qc
      hA₁qs ((isQuasiCompact_iff_isQuasiCompactSpace_openSubspace B S hS A₁ hA₁qc hA₁qs U₁).1
        hU₁qc) hf₁ft (isQuasiSeparated_of_isSeparated B S hS hf₁sep) (isFlat_of_isIso _ U₁.2.1)
      (isLocallyOfFinitePresentation_of_isOpenImmersion B S hS (isOpenImmersion_of_isIso B S hS _))
  obtain ⟨Y, hYfp, hUY, hY, hYb⟩ :=
    exists_isCompositeCentre_disjoint hAqc hAqs hb₁ hZ₁ hUZ₁ hb₂ hZ₂ hUZ₂
  refine ⟨A₂, b₂ ≫ b₁, Y, hYfp, hUY, hYb, ?_, ?_⟩
  · exact (Subfunctor.preimage_comp U.1 b₂.hom b₁.hom).symm ▸
      isSchemeTheoreticallyDense_preimage_of_isBlowupAlong_of_isSchemeTheoreticallyDense b₂ Z₂ hb₂
        U₁.1 hU₁
  · exact isOpenImmersion_strictTransformSpaceToBlowUp_comp hb₁ hb₂ hY hYb
      (isOpenImmersion_strictTransformSpaceToBlowUp hb₂ hUZ₂ hU₁qc hU₁ hf₁sep hf₁iso hflat
        (isFiniteType_strictTransformSpaceToBlowUp _ b₂ _ hf₁ft).1)

end AlgebraicGeometry.Space
