/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatteningBlowupEtaleCover.lean,
FlatteningBlowupRepresentable.lean, FlatteningByBlowupAlgebraicSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FlatteningBlowupComposite
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ClosedSubspacesAlongEtaleMorphisms
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FlatteningAffineBase

/-!
# Flattening by blowing up

Let `f : X ⟶ A` be a morphism of algebraic spaces, `F` a module on `X` and `U` an open subspace of
`A`. A flattening blowup is a blowup of `A` in a closed subspace that does not meet `U` such that
the strict transform of `F` is flat and of finite presentation.

## Main results

* `exists_isFlatteningBlowup`: there is a flattening blowup if `A` is quasi-compact and
  quasi-separated, `f` locally of finite presentation, `F` of finite type and the restriction of `F`
  over `U` flat and of finite presentation.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 087C
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The two pullbacks of a module along the sides of a commutative square are isomorphic. -/
private theorem nonempty_modulePullback_iso_of_comp_eq
    {P Q R T : AlgebraicSpaces B S hS} {a : P ⟶ Q} {b : Q ⟶ T} {c : P ⟶ R} {d : R ⟶ T}
    (h : c ≫ d = a ≫ b) (F : Modules.{u, u} B S hS T.1 T.2) :
    Nonempty ((modulePullback B S hS a).obj ((modulePullback B S hS b).obj F) ≅
      (modulePullback B S hS c).obj ((modulePullback B S hS d).obj F)) :=
  ⟨(modulePullbackCompIso B S hS a b).app F ≪≫ eqToIso (by rw [h]) ≪≫
    ((modulePullbackCompIso B S hS c d).app F).symm⟩

/-- The inverse image of an open subspace. -/
private abbrev OpenSubspaces.pullback {A W : AlgebraicSpaces B S hS} (U : OpenSubspaces B S hS A.1)
    (φ : W ⟶ A) : OpenSubspaces B S hS W.1 :=
  ⟨U.1.preimage φ.hom, isOpenSubspace_preimage B S hS φ.hom U.1 A.2 W.2 U.2⟩

/-! ### Étale base change of the target -/

section BaseChange

variable {A X W : AlgebraicSpaces B S hS} (f : X ⟶ A) (φ : W ⟶ A) (U : OpenSubspaces B S hS A.1)

/-- The restriction of `X ×_A W` over `φ⁻¹(U)` is the base change to `φ⁻¹(U)` of the restriction of
`X` over `U`. -/
private theorem exists_isPullback_restrictOver_baseChange :
    ∃ c : restrictOver (baseChangeHom f φ) (U.pullback φ) ⟶ restrictOver f U,
      c ≫ restrictOverι f U =
          restrictOverι (baseChangeHom f φ) (U.pullback φ) ≫ baseChangeProj f φ ∧
        IsPullback c (restrictOverHom (baseChangeHom f φ) (U.pullback φ)) (restrictOverHom f U)
          (ObjectProperty.homMk (U.1.fromPreimage φ.hom)) := by
  have sq := AlgebraicSpaces.isPullback_fiberProduct B S hS f U.toSpaceι
  have hU : (ObjectProperty.homMk (U.1.fromPreimage φ.hom) : (U.pullback φ).toSpace ⟶ U.toSpace) ≫
      U.toSpaceι = (U.pullback φ).toSpaceι ≫ φ :=
    ObjectProperty.hom_ext _ (Subfunctor.isPullback_preimage φ.hom U.1).w
  have h := (AlgebraicSpaces.isPullback_fiberProduct B S hS (baseChangeHom f φ)
    (U.pullback φ).toSpaceι).paste_horiz (AlgebraicSpaces.isPullback_fiberProduct B S hS f φ)
  rw [← hU] at h
  have hw := h.w.trans (Category.assoc _ _ _).symm
  exact ⟨sq.lift _ _ hw, sq.lift_fst _ _ hw, IsPullback.of_right (by rwa [sq.lift_fst])
    (sq.lift_snd _ _ hw) sq⟩

/-- Let `φ : W ⟶ A` be étale.  If the restriction of `F` over `U` is flat over `U` and of finite
presentation, then so is that of the pullback of `F` to `X ×_A W` over `φ⁻¹(U)`. -/
private theorem isFinitePresentationOnSite_and_isFlatOver_restrictOver_baseChange
    (F : Modules.{u, u} B S hS X.1 X.2)
    (hfp : ((modulePullback B S hS (restrictOverι f U)).obj F).IsFinitePresentationOnSite)
    (hflat : IsFlatOver B S hS (restrictOver f U).2 (restrictOverHom f U).hom
      ((modulePullback B S hS (restrictOverι f U)).obj F)) :
    ((modulePullback B S hS (restrictOverι (baseChangeHom f φ) (U.pullback φ))).obj
        ((modulePullback B S hS (baseChangeProj f φ)).obj F)).IsFinitePresentationOnSite ∧
      IsFlatOver B S hS (restrictOver (baseChangeHom f φ) (U.pullback φ)).2
        (restrictOverHom (baseChangeHom f φ) (U.pullback φ)).hom
        ((modulePullback B S hS (restrictOverι (baseChangeHom f φ) (U.pullback φ))).obj
          ((modulePullback B S hS (baseChangeProj f φ)).obj F)) := by
  obtain ⟨c, hc, sq⟩ := exists_isPullback_restrictOver_baseChange f φ U
  obtain ⟨e⟩ := nonempty_modulePullback_iso_of_comp_eq hc F
  have hfp' := isFinitePresentationOnSite_modulePullback B S hS c _ hfp
  refine ⟨.of_iso e.symm hfp', (isFlatOver_iff_of_iso B S hS _ _ e).2 ?_⟩
  have := hfp
  have := hfp'
  exact isFlatOver_modulePullback B S hS sq _ hflat

end BaseChange

variable {A X : AlgebraicSpaces B S hS}

/-! ### Existence -/

/-- An algebraic space that is quasi-compact and quasi-separated has a separated, quasi-compact and
surjective étale morphism from an affine scheme. -/
private theorem exists_isAffine_isEtale_isSurjective
    (hAqc : IsQuasiCompactSpace B S hS A.1) (hAqs : IsAbsolutelyQuasiSeparated B S hS A.1) :
    ∃ (T : BigFppfOver B S hS) (φ : schemeSpace T ⟶ A),
      IsAffine ((BigFppfOver.toScheme B S hS).obj T) ∧ IsEtale B S hS φ.hom ∧
        IsSurjective B S hS φ.hom ∧ IsSeparated B S hS φ.hom ∧ IsQuasiCompact B S hS φ.hom := by
  obtain ⟨T, φ, hT, hφs, hφ⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS A.1 A.2).1 hAqc
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj T) := hT
  exact ⟨T, ObjectProperty.homMk φ, hT, hφ,
    (presheafSurjective_iff_isSurjective_yoneda B S hS A.1 A.2 T φ).1 hφs,
    isSeparated_of_isEtale_of_scheme_isSeparated B S hS A.1 A.2 T inferInstance φ hφ,
    isQuasiCompact_of_isQuasiCompactSpace B S hS A.2 hAqs
      (isQuasiCompactSpace_yoneda_of_isAffine B S hS T hT) φ⟩

/-- Let `φ : W ⟶ A` be étale and surjective, `Z` a closed subspace of `A` of finite presentation
that does not meet `U`, and `φ⁻¹(Z) = Z_W + Z'`.  If the blowup of
`W` in `Z_W` is a flattening blowup for the base change of `f` and `F`, then the blowup of `A` in
`Z` is a flattening blowup for `f` and `F`. -/
private theorem exists_isFlatteningBlowup_of_eq_sumClosedSubspaces {W W' : AlgebraicSpaces B S hS}
    {f : X ⟶ A} {φ : W ⟶ A} (hφ : IsEtale B S hS φ.hom) (hφs : IsSurjective B S hS φ.hom)
    {F : Modules.{u, u} B S hS X.1 X.2} {U : OpenSubspaces B S hS A.1}
    {Z : ClosedSubspaces B S hS A.1} (hZ : IsFinitePresentation B S hS Z.1.ι)
    (hUZ : Disjoint (subspacePointSet B S hS A.1 U.1) (subspacePointSet B S hS A.1 Z.1))
    {ZW Z' : ClosedSubspaces B S hS W.1}
    (hsum : preimageClosedSubspace φ Z = sumClosedSubspaces B S hS W ZW Z') {c : W' ⟶ W}
    (hc : IsFlatteningBlowup (baseChangeHom f φ)
      ((modulePullback B S hS (baseChangeProj f φ)).obj F) (U.pullback φ) ZW c) :
    ∃ (A' : AlgebraicSpaces B S hS) (b : A' ⟶ A), IsFlatteningBlowup f F U Z b := by
  obtain ⟨-, -, hc, hfp, hflat⟩ := hc
  obtain ⟨W₂, c₂, hW₂, hfp₂, hflat₂⟩ := exists_isBlowupAlong_sum_isFinitePresentation_isFlatOver
    (baseChangeHom f φ) _ Z' hc hfp hflat
  obtain ⟨A', b, hb⟩ := exists_isBlowupAlong Z
  obtain ⟨ε, hε⟩ := hW₂.exists_iso
    (hsum ▸ isBlowupAlong_pullbackFst_of_isFlat (isFlat_of_isEtale B S hS hφ) hb)
  have hsq : IsPullback (c₂ ≫ c) (ε.hom ≫ pullback.snd φ b) φ b :=
    (IsPullback.of_hasPullback φ b).of_iso ε.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [← hε]) (by simp) (by simp) (by simp)
  have hE : (sumClosedSubspaces B S hS W ZW Z').1.preimage (c₂ ≫ c).hom =
      (Z.1.preimage b.hom).preimage (ε.hom ≫ pullback.snd φ b).hom := by
    rw [← hsum]
    refine (Subfunctor.preimage_comp _ _ _).symm.trans (.trans ?_ (Subfunctor.preimage_comp _ _ _))
    exact congrArg (fun k ↦ Z.1.preimage k) (congrArg InducedCategory.Hom.hom hsq.w)
  rw [hE] at hfp₂ hflat₂
  exact ⟨A', b, isFlatteningBlowup_of_baseChange hφ hφs hsq hZ hUZ hb hfp₂ hflat₂⟩

/-- Let `A` be a quasi-compact and quasi-separated algebraic space, `f : X ⟶ A` locally of finite
presentation with `X` quasi-compact, `F` a quasi-coherent module of finite type on `X` and `U` a
quasi-compact open subspace of `A` over which `F` is flat and of finite presentation.  There is a
blowup of `A` in a closed subspace of finite presentation that does not meet `U` such that the
strict transform of `F` is flat over the blowup and of finite presentation. -/
@[stacks 087C]
theorem exists_isFlatteningBlowup
    (hAqc : IsQuasiCompactSpace B S hS A.1)
    (hAqs : IsAbsolutelyQuasiSeparated B S hS A.1) (U : OpenSubspaces B S hS A.1)
    (hUqc : IsQuasiCompactSpace B S hS U.1.toFunctor) (f : X ⟶ A)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hf : IsLocallyOfFinitePresentation B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) (hFqc : F.IsQuasicoherentOnSite)
    (hFft : F.IsFiniteTypeOnSite)
    (hFUfp : ((modulePullback B S hS (restrictOverι f U)).obj F).IsFinitePresentationOnSite)
    (hFUflat : IsFlatOver B S hS (restrictOver f U).2 (restrictOverHom f U).hom
      ((modulePullback B S hS (restrictOverι f U)).obj F)) :
    ∃ (Z : ClosedSubspaces B S hS A.1) (A' : AlgebraicSpaces B S hS) (b : A' ⟶ A),
      IsFlatteningBlowup f F U Z b := by
  obtain ⟨T, φ, hT, hφ, hφs, hφsep, hφqc⟩ := exists_isAffine_isEtale_isSurjective hAqc hAqs
  have sq := AlgebraicSpaces.isPullback_fiberProduct B S hS f φ
  have hψ : IsEtale B S hS (baseChangeProj f φ).hom :=
    isEtale_of_isPullback B S hS _ _ _ _ sq.flip hφ
  have hψqc : IsQuasiCompact B S hS (baseChangeProj f φ).hom :=
    isQuasiCompact_of_isPullback B S hS (IsPullback.of_hasPullback f.hom φ.hom).flip hφqc
  have hUφ : IsQuasiCompactSpace B S hS (U.pullback φ).1.toFunctor :=
    isQuasiCompactSpace_source_of_isQuasiCompact B S hS U.2.1 hUqc
      (isQuasiCompact_of_isPullback B S hS (Subfunctor.isPullback_preimage φ.hom U.1).flip hφqc)
  obtain ⟨hfp, hflat⟩ :=
    isFinitePresentationOnSite_and_isFlatOver_restrictOver_baseChange f φ U F hFUfp hFUflat
  obtain ⟨ZW, W', c, hc⟩ := exists_isFlatteningBlowup_of_isAffine (baseChangeHom f φ)
    (isQuasiCompactSpace_source_of_isQuasiCompact B S hS X.2 hXqc hψqc)
    ((isLocallyOfFinitePresentation_isStableUnderBaseChange B S hS).of_isPullback sq hf) _
    (isQuasicoherentOnSite_modulePullback_of_isEtale B S hS _ hψ F hFqc)
    (isFiniteTypeOnSite_modulePullback B S hS _ F hFft) (U.pullback φ) hUφ hfp hflat
  obtain ⟨Z, hZfp, hUZ, Z', -, hsum⟩ :=
    exists_isFinitePresentation_preimageClosedSubspace_eq_sumClosedSubspaces φ U hAqc hAqs hφqc
      hφsep hφ hUqc ZW hc.1 hc.2.1
  obtain ⟨A', b, hb⟩ :=
    exists_isFlatteningBlowup_of_eq_sumClosedSubspaces hφ hφs hZfp hUZ hsum hc
  exact ⟨Z, A', b, hb⟩

end AlgebraicGeometry.Space
