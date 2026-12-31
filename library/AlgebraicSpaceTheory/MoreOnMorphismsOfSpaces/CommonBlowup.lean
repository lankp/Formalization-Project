/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CommonAdmissibleBlowup.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowupComposition
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowupExtensionFromOpen
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImagePartialSection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StrictTransformIsoNearClosure
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.GluingAlongOpenSubspaces
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.SubspacePreimageIsoCriterion

/-!
# Gluing blowups along a common open subspace

Let `X₁` and `X₂` be algebraic spaces over `Y` with a common open subspace `U`. After blowups in
closed subspaces that do not meet `U` they are open subspaces of one separated algebraic space
over `Y`.

## Main results

* `exists_isAdmissibleBlowup_isOpenImmersion_of_isOpenImmersion`: the statement for `Y`
  quasi-compact and quasi-separated and `X₁`, `X₂` separated and of finite type over `Y`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 088Q
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.Subfunctor

variable {C : Type*} [Category* C] {E F G : C ⥤ Type u}

/-- A morphism that is an isomorphism over `W` is an isomorphism over every subfunctor of `W`. -/
private theorem isIso_fromPreimage_of_le (p : F ⟶ G) {U W : Subfunctor G} (hUW : U ≤ W)
    [IsIso (W.fromPreimage p)] : IsIso (U.fromPreimage p) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro T
  have hb := (isIso_iff_bijective ((W.fromPreimage p).app T)).1 inferInstance
  refine (isIso_iff_bijective _).2 ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · have h := congrArg Subtype.val hxy
    have h' := congrArg Subtype.val (hb.1 (a₁ := ⟨x.1, hUW _ x.2⟩) (a₂ := ⟨y.1, hUW _ y.2⟩)
      (Subtype.ext h))
    exact Subtype.ext h'
  · obtain ⟨x, hx⟩ := hb.2 ⟨y.1, hUW _ y.2⟩
    have hpx : p.app T x.1 = y.1 := congrArg Subtype.val hx
    exact ⟨⟨x.1, (hpx ▸ y.2 : p.app T x.1 ∈ U.obj T)⟩, Subtype.ext hpx⟩

/-- Let `j` be a monomorphism, `p` a morphism that is an isomorphism over the range of `j` and `s` a
lift of `j` along `p`.  Then `s` is an isomorphism onto the inverse image of the range of `j`. -/
private theorem exists_iso_preimage_range (p : F ⟶ G) (j : E ⟶ G) [Mono j]
    [IsIso ((Subfunctor.range j).fromPreimage p)] {s : E ⟶ F} (h : s ≫ p = j) :
    ∃ ψ : E ≅ ((Subfunctor.range j).preimage p).toFunctor,
      ψ.hom ≫ ((Subfunctor.range j).preimage p).ι = s := by
  have hs : Subfunctor.range s ≤ (Subfunctor.range j).preimage p := by
    rw [← Subfunctor.image_le_iff, ← Subfunctor.range_comp, h]
  have hs' : Subfunctor.lift s hs ≫ (Subfunctor.range j).fromPreimage p =
      Subfunctor.toRange j := by
    rw [← cancel_mono (Subfunctor.range j).ι, Category.assoc, Subfunctor.fromPreimage_ι,
      Subfunctor.lift_ι_assoc, h, Subfunctor.toRange_ι]
  have : IsIso (Subfunctor.lift s hs ≫ (Subfunctor.range j).fromPreimage p) :=
    hs' ▸ inferInstance
  have := IsIso.of_isIso_comp_right (Subfunctor.lift s hs) ((Subfunctor.range j).fromPreimage p)
  exact ⟨asIso (Subfunctor.lift s hs), Subfunctor.lift_ι s hs⟩

/-- Let `j` be a monomorphism, `p` a morphism that is an isomorphism over the range of `j` and `s` a
lift of `j` along `p`.  Then the range of `s` is the inverse image of the range of `j`. -/
private theorem preimage_range_eq_range (p : F ⟶ G) (j : E ⟶ G) [Mono j]
    [IsIso ((Subfunctor.range j).fromPreimage p)] {s : E ⟶ F} (h : s ≫ p = j) :
    (Subfunctor.range j).preimage p = Subfunctor.range s := by
  obtain ⟨ψ, rfl⟩ := exists_iso_preimage_range p j h
  rw [Subfunctor.range_comp, Subfunctor.range_eq_top ψ.hom, Subfunctor.image_top,
    Subfunctor.range_ι]

end CategoryTheory.Subfunctor

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Open immersions and blowups -/

/-- The range of an open immersion. -/
private abbrev openRange {U X : AlgebraicSpaces B S hS} (j : U ⟶ X)
    (hj : IsOpenImmersion B S hS j.hom) : OpenSubspaces B S hS X.1 :=
  ⟨Subfunctor.range j.hom, @isOpenSubspace_range_of_open B S hS _ _ j.hom
    (mono_of_isOpenImmersion B S hS _ hj) U.2 hj⟩

/-- Disjoint subspaces have disjoint inverse images. -/
private theorem disjoint_subspacePointSet_preimage {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : Y ⟶ X) {U Z : Subfunctor X}
    (h : Disjoint (subspacePointSet B S hS X U) (subspacePointSet B S hS X Z)) :
    Disjoint (subspacePointSet B S hS Y (U.preimage f))
      (subspacePointSet B S hS Y (Z.preimage f)) := by
  rw [subspacePointSet_preimage, subspacePointSet_preimage]
  exact h.preimage _

/-- A blowup is an isomorphism over every open subspace that does not meet its centre. -/
private theorem isIso_fromPreimage_of_isBlowupAlong {X X' : AlgebraicSpaces B S hS}
    {Z : ClosedSubspaces B S hS X.1} {b : X' ⟶ X} (hb : IsBlowupAlong B S hS Z b)
    (U : OpenSubspaces B S hS X.1)
    (hUZ : Disjoint (subspacePointSet B S hS X.1 U.1) (subspacePointSet B S hS X.1 Z.1)) :
    IsIso (U.1.fromPreimage b.hom) := by
  have := isIso_fromPreimage_openComplement hb
  exact Subfunctor.isIso_fromPreimage_of_le b.hom (le_openComplementOfClosedSubspace Z U hUZ)

/-- Let `b : X' ⟶ X` be a blowup in a closed subspace that does not meet the range of the open
immersion `j`.  A lift `v` of `j` to `X'` is an open immersion with range the inverse image of the
range of `j`. -/
private theorem isOpenImmersion_and_preimage_range_eq {U X X' : AlgebraicSpaces B S hS} {j : U ⟶ X}
    (hj : IsOpenImmersion B S hS j.hom) {b : X' ⟶ X}
    (hb : IsAdmissibleBlowup B S hS (openRange j hj) b) {v : U ⟶ X'} (h : v ≫ b = j) :
    IsOpenImmersion B S hS v.hom ∧
      (Subfunctor.range j.hom).preimage b.hom = Subfunctor.range v.hom := by
  obtain ⟨Z, -, hZ, hb⟩ := hb
  have := mono_of_isOpenImmersion B S hS _ hj
  have := isIso_fromPreimage_of_isBlowupAlong hb (openRange j hj) hZ
  have h' : v.hom ≫ b.hom = j.hom := congrArg InducedCategory.Hom.hom h
  refine ⟨?_, Subfunctor.preimage_range_eq_range b.hom j.hom h'⟩
  obtain ⟨ψ, hψ⟩ := Subfunctor.exists_iso_preimage_range b.hom j.hom h'
  rw [← hψ]
  exact isOpenImmersion_comp B S hS _ _ (isOpenImmersion_of_isIso B S hS _)
    (isOpenSubspace_preimage B S hS _ _ X.2 X'.2 (openRange j hj).2).2

/-- A morphism that does not meet the centre of a blowup lifts to the blowup. -/
private theorem exists_lift_of_disjoint {U X X' : AlgebraicSpaces B S hS}
    {Z : ClosedSubspaces B S hS X.1} {b : X' ⟶ X} (hb : IsBlowupAlong B S hS Z b) (s : U ⟶ X)
    {Y : AlgebraicSpaces B S hS} {p : X ⟶ Y} (hp : Mono (s ≫ p).hom)
    (h : Disjoint (subspacePointSet B S hS X.1 (Subfunctor.range s.hom))
      (subspacePointSet B S hS X.1 Z.1)) :
    ∃ v : U ⟶ X', v ≫ b = s := by
  have : Mono (s.hom ≫ p.hom) := hp
  have := mono_of_mono s.hom p.hom
  rw [subspacePointSet_range] at h
  exact (hb.existsUnique_lift s (isEffectiveCartierDivisor_of_isEmpty_points B S hS U _
    (isEmpty_points_preimage_of_disjoint_range B S hS s.hom _ h))).exists

/-- Let `f : X' ⟶ X` be the blowup in `Z` and `φ : X ≅ A`.  Then `f ≫ φ` is the blowup of `A` in the
inverse image of `Z`. -/
private theorem IsBlowupAlong.comp_iso {X X' A : AlgebraicSpaces B S hS}
    {Z : ClosedSubspaces B S hS X.1} {f : X' ⟶ X} (hf : IsBlowupAlong B S hS Z f)
    (φ : X ≅ A) : IsBlowupAlong B S hS (preimageClosedSubspace φ.inv Z) (f ≫ φ.hom) :=
  isBlowupAlong_preimage_of_isPullback_of_isFlat (isFlat_of_isIso φ.inv.hom X.2) hf
    (.of_vert_isIso ⟨by simp⟩ : IsPullback (f ≫ φ.hom) (𝟙 X') φ.inv f)

/-- The blowup in the sum of two closed subspaces of finite presentation is proper. -/
private theorem isProper_of_isBlowupAlong_sumClosedSubspaces {X X' : AlgebraicSpaces B S hS}
    {K K' : ClosedSubspaces B S hS X.1} (hK : IsFinitePresentation B S hS K.1.ι)
    (hK' : IsFinitePresentation B S hS K'.1.ι) {d : X' ⟶ X}
    (hd : IsBlowupAlong B S hS (sumClosedSubspaces B S hS X K K') d) : IsProper B S hS d.hom := by
  obtain ⟨T, c, hc⟩ := exists_isBlowupAlong K
  obtain ⟨T', c', hc'⟩ := exists_isBlowupAlong (preimageClosedSubspace c K')
  obtain ⟨ε, rfl⟩ := hd.exists_iso (hc.comp_sumClosedSubspaces hc')
  exact isProper_comp B S hS X'.2 T'.2 X.2 _ _
    (isProper_of_isClosedImmersion B S hS X'.2 T'.2 _ (isClosedImmersion_of_isIso B S hS _))
    (isProper_comp B S hS T'.2 T.2 X.2 _ _
      (isProper_of_isBlowupAlong_of_isFinitePresentation B S hS _ c'
        (isFinitePresentation_ι_preimage c K' hK') hc')
      (isProper_of_isBlowupAlong_of_isFinitePresentation B S hS K c hK hc))

/-! ### Extension of blowups -/

/-- Let `A` be a quasi-compact and quasi-separated algebraic space, `U` a quasi-compact open
subspace and `T` a quasi-compact algebraic space with an open immersion `st` to `A`.  A blowup of
`T` in a closed subspace of finite presentation that does not meet `U` is the restriction of such a
blowup of `A`. -/
private theorem exists_isAdmissibleBlowup_isPullback_of_isOpenImmersion
    {A T T' : AlgebraicSpaces B S hS}
    (hAqc : IsQuasiCompactSpace B S hS A.1) (hAqs : IsAbsolutelyQuasiSeparated B S hS A.1)
    (U : OpenSubspaces B S hS A.1) (hUqc : IsQuasiCompactSpace B S hS U.1.toFunctor)
    (st : T ⟶ A) (hst : IsOpenImmersion B S hS st.hom) (hTqc : IsQuasiCompactSpace B S hS T.1)
    (d : T' ⟶ T) (hd : IsAdmissibleBlowup B S hS
      ⟨U.1.preimage st.hom, isOpenSubspace_preimage B S hS st.hom U.1 A.2 T.2 U.2⟩ d) :
    ∃ (A' : AlgebraicSpaces B S hS) (f : A' ⟶ A) (e : T' ⟶ A'),
      IsAdmissibleBlowup B S hS U f ∧ IsOpenImmersion B S hS e.hom ∧ IsPullback d e st f := by
  have : Mono st.hom := mono_of_isOpenImmersion B S hS _ hst
  let V := openRange st hst
  let φ : T ≅ openSubspace B S hS A V :=
    ObjectProperty.isoMk _ (asIso (Subfunctor.toRange st.hom))
  have hφ : φ.hom ≫ openSubspaceι B S hS A V = st :=
    ObjectProperty.hom_ext _ (Subfunctor.toRange_ι st.hom)
  obtain ⟨K, hK, hUK, hb⟩ := hd
  have hd' : IsAdmissibleBlowup B S hS (openSubspaceRestrict B S hS A V U) (d ≫ φ.hom) := by
    refine ⟨preimageClosedSubspace φ.inv K, isFinitePresentation_ι_preimage φ.inv K hK, ?_,
      hb.comp_iso φ⟩
    have heq : U.1.preimage V.1.ι = (U.1.preimage st.hom).preimage φ.inv.hom := by
      rw [← Subfunctor.preimage_comp]
      exact congrArg U.1.preimage (Subfunctor.inv_toRange_comp_of_mono st.hom).symm
    have h := disjoint_subspacePointSet_preimage φ.inv.hom hUK
    rw [← heq] at h
    exact h
  obtain ⟨A', f, hf, e, sq⟩ := exists_isAdmissibleBlowup_isPullback hAqc hAqs U V hUqc
    (isQuasiCompactSpace_of_iso B S hS (asIso (Subfunctor.toRange st.hom)) hTqc) _ hd'
  have sq' : IsPullback d e st f :=
    sq.of_iso (Iso.refl _) φ.symm (Iso.refl _) (Iso.refl _) (by simp) (by simp)
      (by simp [← hφ]) (by simp)
  exact ⟨A', f, e, hf, isOpenImmersion_of_isPullback B S hS sq' hst, sq'⟩

section OneSide

variable {X Z : AlgebraicSpaces B S hS} {p : Z ⟶ X}

/-- Let `a : A ⟶ X` be a blowup in a closed subspace that does not meet the open subspace `O`, with
the inverse image of `O` scheme-theoretically dense, `st : T ⟶ A` an open immersion over a morphism
`p : Z ⟶ X` and `d` the blowup of `T` in the inverse image of a closed subspace of `Z` that does not
meet `O`.  Then `d` extends to a blowup of `X` in a closed subspace that does not meet `O`. -/
private theorem exists_isAdmissibleBlowup_of_isBlowupAlong_preimage
    {A T T' : AlgebraicSpaces B S hS}
    {O : OpenSubspaces B S hS X.1} {a : A ⟶ X} {st : T ⟶ A} {c : T ⟶ Z} {d : T' ⟶ T}
    {K : ClosedSubspaces B S hS Z.1} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (hOqc : IsQuasiCompactSpace B S hS O.1.toFunctor) (ha : IsAdmissibleBlowup B S hS O a)
    (hO : IsSchemeTheoreticallyDense B S hS (O.1.preimage a.hom))
    (hst : IsOpenImmersion B S hS st.hom) (hTqc : IsQuasiCompactSpace B S hS T.1)
    (h : st ≫ a = c ≫ p) (hK : IsFinitePresentation B S hS K.1.ι)
    (hOK : Disjoint (subspacePointSet B S hS Z.1 (O.1.preimage p.hom))
      (subspacePointSet B S hS Z.1 K.1))
    (hd : IsBlowupAlong B S hS (preimageClosedSubspace c K) d) :
    ∃ (X' : AlgebraicSpaces B S hS) (b : X' ⟶ X) (e : T' ⟶ X'),
      IsAdmissibleBlowup B S hS O b ∧ IsOpenImmersion B S hS e.hom ∧ e ≫ b = d ≫ c ≫ p ∧
        IsSchemeTheoreticallyDense B S hS (O.1.preimage b.hom) := by
  have hap := ha.isProper
  have hAqs := isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS A.2 hXqs
    (isQuasiSeparated_of_isSeparated B S hS hap.1)
  have hVqc : IsQuasiCompactSpace B S hS (O.1.preimage a.hom).toFunctor := by
    obtain ⟨_, -, hOZ, ha⟩ := ha
    have := isIso_fromPreimage_of_isBlowupAlong ha O hOZ
    exact isQuasiCompactSpace_of_iso B S hS (asIso (O.1.fromPreimage a.hom)).symm hOqc
  have heq : (O.1.preimage a.hom).preimage st.hom = (O.1.preimage p.hom).preimage c.hom := by
    rw [← Subfunctor.preimage_comp, ← Subfunctor.preimage_comp]
    exact congrArg (fun k ↦ O.1.preimage k) (congrArg InducedCategory.Hom.hom h)
  have hOK' := disjoint_subspacePointSet_preimage c.hom hOK
  rw [← heq] at hOK'
  obtain ⟨X', g, e, hg, he, sq⟩ := exists_isAdmissibleBlowup_isPullback_of_isOpenImmersion
    (isQuasiCompactSpace_source_of_isQuasiCompact B S hS X.2 hXqc hap.2.1.2) hAqs
    ⟨O.1.preimage a.hom, isOpenSubspace_preimage B S hS a.hom O.1 X.2 A.2 O.2⟩ hVqc st hst hTqc d
    ⟨_, isFinitePresentation_ι_preimage c K hK, hOK', hd⟩
  have : HasSheafify (BigFppfOver.topology B S hS) (Type u) := BigFppfOver.hasSheafify_type B S hS
  refine ⟨X', g ≫ a, e, isAdmissibleBlowup_comp_of_isQuasiCompactSpace hXqc hXqs O ha hg, he,
    by rw [← sq.w_assoc, h], ?_⟩
  obtain ⟨_, -, -, hg⟩ := hg
  exact (Subfunctor.preimage_comp O.1 g.hom a.hom).symm ▸
    isSchemeTheoreticallyDense_preimage_of_isBlowupAlong_of_isSchemeTheoreticallyDense g _ hg _ hO

/-- Let `p : Z ⟶ X` be a separated morphism of finite type, with `X` quasi-compact and
quasi-separated, that is an isomorphism over the range of an open immersion `j : U ⟶ X` with `U`
quasi-compact, and `s` a lift of `j`.  There is a closed subspace `K` of `Z` that does not meet `U`
such that every blowup of `Z` in the sum of `K` and a closed subspace that does not meet `U` is an
open subspace of a blowup of `X` in a closed subspace that does not meet `U`. -/
private theorem exists_forall_isBlowupAlong_sum_exists_isAdmissibleBlowup
    {U : AlgebraicSpaces B S hS} {j : U ⟶ X} {s : U ⟶ Z}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (hj : IsOpenImmersion B S hS j.hom) (hUqc : IsQuasiCompactSpace B S hS U.1)
    (hpft : IsFiniteType B S hS p.hom) (hpsep : IsSeparated B S hS p.hom)
    (hp : IsIso (pullback.snd p.hom (Subfunctor.range j.hom).ι)) (hs : s ≫ p = j) :
    ∃ K : ClosedSubspaces B S hS Z.1, IsFinitePresentation B S hS K.1.ι ∧
      Disjoint (subspacePointSet B S hS Z.1 (Subfunctor.range s.hom))
        (subspacePointSet B S hS Z.1 K.1) ∧
      ∀ (K' : ClosedSubspaces B S hS Z.1), IsFinitePresentation B S hS K'.1.ι →
        Disjoint (subspacePointSet B S hS Z.1 (Subfunctor.range s.hom))
          (subspacePointSet B S hS Z.1 K'.1) →
        ∀ {Z' : AlgebraicSpaces B S hS} (d : Z' ⟶ Z),
          IsBlowupAlong B S hS (sumClosedSubspaces B S hS Z K K') d →
          ∃ (X' : AlgebraicSpaces B S hS) (b : X' ⟶ X) (e : Z' ⟶ X'),
            IsAdmissibleBlowup B S hS (openRange j hj) b ∧ IsOpenImmersion B S hS e.hom ∧
              e ≫ b = d ≫ p ∧
                IsSchemeTheoreticallyDense B S hS ((Subfunctor.range j.hom).preimage b.hom) := by
  have := mono_of_isOpenImmersion B S hS _ hj
  have := Subfunctor.isIso_fromPreimage_of_isIso_of_isPullback _ p.hom
    (IsPullback.of_hasPullback p.hom (Subfunctor.range j.hom).ι).flip
  have hO := Subfunctor.preimage_range_eq_range p.hom j.hom (congrArg InducedCategory.Hom.hom hs)
  have hOqc := isQuasiCompactSpace_of_iso B S hS (asIso (Subfunctor.toRange j.hom)) hUqc
  obtain ⟨A, a, K, hK, hUK, ha, hdense, hst⟩ :=
    exists_isBlowupAlong_isOpenImmersion_strictTransformSpaceToBlowUp p (openRange j hj) hXqc
      hXqs hOqc hpft hpsep hp
  have hc := isBlowupAlong_strictTransform B S hS p a K ha
  have hKp := isFinitePresentation_ι_preimage p K hK
  have hTqc := isQuasiCompactSpace_source_of_isQuasiCompact B S hS Z.2
    (isQuasiCompactSpace_source_of_isQuasiCompact B S hS X.2 hXqc hpft.2)
    (isProper_of_isBlowupAlong_of_isFinitePresentation B S hS _ _ hKp hc).2.1.2
  refine ⟨preimageClosedSubspace p K, hKp, hO ▸ disjoint_subspacePointSet_preimage p.hom hUK,
    fun K' hK' hUK' Z' d hd ↦ ?_⟩
  obtain ⟨T', d', hd'⟩ := exists_isBlowupAlong (preimageClosedSubspace (strictTransformSpaceι B S hS
    p a (K.1.preimage a.hom) ≫ strictTransformPullbackToSource B S hS p a) K')
  obtain ⟨ε, hε⟩ := hd.exists_iso (hc.comp_sumClosedSubspaces hd')
  obtain ⟨X', b, e, hb, he, heb, hD⟩ := exists_isAdmissibleBlowup_of_isBlowupAlong_preimage hXqc
    hXqs hOqc ⟨K, hK, hUK, ha⟩ hdense hst hTqc
    ((Category.assoc _ _ _).trans ((congrArg (strictTransformSpaceι B S hS p a _ ≫ ·)
      (AlgebraicSpaces.isPullback_fiberProduct B S hS p a).w.symm).trans
        (Category.assoc _ _ _).symm)) hK' (hO ▸ hUK') hd'
  refine ⟨X', b, ε.hom ≫ e, hb, isOpenImmersion_comp B S hS _ _
    (isOpenImmersion_of_isIso B S hS _) he, ?_, hD⟩
  rw [Category.assoc, heb, ← hε]
  exact (congrArg (ε.hom ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

end OneSide

/-! ### The closure of the common open subspace -/

/-- Let `π : P ⟶ X` be a separated morphism and `s` a lift of an open immersion `j : U ⟶ X`, with
`U` quasi-compact and `X` quasi-separated.  Then the scheme-theoretic image of `s` is isomorphic to
`U` over the range of `j`. -/
private theorem isIso_pullback_snd_schemeTheoreticImageSubfunctor
    {U P X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hU : IsAlgebraicSpace B S hS U)
    (hP : IsAlgebraicSpace B S hS P) (hX : IsAlgebraicSpace B S hS X)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X) (hUqc : IsQuasiCompactSpace B S hS U)
    {π : P ⟶ X} (hπ : IsSeparated B S hS π) {j : U ⟶ X} (hj : IsOpenImmersion B S hS j) {s : U ⟶ P}
    (hs : s ≫ π = j) :
    IsIso (pullback.snd ((schemeTheoreticImageSubfunctor B S hS s).ι ≫ π)
      (Subfunctor.range j).ι) := by
  have := mono_of_isOpenImmersion B S hS _ hj
  have h := isIso_pullback_snd_schemeTheoreticImageSubfunctor_comp_of_section B S hS hP hX π hπ
    (Subfunctor.range j) (isOpenSubspace_range_of_open B S hS j hU hj)
    (isQuasiCompact_of_isQuasiCompactSpace B S hS hX hXqs
      (isQuasiCompactSpace_of_iso B S hS (asIso (Subfunctor.toRange j)) hUqc) _)
    (inv (Subfunctor.toRange j) ≫ s)
    (by rw [Category.assoc, hs, Subfunctor.inv_toRange_comp_of_mono])
  rwa [show schemeTheoreticImageSubfunctor B S hS (inv (Subfunctor.toRange j) ≫ s) =
      schemeTheoreticImageSubfunctor B S hS s by
    simp only [schemeTheoreticImageSubfunctor]
    rw [Subfunctor.range_comp, Subfunctor.range_eq_top (inv (Subfunctor.toRange j)),
      Subfunctor.image_top]] at h

section Closure

variable {X₁ X₂ Y : AlgebraicSpaces B S hS} {f₁ : X₁ ⟶ Y} {f₂ : X₂ ⟶ Y}

/-- Let `U` be an open subspace of `X₁` and of `X₂` over `Y`.  The closure of `U` in `X₁ ×_Y X₂` is
a closed subspace that contains `U` and is isomorphic to `U` over the open subspace `U` of either
factor. -/
private theorem exists_isClosedImmersion_lift
    {U : AlgebraicSpaces B S hS} {j₁ : U ⟶ X₁} {j₂ : U ⟶ X₂}
    (hX₁qs : IsAbsolutelyQuasiSeparated B S hS X₁.1)
    (hX₂qs : IsAbsolutelyQuasiSeparated B S hS X₂.1) (hUqc : IsQuasiCompactSpace B S hS U.1)
    (hj₁ : IsOpenImmersion B S hS j₁.hom) (hj₂ : IsOpenImmersion B S hS j₂.hom)
    (hj : j₁ ≫ f₁ = j₂ ≫ f₂) (hf₁ : IsSeparated B S hS f₁.hom) (hf₂ : IsSeparated B S hS f₂.hom) :
    ∃ (Z : AlgebraicSpaces B S hS) (p₁ : Z ⟶ X₁) (p₂ : Z ⟶ X₂) (s : U ⟶ Z)
      (h : p₁.hom ≫ f₁.hom = p₂.hom ≫ f₂.hom),
      IsClosedImmersion B S hS (pullback.lift p₁.hom p₂.hom h) ∧ s ≫ p₁ = j₁ ∧ s ≫ p₂ = j₂ ∧
        IsIso (pullback.snd p₁.hom (Subfunctor.range j₁.hom).ι) ∧
          IsIso (pullback.snd p₂.hom (Subfunctor.range j₂.hom).ι) := by
  have hP := isAlgebraicSpace_pullback B S hS f₁.hom f₂.hom X₁.2 X₂.2 Y.2
  set s : U.1 ⟶ pullback f₁.hom f₂.hom :=
    pullback.lift j₁.hom j₂.hom (congrArg InducedCategory.Hom.hom hj)
  set Z := schemeTheoreticImageSubfunctor B S hS s
  have hZs : IsClosedSubspace B S hS Z :=
    isClosedSubspace_schemeTheoreticImageSubfunctor B S hS s hP
  have hsZ : Subfunctor.range s ≤ Z := range_le_schemeTheoreticImageSubfunctor B S hS s
  refine ⟨⟨Z.toFunctor, hZs.1⟩, ObjectProperty.homMk (Z.ι ≫ pullback.fst f₁.hom f₂.hom),
    ObjectProperty.homMk (Z.ι ≫ pullback.snd f₁.hom f₂.hom),
    ObjectProperty.homMk (Subfunctor.lift s hsZ),
    (Category.assoc _ _ _).trans ((congrArg (Z.ι ≫ ·) pullback.condition).trans
      (Category.assoc _ _ _).symm), ?_, ObjectProperty.hom_ext _ ?_, ObjectProperty.hom_ext _ ?_,
    isIso_pullback_snd_schemeTheoreticImageSubfunctor U.2 hP X₁.2 hX₁qs hUqc
      (isSeparated_pullbackFst B S hS f₁.hom hf₂) hj₁ (pullback.lift_fst _ _ _),
    isIso_pullback_snd_schemeTheoreticImageSubfunctor U.2 hP X₂.2 hX₂qs hUqc
      (isSeparated_pullback B S hS _ f₂.hom hf₁) hj₂ (pullback.lift_snd _ _ _)⟩
  · exact (congrArg (IsClosedImmersion B S hS)
      (pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _))).mpr hZs.2
  · exact (Subfunctor.lift_ι_assoc _ hsZ _).trans (pullback.lift_fst _ _ _)
  · exact (Subfunctor.lift_ι_assoc _ hsZ _).trans (pullback.lift_snd _ _ _)

/-- The projections of a closed subspace of `X₁ ×_Y X₂`, with `X₁` and `X₂` separated and of finite
type over `Y`, are separated and of finite type. -/
private theorem isFiniteType_and_isSeparated_of_isClosedImmersion_lift
    {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {p₁ : Z ⟶ X₁.1} {p₂ : Z ⟶ X₂.1}
    {h : p₁ ≫ f₁.hom = p₂ ≫ f₂.hom} (hp : IsClosedImmersion B S hS (pullback.lift p₁ p₂ h))
    (hf₁ : IsFiniteType B S hS f₁.hom) (hf₁' : IsSeparated B S hS f₁.hom)
    (hf₂ : IsFiniteType B S hS f₂.hom) (hf₂' : IsSeparated B S hS f₂.hom) :
    (IsFiniteType B S hS p₁ ∧ IsSeparated B S hS p₁) ∧
      IsFiniteType B S hS p₂ ∧ IsSeparated B S hS p₂ := by
  have hP := isAlgebraicSpace_pullback B S hS f₁.hom f₂.hom X₁.2 X₂.2 Y.2
  have sq := AlgebraicSpaces.isPullback_fiberProduct B S hS f₁ f₂
  have hft := isFiniteType_of_isClosedImmersion B S hS _ hp
  have hsep := isSeparated_of_isClosedImmersion B S hS _ hp
  have h₁ := isFiniteType_comp' B S hS _ _ hP X₁.2 hft
    ((isFiniteType_isStableUnderBaseChange B S hS).of_isPullback sq.flip hf₂)
  have h₂ := isFiniteType_comp' B S hS _ _ hP X₂.2 hft
    ((isFiniteType_isStableUnderBaseChange B S hS).of_isPullback sq hf₁)
  have h₁' := isSeparated_comp B S hS _ _ hsep (isSeparated_pullbackFst B S hS f₁.hom hf₂')
  have h₂' := isSeparated_comp B S hS _ _ hsep (isSeparated_pullback B S hS _ f₂.hom hf₁')
  exact ⟨⟨pullback.lift_fst _ _ h ▸ h₁, pullback.lift_fst _ _ h ▸ h₁'⟩,
    pullback.lift_snd _ _ h ▸ h₂, pullback.lift_snd _ _ h ▸ h₂'⟩

end Closure

/-! ### Closed immersions to a fibre product -/

section Lift

variable {T X₁ X₂ Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {e₁ : T ⟶ X₁} {e₂ : T ⟶ X₂}
  {a₁ : X₁ ⟶ Y} {a₂ : X₂ ⟶ Y}

/-- The morphism to `X₁ ×_Y X₂` given by an open immersion to `X₁` and a morphism to `X₂`, with `X₂`
separated over `Y`, is an immersion. -/
private theorem isImmersion_lift (h : e₁ ≫ a₁ = e₂ ≫ a₂) (he₁ : IsOpenImmersion B S hS e₁)
    (ha₂ : IsSeparated B S hS a₂) : IsImmersion B S hS (pullback.lift e₁ e₂ h) := by
  let m : pullback (e₁ ≫ a₁) a₂ ⟶ pullback a₁ a₂ :=
    pullback.map _ _ _ _ e₁ (𝟙 X₂) (𝟙 Y) (Category.comp_id _) (by simp)
  have hm₁ : m ≫ pullback.fst a₁ a₂ = pullback.fst (e₁ ≫ a₁) a₂ ≫ e₁ := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd a₁ a₂ = pullback.snd (e₁ ≫ a₁) a₂ :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have sq : IsPullback m (pullback.fst (e₁ ≫ a₁) a₂) (pullback.fst a₁ a₂) e₁ :=
    .of_right (hm₂ ▸ (IsPullback.of_hasPullback (e₁ ≫ a₁) a₂).flip) hm₁
      (IsPullback.of_hasPullback a₁ a₂).flip
  have hm : IsOpenImmersion B S hS m := (MorphismProperty.relative_isStableUnderBaseChange
    ((@AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u}).inverseImage
      (BigFppfOver.toScheme B S hS))).of_isPullback sq.flip he₁
  have hΓ := isClosedImmersion_of_isSeparated_of_section B S hS (pullback.fst (e₁ ≫ a₁) a₂)
    (isSeparated_pullbackFst B S hS (e₁ ≫ a₁) ha₂)
    (pullback.lift (𝟙 T) e₂ (by rw [Category.id_comp, h])) (pullback.lift_fst _ _ _)
  rw [show pullback.lift e₁ e₂ h = pullback.lift (𝟙 T) e₂ (by rw [Category.id_comp, h]) ≫ m from
    pullback.hom_ext (by simp [hm₁]) (by simp [hm₂])]
  exact isImmersion_comp B S hS _ _ (isImmersion_of_isClosedImmersion B S hS hΓ)
    (isImmersion_of_isOpenImmersion B S hS hm)

/-- Let `T ⟶ X₁ ×_Y X₂` be given by an open immersion to `X₁` and a morphism to `X₂`, with `X₂`
separated over `Y`.  If its composite with a separated morphism `q` is proper, then it is a closed
immersion. -/
private theorem isClosedImmersion_lift_of_isProper (hT : IsAlgebraicSpace B S hS T)
    (hX₁ : IsAlgebraicSpace B S hS X₁) (hX₂ : IsAlgebraicSpace B S hS X₂)
    (hY : IsAlgebraicSpace B S hS Y) {Q : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hQ : IsAlgebraicSpace B S hS Q) (h : e₁ ≫ a₁ = e₂ ≫ a₂) (he₁ : IsOpenImmersion B S hS e₁)
    (ha₂ : IsSeparated B S hS a₂) {q : pullback a₁ a₂ ⟶ Q} (hq : IsSeparated B S hS q)
    (hp : IsProper B S hS (pullback.lift e₁ e₂ h ≫ q)) :
    IsClosedImmersion B S hS (pullback.lift e₁ e₂ h) := by
  have hP := isAlgebraicSpace_pullback B S hS a₁ a₂ hX₁ hX₂ hY
  have hcl := isClosedMap_pointsMap_of_pullback_fst_id B S hS (pullback.lift e₁ e₂ h)
    ((isProper_of_comp_of_isSeparated B S hS hT hP hQ _ q hp hq).2.2 (pullback a₁ a₂) hP (𝟙 _))
  let := pointTopology B S hS T
  let := pointTopology B S hS (pullback a₁ a₂)
  exact (isClosedImmersion_iff_isClosed_range_pointsMap B S hS hP _
    (isImmersion_lift h he₁ ha₂)).2 (by simpa using hcl Set.univ isClosed_univ)

end Lift

section Glue

variable {Z X₁ X₂ Y : AlgebraicSpaces B S hS}

/-- Let `Z` be a closed subspace of `X₁ ×_Y X₂`, `d : Z' ⟶ Z` a proper morphism and `X₁'`, `X₂'`
algebraic spaces over `X₁`, `X₂` that are separated over `Y`.  If `Z'` is an open subspace of `X₁'`
and has a morphism to `X₂'` over `Z ⟶ X₂`, then it is a closed subspace of `X₁' ×_Y X₂'`. -/
private theorem isClosedImmersion_lift_of_isProper_of_isClosedImmersion_lift
    {Z' X₁' X₂' : AlgebraicSpaces B S hS} {f₁ : X₁ ⟶ Y} {f₂ : X₂ ⟶ Y} {p₁ : Z ⟶ X₁} {p₂ : Z ⟶ X₂}
    {h : p₁.hom ≫ f₁.hom = p₂.hom ≫ f₂.hom}
    (hp : IsClosedImmersion B S hS (pullback.lift p₁.hom p₂.hom h)) {b₁ : X₁' ⟶ X₁} {b₂ : X₂' ⟶ X₂}
    {d : Z' ⟶ Z} {e₁ : Z' ⟶ X₁'} {e₂ : Z' ⟶ X₂'} (hd : IsProper B S hS d.hom)
    (he₁ : IsOpenImmersion B S hS e₁.hom) (h₁ : e₁ ≫ b₁ = d ≫ p₁) (h₂ : e₂ ≫ b₂ = d ≫ p₂)
    (hq₁ : IsSeparated B S hS (b₁ ≫ f₁).hom) (hq₂ : IsSeparated B S hS (b₂ ≫ f₂).hom)
    (h' : e₁.hom ≫ (b₁ ≫ f₁).hom = e₂.hom ≫ (b₂ ≫ f₂).hom) :
    IsClosedImmersion B S hS (pullback.lift e₁.hom e₂.hom h') := by
  have hP := isAlgebraicSpace_pullback B S hS f₁.hom f₂.hom X₁.2 X₂.2 Y.2
  let q : pullback (b₁ ≫ f₁).hom (b₂ ≫ f₂).hom ⟶ pullback f₁.hom f₂.hom :=
    pullback.map _ _ _ _ b₁.hom b₂.hom (𝟙 Y.1) (Category.comp_id _) (Category.comp_id _)
  have hq : IsSeparated B S hS q := by
    refine isSeparated_of_comp B S hS q (pullback.fst f₁.hom f₂.hom ≫ f₁.hom) ?_
    rw [pullback.lift_fst_assoc, Category.assoc]
    exact isSeparated_comp B S hS _ _
      (isSeparated_pullbackFst B S hS (b₁ ≫ f₁).hom hq₂) hq₁
  refine isClosedImmersion_lift_of_isProper Z'.2 X₁'.2 X₂'.2 Y.2 hP h' he₁ hq₂ hq ?_
  rw [show pullback.lift e₁.hom e₂.hom h' ≫ q = d.hom ≫ pullback.lift p₁.hom p₂.hom h from
    pullback.hom_ext
      (by simpa [q] using congrArg InducedCategory.Hom.hom h₁)
      (by simpa [q] using congrArg InducedCategory.Hom.hom h₂)]
  exact isProper_comp B S hS Z'.2 Z.2 hP _ _ hd (isProper_of_isClosedImmersion B S hS Z.2 hP _ hp)

/-- Let `X₁`, `X₂` be separated and of finite type over `Y`, with `Y` quasi-compact and
quasi-separated, and `Z` an open subspace of `X₁` and of `X₂` that is closed in `X₁ ×_Y X₂` and
contains a scheme-theoretically dense subspace of `X₁`.  Then the algebraic space glued from `X₁`
and `X₂` along `Z` is separated and of finite type over `Y`. -/
private theorem exists_isSeparated_isFiniteType_of_isClosedImmersion_lift
    (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1) {q₁ : X₁ ⟶ Y} {q₂ : X₂ ⟶ Y} {e₁ : Z ⟶ X₁}
    {e₂ : Z ⟶ X₂} (he₁ : IsOpenImmersion B S hS e₁.hom) (he₂ : IsOpenImmersion B S hS e₂.hom)
    (hq₁ : IsFiniteType B S hS q₁.hom) (hq₁' : IsSeparated B S hS q₁.hom)
    (hq₂ : IsFiniteType B S hS q₂.hom) (hq₂' : IsSeparated B S hS q₂.hom)
    (h : e₁ ≫ q₁ = e₂ ≫ q₂) (h' : e₁.hom ≫ q₁.hom = e₂.hom ≫ q₂.hom)
    (hcl : IsClosedImmersion B S hS (pullback.lift e₁.hom e₂.hom h')) {D : Subfunctor X₁.1}
    (hD : IsSchemeTheoreticallyDense B S hS D) (hDe : D ≤ Subfunctor.range e₁.hom) :
    ∃ (W : AlgebraicSpaces B S hS) (i₁ : X₁ ⟶ W) (i₂ : X₂ ⟶ W) (g : W ⟶ Y),
      IsOpenImmersion B S hS i₁.hom ∧ IsOpenImmersion B S hS i₂.hom ∧ IsSeparated B S hS g.hom ∧
        IsFiniteType B S hS g.hom ∧ i₁ ≫ g = q₁ ∧ i₂ ≫ g = q₂ ∧ e₁ ≫ i₁ = e₂ ≫ i₂ := by
  obtain ⟨W, i₁, i₂, hpo, hi₁, hi₂, V, ε, hε, hsq⟩ :=
    exists_isPushout_isOpenImmersion_of_isOpenImmersion e₁ e₂ he₁ he₂
  have h₁ := hpo.inl_desc _ _ h
  have h₂ := hpo.inr_desc _ _ h
  have hg : IsFiniteType B S hS (i₁ ≫ hpo.desc q₁ q₂ h).hom := by rwa [h₁]
  refine ⟨W, i₁, i₂, hpo.desc _ _ h, hi₁, hi₂,
    isSeparated_of_isPullback_of_isClosedImmersion_lift
      (isPullback_of_isClosedImmersion_lift hpo.w he₁ hi₂ _ h₁ h₂ h' hcl D hD hDe) hi₁ ε hε hsq
      _ h₁ h₂ hq₁' hq₂' h' hcl,
    isFiniteType_of_isElementaryDistinguishedSquare hsq _ hYqc hYqs ?_ hg,
    h₁, h₂, hpo.w⟩
  have heq : V.ι ≫ (hpo.desc _ _ h).hom = ε.inv ≫ q₂.hom := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hε]
    exact congrArg InducedCategory.Hom.hom h₂
  rw [heq]
  exact isFiniteType_comp' B S hS _ _ X₂.2 Y.2
    (isFiniteType_of_isClosedImmersion B S hS _ (isClosedImmersion_of_isIso B S hS _)) hq₂

end Glue

/-! ### Two blowups that glue -/

/-- Let `Y`, `X₁`, `X₂` and `U` be as in
`exists_isAdmissibleBlowup_isOpenImmersion_of_isOpenImmersion`. There are blowups `X₁'` of `X₁` and
`X₂'` of `X₂` in closed subspaces that do not meet `U` and an open subspace `Z` of both that
contains `U` and is closed in `X₁' ×_Y X₂'`. -/
private theorem exists_isAdmissibleBlowup_isClosedImmersion_lift
    {Y U X₁ X₂ : AlgebraicSpaces B S hS}
    {f₁ : X₁ ⟶ Y} {f₂ : X₂ ⟶ Y} {j₁ : U ⟶ X₁} {j₂ : U ⟶ X₂}
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1)
    (hj₁ : IsOpenImmersion B S hS j₁.hom) (hj₂ : IsOpenImmersion B S hS j₂.hom)
    (hj : j₁ ≫ f₁ = j₂ ≫ f₂) (hUft : IsFiniteType B S hS (j₁ ≫ f₁).hom)
    (hX₁ft : IsFiniteType B S hS f₁.hom) (hX₁sep : IsSeparated B S hS f₁.hom)
    (hX₂ft : IsFiniteType B S hS f₂.hom) (hX₂sep : IsSeparated B S hS f₂.hom) :
    ∃ (X₁' X₂' Z : AlgebraicSpaces B S hS) (b₁ : X₁' ⟶ X₁) (b₂ : X₂' ⟶ X₂) (e₁ : Z ⟶ X₁')
      (e₂ : Z ⟶ X₂') (v : U ⟶ Z) (h : e₁.hom ≫ (b₁ ≫ f₁).hom = e₂.hom ≫ (b₂ ≫ f₂).hom),
      IsAdmissibleBlowup B S hS (openRange j₁ hj₁) b₁ ∧
        IsAdmissibleBlowup B S hS (openRange j₂ hj₂) b₂ ∧ IsOpenImmersion B S hS e₁.hom ∧
          IsOpenImmersion B S hS e₂.hom ∧
            IsClosedImmersion B S hS (pullback.lift e₁.hom e₂.hom h) ∧ (v ≫ e₁) ≫ b₁ = j₁ ∧
              (v ≫ e₂) ≫ b₂ = j₂ ∧
                IsSchemeTheoreticallyDense B S hS ((Subfunctor.range j₁.hom).preimage b₁.hom) := by
  have hqc {V : AlgebraicSpaces B S hS} {f : V ⟶ Y} (hf : IsFiniteType B S hS f.hom) :=
    isQuasiCompactSpace_source_of_isQuasiCompact B S hS Y.2 hYqc hf.2
  have hqs {V : AlgebraicSpaces B S hS} {f : V ⟶ Y} (hf : IsSeparated B S hS f.hom) :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS V.2 hYqs
      (isQuasiSeparated_of_isSeparated B S hS hf)
  obtain ⟨Z, p₁, p₂, s, h, hp, hs₁, hs₂, hp₁, hp₂⟩ := exists_isClosedImmersion_lift (hqs hX₁sep)
    (hqs hX₂sep) (hqc hUft) hj₁ hj₂ hj hX₁sep hX₂sep
  obtain ⟨⟨hp₁ft, hp₁sep⟩, hp₂ft, hp₂sep⟩ :=
    isFiniteType_and_isSeparated_of_isClosedImmersion_lift hp hX₁ft hX₁sep hX₂ft hX₂sep
  obtain ⟨K₁, hK₁, hUK₁, H₁⟩ := exists_forall_isBlowupAlong_sum_exists_isAdmissibleBlowup
    (hqc hX₁ft) (hqs hX₁sep) hj₁ (hqc hUft) hp₁ft hp₁sep hp₁ hs₁
  obtain ⟨K₂, hK₂, hUK₂, H₂⟩ := exists_forall_isBlowupAlong_sum_exists_isAdmissibleBlowup
    (hqc hX₂ft) (hqs hX₂sep) hj₂ (hqc hUft) hp₂ft hp₂sep hp₂ hs₂
  obtain ⟨Z', d, hd⟩ := exists_isBlowupAlong (sumClosedSubspaces B S hS Z K₁ K₂)
  obtain ⟨X₁', b₁, e₁, hb₁, he₁, h₁, hD⟩ := H₁ K₂ hK₂ hUK₂ d hd
  obtain ⟨X₂', b₂, e₂, hb₂, he₂, h₂, -⟩ :=
    H₂ K₁ hK₁ hUK₁ d (sumClosedSubspaces_comm Z K₁ K₂ ▸ hd)
  obtain ⟨v, hv⟩ := exists_lift_of_disjoint hd s (hs₁ ▸ mono_of_isOpenImmersion B S hS _ hj₁)
    (by rw [subspacePointSet_sumClosedSubspaces]; exact Disjoint.union_right hUK₁ hUK₂)
  have hw : e₁ ≫ b₁ ≫ f₁ = e₂ ≫ b₂ ≫ f₂ := by
    rw [reassoc_of% h₁, reassoc_of% h₂, (ObjectProperty.hom_ext _ h : p₁ ≫ f₁ = p₂ ≫ f₂)]
  exact ⟨X₁', X₂', Z', b₁, b₂, e₁, e₂, v, congrArg InducedCategory.Hom.hom hw, hb₁, hb₂, he₁, he₂,
    isClosedImmersion_lift_of_isProper_of_isClosedImmersion_lift hp
      (isProper_of_isBlowupAlong_sumClosedSubspaces hK₁ hK₂ hd) he₁ h₁ h₂
      (isSeparated_comp B S hS _ _ hb₁.isProper.1 hX₁sep)
      (isSeparated_comp B S hS _ _ hb₂.isProper.1 hX₂sep) _,
    by rw [Category.assoc, h₁, reassoc_of% hv, hs₁],
    by rw [Category.assoc, h₂, reassoc_of% hv, hs₂], hD⟩

/-- Let `Y` be a quasi-compact and quasi-separated algebraic space, `X₁`, `X₂` separated and of
finite type over `Y` and `U` an open subspace of `X₁` and of `X₂` over `Y` that is of finite type
over `Y`.  There are blowups `X₁'` of `X₁` and `X₂'` of `X₂` in closed subspaces of finite
presentation that do not meet `U` and an algebraic space `X` separated and of finite type over `Y`
with open immersions of `X₁'` and `X₂'` over `Y` that agree on `U`. -/
@[stacks 088Q]
theorem exists_isAdmissibleBlowup_isOpenImmersion_of_isOpenImmersion
    {Y U X₁ X₂ : AlgebraicSpaces B S hS}
    (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) (j₁ : U ⟶ X₁) (j₂ : U ⟶ X₂)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1)
    (hj₁ : IsOpenImmersion B S hS j₁.hom) (hj₂ : IsOpenImmersion B S hS j₂.hom)
    (hj : j₁ ≫ f₁ = j₂ ≫ f₂)
    (hUft : IsFiniteType B S hS (j₁ ≫ f₁).hom)
    (hX₁ft : IsFiniteType B S hS f₁.hom) (hX₁sep : IsSeparated B S hS f₁.hom)
    (hX₂ft : IsFiniteType B S hS f₂.hom) (hX₂sep : IsSeparated B S hS f₂.hom) :
    ∃ (X₁' X₂' X : AlgebraicSpaces B S hS) (b₁ : X₁' ⟶ X₁) (b₂ : X₂' ⟶ X₂)
      (i₁ : X₁' ⟶ X) (i₂ : X₂' ⟶ X) (g : X ⟶ Y) (u₁ : U ⟶ X₁') (u₂ : U ⟶ X₂'),
      IsAdmissibleBlowup B S hS ⟨Subfunctor.range j₁.hom, @isOpenSubspace_range_of_open B S hS
        _ _ j₁.hom (mono_of_isOpenImmersion B S hS _ hj₁) U.2 hj₁⟩ b₁ ∧
      IsAdmissibleBlowup B S hS ⟨Subfunctor.range j₂.hom, @isOpenSubspace_range_of_open B S hS
        _ _ j₂.hom (mono_of_isOpenImmersion B S hS _ hj₂) U.2 hj₂⟩ b₂ ∧
      IsOpenImmersion B S hS i₁.hom ∧ IsOpenImmersion B S hS i₂.hom ∧
      IsSeparated B S hS g.hom ∧ IsFiniteType B S hS g.hom ∧
      i₁ ≫ g = b₁ ≫ f₁ ∧ i₂ ≫ g = b₂ ≫ f₂ ∧
      u₁ ≫ b₁ = j₁ ∧ u₂ ≫ b₂ = j₂ ∧ u₁ ≫ i₁ = u₂ ≫ i₂ ∧
      IsOpenImmersion B S hS u₁.hom ∧ IsOpenImmersion B S hS u₂.hom := by
  obtain ⟨X₁', X₂', Z, b₁, b₂, e₁, e₂, v, h, hb₁, hb₂, he₁, he₂, hcl, hv₁, hv₂, hD⟩ :=
    exists_isAdmissibleBlowup_isClosedImmersion_lift hYqc hYqs hj₁ hj₂ hj hUft hX₁ft hX₁sep
      hX₂ft hX₂sep
  obtain ⟨hu₁, hr⟩ := isOpenImmersion_and_preimage_range_eq hj₁ hb₁ hv₁
  obtain ⟨X, i₁, i₂, g, hi₁, hi₂, hg, hg', hg₁, hg₂, hi⟩ :=
    exists_isSeparated_isFiniteType_of_isClosedImmersion_lift hYqc hYqs he₁ he₂
      (isFiniteType_comp' B S hS _ _ X₁.2 Y.2 hb₁.isProper.2.1 hX₁ft)
      (isSeparated_comp B S hS _ _ hb₁.isProper.1 hX₁sep)
      (isFiniteType_comp' B S hS _ _ X₂.2 Y.2 hb₂.isProper.2.1 hX₂ft)
      (isSeparated_comp B S hS _ _ hb₂.isProper.1 hX₂sep) (ObjectProperty.hom_ext _ h) h hcl hD
      (hr ▸ Subfunctor.range_comp_le v.hom e₁.hom)
  exact ⟨X₁', X₂', X, b₁, b₂, i₁, i₂, g, v ≫ e₁, v ≫ e₂, hb₁, hb₂, hi₁, hi₂, hg, hg', hg₁, hg₂, hv₁,
    hv₂, by rw [Category.assoc, hi, Category.assoc], hu₁,
    (isOpenImmersion_and_preimage_range_eq hj₂ hb₂ hv₂).1⟩

end AlgebraicGeometry.Space
