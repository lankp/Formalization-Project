/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/OpenImmersionFromDenseOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.OpenImmersionFppfLocalAtTarget
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FibreDimension
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RelativeDimensionDenseOpen
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedBaseChangeSquare
public import SchemeTheory.MoreOnFlatness.ExtendingFromOpen.OpenImmersion

/-!
# Open immersions from a dense open subspace

## Main results

* `isOpenImmersion_of_isIso_pullback_snd`: a separated flat morphism locally of finite type which is
  an isomorphism over a scheme-theoretically dense open subspace with quasi-compact inclusion is an
  open immersion.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0879
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- If one fibre product of `f` and `g` has an isomorphism as second projection, so has any other.
-/
private theorem isIso_snd_of_isPullback_of_isIso {C : Type*} [Category* C] {P Q A B D : C}
    {fst : P ⟶ A} {snd : P ⟶ B} {fst' : Q ⟶ A} {snd' : Q ⟶ B} {f : A ⟶ D} {g : B ⟶ D}
    (h : IsPullback fst snd f g) (h' : IsPullback fst' snd' f g) [IsIso snd'] : IsIso snd := by
  rw [← h.isoIsPullback_hom_snd _ _ h']
  infer_instance

/-- A flat morphism locally of finite type which is an isomorphism over a scheme-theoretically dense
open subspace with quasi-compact inclusion is locally quasi-finite. -/
private theorem isLocallyQuasiFinite_of_isIso_pullback_snd (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (V : Subfunctor Y) (hV : IsOpenSubspace B S hS V)
    (hlft : IsLocallyOfFiniteType B S hS f) (hflat : IsFlat B S hS f)
    [IsIso (pullback.snd f V.ι)] (hVqc : IsQuasiCompact B S hS V.ι)
    (hVdense : IsSchemeTheoreticallyDense B S hS V) : IsLocallyQuasiFinite B S hS f := by
  have hqf : IsLocallyQuasiFinite B S hS (pullback.snd f V.ι) :=
    isLocallyQuasiFinite_of_isImmersion B S hS _
      (isImmersion_of_isOpenImmersion B S hS (isOpenImmersion_of_isIso B S hS _))
  have hft : IsLocallyOfFiniteType B S hS (pullback.snd f V.ι) :=
    fun U W a b h ha hb hcomm ↦ (hqf U W a b h ha hb hcomm).1
  refine isLocallyQuasiFinite_of_hasRelativeDimensionLE_zero B S hS f hlft
    (relativeDimensionLE_of_dense_open B S hS hX hY f V hV
      (dense_range_pointsMap_ι_of_isSchemeTheoreticallyDense B S hS hY V hV hVdense) hflat hlft 0
      (fun x ↦ ⟨0, le_rfl, ?_⟩) (.inr hVqc))
  exact (isLocallyQuasiFinite_iff_forall_hasRelativeDimensionAt_zero B S hS _ hft).mp hqf x

/-- Let `j` be the base change of `f` to an étale chart `b` of `Y`.  If `f` is an isomorphism over
the open subspace `V`, then `j` is an isomorphism over the open subscheme cut out by `V`. -/
private theorem isIso_morphismRestrict_chartOpenOfOpenSubspace {f : X ⟶ Y} (V : Subfunctor Y)
    (hV : IsOpenSubspace B S hS V) [IsIso (pullback.snd f V.ι)] (U : SmallEtale B S hS Y)
    {P : BigFppfOver B S hS} {j : P ⟶ U.obj.left} {a : yoneda.obj P ⟶ X}
    (sq : IsPullback a (yoneda.map j) f U.obj.hom) :
    IsIso ((BigFppfOver.toScheme B S hS).map j ∣_ chartOpenOfOpenSubspace B S hS V hV U) := by
  let k := hV.2.rep.snd U.obj.hom
  have : AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map k) :=
    hV.2.property_snd U.obj.hom
  have hsq := IsPullback.of_hasPullback j k
  have : IsIso (pullback.snd j k) := by
    have h := (hsq.map yoneda).paste_horiz sq
    rw [← (hV.2.rep.isPullback U.obj.hom).w] at h
    have : IsIso (yoneda.map (pullback.snd j k)) := isIso_snd_of_isPullback_of_isIso h
      ((IsPullback.of_hasPullback (pullback.snd f V.ι) (hV.2.rep.fst U.obj.hom)).paste_horiz
        (IsPullback.of_hasPullback f V.ι))
    exact Yoneda.fullyFaithful.isIso_of_isIso_map _
  have : IsIso (pullback.snd ((BigFppfOver.toScheme B S hS).map j)
      ((BigFppfOver.toScheme B S hS).map k)) :=
    isIso_snd_of_isPullback_of_isIso (IsPullback.of_hasPullback _ _)
      (hsq.map (BigFppfOver.toScheme B S hS))
  rw [← opensRange_snd_eq_chartOpenOfOpenSubspace B S hS V hV U]
  exact (Arrow.isIso_hom_iff_isIso_of_isIso (morphismRestrictOpensRange
    ((BigFppfOver.toScheme B S hS).map j) ((BigFppfOver.toScheme B S hS).map k)).hom).mpr ‹_›

/-- Let `f : X ⟶ Y` be a separated and flat morphism locally of finite type and `V ⊆ Y` a
scheme-theoretically dense open subspace with quasi-compact inclusion.  If `f` is an isomorphism
over `V`, then `f` is an open immersion. -/
@[stacks 0879]
theorem isOpenImmersion_of_isIso_pullback_snd (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (V : Subfunctor Y) (hV : IsOpenSubspace B S hS V)
    (hsep : IsSeparated B S hS f) (hlft : IsLocallyOfFiniteType B S hS f)
    (hflat : IsFlat B S hS f) (hiso : IsIso (pullback.snd f V.ι)) (hVqc : IsQuasiCompact B S hS V.ι)
    (hVdense : IsSchemeTheoreticallyDense B S hS V) : IsOpenImmersion B S hS f := by
  obtain ⟨U, b, hb, hbe⟩ := hY.exists_atlas
  have hqf := isLocallyQuasiFinite_of_isIso_pullback_snd B S hS hX hY f V hV hlft hflat hVqc hVdense
  obtain ⟨P, j, a, hpb⟩ :=
    relativelyRepresentable_of_isLocallyQuasiFinite_isSeparated B S hS f hX hY hqf hsep b
  have hU := isAlgebraicSpace_yoneda B S hS U
  have sq := isPullback_homMk B S hS hX hU hY (isAlgebraicSpace_yoneda B S hS P) hpb
  have : (MorphismProperty.inverseImage (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf.IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have ha := MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb.flip hbe
  have : AlgebraicGeometry.Flat ((BigFppfOver.toScheme B S hS).map j) :=
    hflat P U a b j ha hbe hpb.w.symm
  have : AlgebraicGeometry.LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map j) :=
    hlft P U a b j ha hbe hpb.w.symm
  have : AlgebraicGeometry.IsSeparated ((BigFppfOver.toScheme B S hS).map j) :=
    (isSeparated_yoneda_map_iff B S hS j).mp
      (isSeparated_of_isPullback_algebraicSpaces B S hS sq hsep)
  let W : SmallEtale B S hS Y := ⟨CostructuredArrow.mk b, hbe⟩
  have := isIso_morphismRestrict_chartOpenOfOpenSubspace B S hS V hV W hpb
  have hj : AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map j) :=
    AlgebraicGeometry.isOpenImmersion_of_isIso_morphismRestrict _
      (chartOpenOfOpenSubspace B S hS V hV W)
      (isRetrocompact_chartOpenOfOpenSubspace B S hS V hV hVqc W)
      (isSchemeTheoreticallyDense_chartOpenOfOpenSubspace B S hS V hV hVdense W)
  have := openImmersion_isLocalAtTarget_fppf.{u, u} B S hS
  refine (prop_iff_pullbackSnd_atlas.{u, u} B S hS (openImmersionProperty B S hS)
    (ObjectProperty.homMk f : (⟨X, hX⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩) hb hbe).2 ?_
  rw [← (IsPullback.of_hasPullback _ _).isoIsPullback_hom_snd _ _ sq]
  exact MorphismProperty.RespectsIso.precomp _ _ _ (isOpenImmersion_yoneda_map B S hS j hj)

end AlgebraicGeometry.Space
