/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Fibres/DimensionBaseChange.lean,
DimensionFieldFibre.lean, DimensionLowerSemicontinuity.lean,
DimensionUpperSemicontinuity.lean
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/FiniteDenseOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FibreDimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.DimensionSemicontinuity
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RelativeDimension

/-!
# The dimension of the fibres of a morphism of algebraic spaces

## Main results

* `fiberDimension_eq_dimension_pullback`: the fibre dimension of a morphism of finite type at a
  point is the dimension of the fibre over a field-valued point representing it, and is finite.
* `fiberDimension_pullback_snd`: the fibre dimension commutes with base change.
* `fiberDimension_yoneda_map_class`: for a morphism of schemes it is the dimension of the
  scheme-theoretic fibre.
* `upperSemicontinuous_fiberDimension`: the fibre dimension of a proper morphism is upper
  semicontinuous on the target.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0D4M, 0D4N, 0D4Q
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The fibre of a morphism to a scheme with one point has the dimension of the source. -/
private theorem topologicalKrullDim_fiber_of_subsingleton {X Y : Scheme.{u}} [Subsingleton Y]
    (f : X ⟶ Y) (y : Y) : topologicalKrullDim (f.fiber y) = topologicalKrullDim X :=
  have h : f ⁻¹' {y} = Set.univ := Set.eq_univ_of_forall fun x ↦ Subsingleton.elim (f x) y
  IsHomeomorph.topologicalKrullDim_eq _ (((f.fiberHomeo y).trans (Homeomorph.setCongr h)).trans
    (Homeomorph.Set.univ X)).isHomeomorph

namespace Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### The fibre over a field-valued point -/

section

variable (f : X ⟶ Y) (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)

/-- The relative dimension of `f` at a point of the fibre over `p` is the dimension of the fibre at
that point. -/
private theorem hasRelativeDimensionAt_snd_iff (hf : IsLocallyOfFiniteType B S hS f)
    (p : FieldValuedPoint B S hS Y)
    (w : points B S hS (pullback (yonedaEquiv.symm p.value) f)) (e : ℕ∞) :
    HasRelativeDimensionAt e B S hS f
        (pointsMap B S hS _ (pullback.snd (yonedaEquiv.symm p.value) f) w) ↔
      dimensionAtPoint B S hS (pullback (yonedaEquiv.symm p.value) f)
        (isAlgebraicSpace_pullback B S hS (yonedaEquiv.symm p.value) f
          (isAlgebraicSpace_yoneda B S hS (p.siteObject B S hS Y)) hX hY) w = (e : WithBot ℕ∞) :=
  (hasRelativeDimensionAt_iff_of_isPullback B S hS (IsPullback.of_hasPullback _ f).flip hX
    (isAlgebraicSpace_yoneda B S hS (p.siteObject B S hS Y)) hY hf w e).trans
  (relativeDimensionAt_fieldTarget_iff_dimensionAtPoint B S hS _ (fieldPointOfYoneda B S hS p)
    (pullback.fst _ f) w e)

/-- The fibre dimension at the point represented by `p` is the dimension of the fibre over `p`. -/
private theorem fiberDimension_class_eq_dimension_pullback (hf : IsLocallyOfFiniteType B S hS f)
    (p : FieldValuedPoint B S hS Y) :
    fiberDimension B S hS f (p.class B S hS Y) =
      dimension B S hS (pullback (yonedaEquiv.symm p.value) f)
        (isAlgebraicSpace_pullback B S hS (yonedaEquiv.symm p.value) f
          (isAlgebraicSpace_yoneda B S hS (p.siteObject B S hS Y)) hX hY) := by
  have hT := isAlgebraicSpace_yoneda B S hS (p.siteObject B S hS Y)
  have hP := isAlgebraicSpace_pullback B S hS (yonedaEquiv.symm p.value) f hT hX hY
  refine le_antisymm (sInf_le fun x hx ↦ ?_) (le_sInf fun d hd ↦ iSup_le fun w ↦ ?_)
  · obtain ⟨w, -, rfl⟩ := exists_point_of_isPullback B S hS
      (isPullback_homMk B S hS hT hX hY hP (IsPullback.of_hasPullback _ f))
      ((fieldPointOfYoneda B S hS p).class B S hS _) x
      ((FieldValuedPoint.pointsMap_eq_class B S hS p _).trans hx.symm)
    have h := WithBot.coe_unbot _ (dimensionAtPoint_ne_bot B S hS _ hP w)
    exact ⟨_, (hasRelativeDimensionAt_snd_iff B S hS f hX hY hf p w _).2 h.symm,
      h.trans_le (le_iSup (dimensionAtPoint B S hS _ hP) w)⟩
  · obtain ⟨e, he, hed⟩ := hd (pointsMap B S hS _ (pullback.snd _ f) w) (by
      rw [← pointsMap_apply_comm B S hS pullback.condition w]
      exact FieldValuedPoint.pointsMap_eq_class B S hS p _)
    exact ((hasRelativeDimensionAt_snd_iff B S hS f hX hY hf p w e).1 he).trans_le hed

/-- The dimension of the fibre of a morphism of finite type over a field-valued point is finite. -/
private theorem dimension_pullback_ne_top (hf : IsFiniteType B S hS f)
    (p : FieldValuedPoint B S hS Y) :
    dimension B S hS (pullback (yonedaEquiv.symm p.value) f)
        (isAlgebraicSpace_pullback B S hS (yonedaEquiv.symm p.value) f
          (isAlgebraicSpace_yoneda B S hS (p.siteObject B S hS Y)) hX hY) ≠ ⊤ := by
  let T := p.siteObject B S hS Y
  let a : yoneda.obj T ⟶ Y := yonedaEquiv.symm p.value
  have hT := isAlgebraicSpace_yoneda B S hS T
  have hP := isAlgebraicSpace_pullback B S hS a f hT hX hY
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj T) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of p.carrier)))
  have : Subsingleton ((BigFppfOver.toScheme B S hS).obj T) :=
    inferInstanceAs (Subsingleton (Spec (CommRingCat.of p.carrier)))
  obtain ⟨U, q, hU, hqs, hq⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS (pullback a f) hP).mp
      (hf.2 _ hT (isQuasiCompactSpace_yoneda_of_isAffine B S hS T ‹_›) a)
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj U) := hU
  have hfst : IsLocallyOfFiniteType B S hS (pullback.fst a f) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := fun ⦃F G : AlgebraicSpaces B S hS⦄ (k : F ⟶ G) ↦ IsLocallyOfFiniteType B S hS k.hom)
      (isPullback_homMk B S hS hT hX hY hP (IsPullback.of_hasPullback a f)).flip hf.1
  obtain ⟨h, hh⟩ := yoneda.map_surjective (q ≫ pullback.fst a f)
  have : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map h) :=
    hfst U T q (𝟙 _) h (presheaf_etale_of_isEtale B S hS hq) (presheaf_etale_id B S hS T)
      (by rw [hh, Category.comp_id])
  obtain ⟨n, hn⟩ := exists_topologicalKrullDim_fiber_le ((BigFppfOver.toScheme B S hS).map h)
  have hb := (topologicalKrullDim_fiber_of_subsingleton ((BigFppfOver.toScheme B S hS).map h)
    (IsLocalRing.closedPoint p.carrier)).ge.trans (hn _)
  rw [← dimension_yoneda_eq_topologicalKrullDim B S hS U,
    dimension_eq_of_isEtale_of_isSurjective B S hS (isAlgebraicSpace_yoneda B S hS U) hP q hq
      ((presheafSurjective_iff_isSurjective_yoneda B S hS _ hP U q).mp hqs)] at hb
  exact ne_top_of_le_ne_top (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top n)).ne hb

/-- Let `f` be a morphism of finite type and `p` a field-valued point of its target.  The fibre
dimension of `f` at the point represented by `p` is the dimension of the fibre over `p`, and it is
finite. -/
@[stacks 0D4M]
theorem fiberDimension_eq_dimension_pullback (hf : IsFiniteType B S hS f)
    (p : FieldValuedPoint B S hS Y) :
    fiberDimension B S hS f (p.class B S hS Y) =
      dimension B S hS (pullback (yonedaEquiv.symm p.value) f)
        (isAlgebraicSpace_pullback B S hS (yonedaEquiv.symm p.value) f
          (isAlgebraicSpace_yoneda B S hS (p.siteObject B S hS Y)) hX hY) ∧
      fiberDimension B S hS f (p.class B S hS Y) ≠ ⊤ :=
  have h := fiberDimension_class_eq_dimension_pullback B S hS f hX hY hf.1 p
  ⟨h, h.trans_ne (dimension_pullback_ne_top B S hS f hX hY hf p)⟩

end

/-- The fibre dimension of the base change of a morphism of finite type along `g : Y' ⟶ Y` is the
fibre dimension composed with the map `|Y'| → |Y|`. -/
@[stacks 0D4N]
theorem fiberDimension_pullback_snd {Y' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hY' : IsAlgebraicSpace B S hS Y') (hf : IsFiniteType B S hS f) :
    fiberDimension B S hS (pullback.snd f g) = fiberDimension B S hS f ∘ pointsMap B S hS Y' g := by
  have hP := isAlgebraicSpace_pullback B S hS f g hX hY' hY
  have hfg : IsFiniteType B S hS (pullback.snd f g) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := fun ⦃F G : AlgebraicSpaces B S hS⦄ (k : F ⟶ G) ↦ IsFiniteType B S hS k.hom)
      (isPullback_homMk B S hS hX hY' hY hP (IsPullback.of_hasPullback f g)) hf
  funext y
  obtain ⟨p, rfl⟩ := Quot.exists_rep y
  let a : yoneda.obj (p.siteObject B S hS Y') ⟶ Y' := yonedaEquiv.symm p.value
  have hT := isAlgebraicSpace_yoneda B S hS (p.siteObject B S hS Y')
  have h := (fiberDimension_eq_dimension_pullback B S hS f hX hY hf
    (FieldValuedPoint.map B S hS Y' g p)).1
  rw [show yonedaEquiv.symm (FieldValuedPoint.map B S hS Y' g p).value = a ≫ g from
    (yonedaEquiv_symm_naturality_right (p.siteObject B S hS Y') g p.value).symm] at h
  exact (fiberDimension_eq_dimension_pullback B S hS (pullback.snd f g) hP hY' hfg p).1.trans
    ((dimension_eq_of_iso B S hS (isAlgebraicSpace_pullback B S hS a (pullback.snd f g) hT hP hY')
      (isAlgebraicSpace_pullback B S hS (a ≫ g) f hT hX hY)
      (pullbackSymmetry a (pullback.snd f g) ≪≫ pullbackLeftPullbackSndIso f g a ≪≫
        pullbackSymmetry f (a ≫ g))).trans h.symm)

/-- For a morphism `h` of schemes of finite type, the fibre dimension of the associated morphism of
algebraic spaces at a point is the dimension of the scheme-theoretic fibre of `h`. -/
theorem fiberDimension_yoneda_map_class {U V : BigFppfOver B S hS} (h : U ⟶ V)
    (hft : IsFiniteType B S hS (yoneda.map h)) (p : FieldValuedPoint B S hS (yoneda.obj V)) :
    fiberDimension B S hS (yoneda.map h) (p.class B S hS (yoneda.obj V)) =
      ((BigFppfOver.toScheme B S hS).map h).fiberDimension (schemePoint B S hS V p) := by
  have : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map h) :=
    (holdsOnEveryEtaleChart_yoneda_map_iff B S hS
      LocallyOfFiniteType.isEtaleLocalOnSourceAndTarget h).mp hft.1
  have : Subsingleton ((BigFppfOver.toScheme B S hS).obj (p.siteObject B S hS (yoneda.obj V))) :=
    inferInstanceAs (Subsingleton (Spec (CommRingCat.of p.carrier)))
  have sq := IsPullback.of_hasPullback p.value h
  have hp : yonedaEquiv.symm p.value = yoneda.map p.value :=
    yonedaEquiv.symm_apply_eq.mpr (yonedaEquiv_yoneda_map p.value).symm
  have hsq : IsPullback (yoneda.map (pullback.fst p.value h)) (yoneda.map (pullback.snd p.value h))
      (yonedaEquiv.symm p.value) (yoneda.map h) := hp ▸ sq.map yoneda
  rw [(fiberDimension_eq_dimension_pullback B S hS (yoneda.map h) (isAlgebraicSpace_yoneda B S hS U)
      (isAlgebraicSpace_yoneda B S hS V) hft p).1,
    ← dimension_eq_of_iso B S hS (isAlgebraicSpace_yoneda B S hS (pullback p.value h)) _
      (hsq.isoIsPullback _ _ (IsPullback.of_hasPullback _ _)),
    dimension_yoneda_eq_topologicalKrullDim]
  exact (topologicalKrullDim_fiber_of_subsingleton
    (Y := (BigFppfOver.toScheme B S hS).obj (p.siteObject B S hS (yoneda.obj V)))
    ((BigFppfOver.toScheme B S hS).map (pullback.fst p.value h))
    (IsLocalRing.closedPoint p.carrier)).symm.trans (congrFun
      (Scheme.Hom.fiberDimension_eq_of_isPullback (sq.map (BigFppfOver.toScheme B S hS)).flip) _)

/-! ### Upper semicontinuity -/

/-- The fibre dimension is `⊥` exactly at the points outside the image. -/
theorem fiberDimension_eq_bot_iff (f : X ⟶ Y) (y : points B S hS Y) :
    fiberDimension B S hS f y = ⊥ ↔ y ∉ Set.range (pointsMap B S hS X f) := by
  refine ⟨?_, fun hy ↦ le_antisymm (sInf_le fun x hxy ↦ absurd ⟨x, hxy⟩ hy) bot_le⟩
  rintro h ⟨x, hx⟩
  have h0 : (0 : WithBot ℕ∞) ≤ fiberDimension B S hS f y := le_sInf fun d hd ↦ by
    obtain ⟨e, -, he⟩ := hd x hx
    exact le_trans (by simp) he
  exact (h ▸ h0).not_gt (WithBot.bot_lt_coe 0)

/-- For a closed morphism locally of finite type, the set of points at which the fibre dimension is
at most `n` is open. -/
theorem isOpen_setOf_fiberDimension_le (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsLocallyOfFiniteType B S hS f)
    (hclosed : IsClosedMorphism B S hS f) (n : ℕ) :
    IsOpen {y : points B S hS Y | fiberDimension B S hS f y ≤ (n : WithBot ℕ∞)} := by
  have h : {y : points B S hS Y | fiberDimension B S hS f y ≤ (n : WithBot ℕ∞)}ᶜ =
      pointsMap B S hS X f '' {x : points B S hS X |
        ¬ ∃ d : ℕ∞, d ≤ (n : ℕ∞) ∧ HasRelativeDimensionAt d B S hS f x} := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_image]
    rw [fiberDimension_le_iff]
    refine ⟨fun hy ↦ ?_, ?_⟩
    · obtain ⟨x, hx⟩ := not_forall.mp hy
      obtain ⟨hxy, hx⟩ := not_imp.mp hx
      exact ⟨x, fun ⟨d, hdn, hd⟩ ↦ hx ⟨d, hd, WithBot.coe_le_coe.mpr hdn⟩, hxy⟩
    · rintro ⟨x, hx, hxy⟩ hall
      obtain ⟨e, he, hen⟩ := hall x hxy
      exact hx ⟨e, WithBot.coe_le_coe.mp hen, he⟩
  rw [← isClosed_compl_iff, h]
  exact hclosed _ (isOpen_setOf_hasRelativeDimensionAt_le B S hS hX hY f hf n).isClosed_compl

/-- The fibre dimension of a proper morphism is upper semicontinuous on the target. -/
@[stacks 0D4Q]
theorem upperSemicontinuous_fiberDimension (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsProper B S hS f) :
    UpperSemicontinuous (fiberDimension B S hS f) := by
  obtain ⟨-, ⟨hft, -⟩, huc⟩ := hf
  have hclosed := isClosed_of_universallyClosed B S hS hY f huc
  intro y b hb
  have h : IsOpen {z | fiberDimension B S hS f z ≤ fiberDimension B S hS f y} := by
    cases hd : fiberDimension B S hS f y with
    | bot =>
      convert hclosed.isClosed_range.isOpen_compl using 1
      exact Set.ext fun z ↦ le_bot_iff.trans (fiberDimension_eq_bot_iff B S hS f z)
    | coe d =>
      cases d with
      | top => exact absurd (hd ▸ hb) not_top_lt
      | coe n => exact isOpen_setOf_fiberDimension_le B S hS hX hY f hft hclosed n
  filter_upwards [h.mem_nhds (le_refl (fiberDimension B S hS f y))] with z hz using hz.trans_lt hb

/-- A morphism locally of finite type and of relative dimension at most `0` is locally
quasi-finite. -/
theorem isLocallyQuasiFinite_of_hasRelativeDimensionLE_zero (f : X ⟶ Y)
    (hlft : IsLocallyOfFiniteType B S hS f) (hdim : HasRelativeDimensionLE 0 B S hS f) :
    IsLocallyQuasiFinite B S hS f :=
  (isLocallyQuasiFinite_iff_forall_hasRelativeDimensionAt_zero B S hS f hlft).2 fun x ↦ by
    obtain ⟨e, he, h⟩ := hdim x
    simpa [Nat.le_zero.mp he] using h

end Space

end AlgebraicGeometry
