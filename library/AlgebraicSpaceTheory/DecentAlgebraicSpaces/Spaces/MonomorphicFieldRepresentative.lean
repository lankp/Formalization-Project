/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/MonomorphicFieldRepresentative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Monomorphisms
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.SeparatedQuasiFiniteEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFiniteTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiSeparatedAbsolute
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Unramified.Examples.OverField
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.AffineTarget
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleFieldAtlas

/-!
# Monomorphic field-valued representatives of points

## Main results

* `AlgebraicGeometry.Space.exists_mono_yoneda_of_isPullback`: a morphism `h_U ⟶ F` to a sheaf
  factors through a monomorphism `h_{U'} ⟶ F` for every faithfully flat morphism `U ⟶ U'` of finite
  presentation with the same kernel pair
* `Space.hasMonomorphicFieldRepresentative_of_hasEtaleQuasiCompactFieldRepresentative`:
  a point of an algebraic space with a representative `Spec k ⟶ F` such that both projections of
  `Spec k ×_F Spec k` are étale and quasi-compact has a representative that is a monomorphism

## References

* [Stacks Project, Tag 03BM](https://stacks.math.columbia.edu/tag/03BM)
* [Stacks Project, Tag 03JU](https://stacks.math.columbia.edu/tag/03JU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Descending a morphism along the quotient of its kernel pair -/

/-- Let `G` be fully faithful and let `G t, G s` be the kernel pair of `f`. Morphisms `x, y : V ⟶ U`
with `G x ≫ f = G y ≫ f` factor through `(t, s)`. -/
private theorem exists_comp_eq_of_isPullback_map {C D : Type*} [Category C] [Category D]
    (G : C ⥤ D) [G.Full] [G.Faithful] {R U V : C} {Z : D} (t s : R ⟶ U) {f : G.obj U ⟶ Z}
    (hR : IsPullback (G.map t) (G.map s) f f) (x y : V ⟶ U) (h : G.map x ≫ f = G.map y ≫ f) :
    ∃ r : V ⟶ R, r ≫ t = x ∧ r ≫ s = y :=
  ⟨G.preimage (hR.lift _ _ h), G.map_injective (by simp [hR.lift_fst _ _ h]),
    G.map_injective (by simp [hR.lift_snd _ _ h])⟩

/-- Let `F` be a sheaf on the big fppf site of `S`, let `U ⟶ U'` be a morphism with `h_U ⟶ h_{U'}`
locally surjective, and let `h_U ⟶ F` be a morphism with the same composites with `t, s : R ⟶ U`,
where `(t, s)` is the kernel pair of `U ⟶ U'`. Then `h_U ⟶ F` factors through `h_{U'}`. -/
private theorem exists_yoneda_map_comp_eq {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F) {U R U' : BigFppfOver B S hS}
    {m : U ⟶ U'} {f : yoneda.obj U ⟶ F} {t s : R ⟶ U} (hts : t ≫ m = s ≫ m)
    (hf : yoneda.map t ≫ f = yoneda.map s ≫ f)
    (hker : ∀ ⦃V : BigFppfOver B S hS⦄ (x y : V ⟶ U), x ≫ m = y ≫ m →
      ∃ r : V ⟶ R, r ≫ t = x ∧ r ≫ s = y)
    (hm : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (yoneda.map m)) :
    ∃ d : yoneda.obj U' ⟶ F, yoneda.map m ≫ d = f := by
  let J := BigFppfOver.topology B S hS
  let ff : J.yoneda.obj U ⟶ ⟨F, hF⟩ := ⟨f⟩
  have hwm : J.yoneda.map t ≫ J.yoneda.map m = J.yoneda.map s ≫ J.yoneda.map m := by
    rw [← Functor.map_comp, ← Functor.map_comp, hts]
  have hwf : J.yoneda.map t ≫ ff = J.yoneda.map s ≫ ff := Sheaf.hom_ext_iff.mpr hf
  obtain ⟨hcolim⟩ := Sheaf.nonempty_isColimitCoforkOfKernelPair _ _ (J.yoneda.map m) hwm
    (fun V x y h ↦ hker x y h) hm
  exact ⟨(hcolim.desc (Cofork.ofπ ff hwf)).hom, Sheaf.hom_ext_iff.mp
    (Cofork.IsColimit.π_desc hcolim (t := Cofork.ofπ ff hwf))⟩

/-- Let `m : U ⟶ U'` be a morphism with `h_U ⟶ h_{U'}` locally surjective, and let `h_U ⟶ F` be a
morphism that factors through `d : h_{U'} ⟶ F`. If morphisms to `U` with equal composites to `F`
have equal composites to `U'`, then `d` is a monomorphism. -/
private theorem mono_of_yoneda_map_comp_eq {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U U' : BigFppfOver B S hS} {m : U ⟶ U'} {f : yoneda.obj U ⟶ F} {d : yoneda.obj U' ⟶ F}
    (hd : yoneda.map m ≫ d = f)
    (hker : ∀ ⦃V : BigFppfOver B S hS⦄ (x y : V ⟶ U), yoneda.map x ≫ f = yoneda.map y ≫ f →
      x ≫ m = y ≫ m)
    (hm : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (yoneda.map m)) :
    Mono d := by
  let J := BigFppfOver.topology B S hS
  refine (NatTrans.mono_iff_mono_app _).2 fun V ↦ (CategoryTheory.mono_iff_injective _).2 ?_
  obtain ⟨T⟩ := V
  intro a b hab
  have hab' : yoneda.map a ≫ d = yoneda.map b ≫ d :=
    yonedaEquiv.injective (by rwa [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map,
      yonedaEquiv_yoneda_map])
  have hcomp {W : BigFppfOver B S hS} (c : W ⟶ U) (k : W ⟶ T) (e : T ⟶ U') (h : c ≫ m = k ≫ e) :
      yoneda.map c ≫ f = yoneda.map k ≫ yoneda.map e ≫ d := by
    rw [← hd, ← Functor.map_comp_assoc, h, Functor.map_comp_assoc]
  refine Presheaf.eq_of_restrict_eq J (J.yoneda.obj U').property
    (J.intersection_covering (Presheaf.imageSieve_mem J (yoneda.map m) a)
      (Presheaf.imageSieve_mem J (yoneda.map m) b)) ?_
  rintro W k ⟨⟨a', ha⟩, ⟨b', hb⟩⟩
  have ha' : a' ≫ m = k ≫ a := ha
  have hb' : b' ≫ m = k ≫ b := hb
  exact ha'.symm.trans ((hker a' b' (by rw [hcomp a' k a ha', hcomp b' k b hb', hab'])).trans hb')

/-- Let `f : h_U ⟶ F` be a morphism to a sheaf on the big fppf site of `S`, with kernel pair
represented by `t, s : R ⟶ U`, and let `π` be a flat surjective morphism of `S`-schemes from `U`,
locally of finite presentation, whose kernel pair is `(t, s)` as well. Then `π` is a morphism
`m : U ⟶ U'` of the site, and `f` factors through `h_m` and a monomorphism `h_{U'} ⟶ F`. -/
theorem exists_mono_yoneda_of_isPullback
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hFsh : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    {U R U' : BigFppfOver B S hS} (f : yoneda.obj U ⟶ F) (t s : R ⟶ U)
    (hR : IsPullback (yoneda.map t) (yoneda.map s) f f)
    (π : (Over.post B.inclusion).obj U ⟶ (Over.post B.inclusion).obj U')
    (hflat : Flat π.left) (hlfp : LocallyOfFinitePresentation π.left)
    (hsurjπ : Surjective π.left)
    (hπ : IsPullback ((Over.post B.inclusion).map t) ((Over.post B.inclusion).map s) π π) :
    ∃ (m : U ⟶ U') (d : yoneda.obj U' ⟶ F),
      (Over.post B.inclusion).map m = π ∧ Mono d ∧ yoneda.map m ≫ d = f := by
  let J := BigFppfOver.topology B S hS
  let H : BigFppfOver B S hS ⥤ Over S := Over.post (X := B.obj hS) B.inclusion
  have _ : H.Full := inferInstanceAs (Over.post (X := B.obj hS) B.inclusion).Full
  have _ : H.Faithful := inferInstanceAs (Over.post (X := B.obj hS) B.inclusion).Faithful
  obtain ⟨m, hmπ⟩ := H.map_surjective π
  have hts : t ≫ m = s ≫ m := H.map_injective (by
    rw [Functor.map_comp, Functor.map_comp, hmπ]
    exact hπ.w)
  have _ : Presheaf.IsLocallySurjective J (H.op.whiskerLeft (yoneda.map π)) :=
    isLocallySurjective_points_map_of_fppf B S hS π
  have hm : Presheaf.IsLocallySurjective J (yoneda.map m) := by
    rw [← H.preimage_map m, hmπ, ← pointsYonedaIso_inv_comp H π]
    infer_instance
  obtain ⟨d, hd⟩ := exists_yoneda_map_comp_eq B S hS hFsh hts hR.w (fun V x y h ↦
    exists_comp_eq_of_isPullback_map H t s hπ x y
      (by rw [← hmπ, ← Functor.map_comp, ← Functor.map_comp, h])) hm
  refine ⟨m, d, hmπ, mono_of_yoneda_map_comp_eq B S hS hd (fun V x y h ↦ ?_) hm, hd⟩
  obtain ⟨r, rfl, rfl⟩ := exists_comp_eq_of_isPullback_map yoneda t s hR x y h
  rw [Category.assoc, Category.assoc, hts]

/-! ### Monomorphic field-valued representatives -/

/-- An étale quasi-compact scheme over the spectrum of a field is affine, and finite locally free
over it. -/
private theorem isAffine_and_isFiniteLocallyFree_of_etale {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (p : FieldValuedPoint B S hS F) {R : BigFppfOver B S hS} (t : R ⟶ p.siteObject)
    (ht : Etale ((BigFppfOver.toScheme B S hS).map t) ∧
      QuasiCompact ((BigFppfOver.toScheme B S hS).map t)) :
    IsAffine ((BigFppfOver.toScheme B S hS).obj R) ∧
      DCAG.Morphisms.IsFiniteLocallyFree ((BigFppfOver.toScheme B S hS).map t) := by
  obtain ⟨hetale, hqc⟩ := ht
  have _ : IsAffine ((BigFppfOver.toScheme B S hS).obj p.siteObject) :=
    inferInstanceAs (IsAffine (Spec (.of p.carrier)))
  obtain ⟨_, _⟩ := (etale_iff_unramified_over_field p.carrier
    ((BigFppfOver.toScheme B S hS).map t)).mp hetale
  have hR : IsAffine ((BigFppfOver.toScheme B S hS).obj R) :=
    isAffine_of_unramified_quasiCompact p.carrier ((BigFppfOver.toScheme B S hS).map t)
  exact ⟨hR, (DCAG.Morphisms.isFiniteLocallyFree_iff_of_specTarget _).mpr
    ⟨isFinite_of_isAffine_of_etale_over_field p.carrier _, inferInstance, inferInstance⟩⟩

/-- Field-valued points `p` and `q` of `F` represent the same point if `Spec k ⟶ F` factors through
`Spec k' ⟶ F`. -/
private theorem class_eq_class_of_yoneda_map_comp {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {p q : FieldValuedPoint B S hS F} (m : p.siteObject ⟶ q.siteObject)
    (h : yoneda.map m ≫ fieldMorphism B S hS F q = fieldMorphism B S hS F p) :
    q.class B S hS F = p.class B S hS F := by
  refine ((FieldValuedPoint.class_eq_class_iff B S hS F p q).mpr
    ⟨p, FieldValuedPoint.dominates_refl B S hS F p, m, ?_⟩).symm
  have h' := congrArg yonedaEquiv h
  rwa [← yonedaEquiv_naturality, yonedaEquiv_fieldMorphism, yonedaEquiv_fieldMorphism] at h'

/-- If a point `x` of an algebraic space has a representative `Spec k ⟶ F` such that both
projections of `Spec k ×_F Spec k` are étale and quasi-compact, then `x` has a representative that
is a monomorphism: in [Stacks, Tag 03JU], (3) implies (4). -/
theorem hasMonomorphicFieldRepresentative_of_hasEtaleQuasiCompactFieldRepresentative
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (x : points B S hS F) (h : HasEtaleQuasiCompactFieldRepresentative B S hS F x) :
    HasMonomorphicFieldRepresentative B S hS F x := by
  obtain ⟨p, rfl, hfst, -⟩ := h
  let H : BigFppfOver B S hS ⥤ Over S := Over.post (X := B.obj hS) B.inclusion
  let f := fieldMorphism B S hS F p
  obtain ⟨R, t, s, hR⟩ := exists_isPullback_yoneda_map B S hS F hF f f
  obtain ⟨hRaff, ht⟩ := isAffine_and_isFiniteLocallyFree_of_etale B S hS p t
    (etale_and_quasiCompact_of_isPullback_fst B S hS t (yoneda.map s) hR hfst)
  obtain ⟨-, hs⟩ := isAffine_and_isFiniteLocallyFree_of_etale B S hS p s
    (etale_and_quasiCompact_of_isPullback_fst B S hS s (yoneda.map t) hR.flip hfst)
  have _ : IsAffine (H.obj p.siteObject).left := inferInstanceAs (IsAffine (Spec (.of p.carrier)))
  have _ : IsAffine (H.obj R).left := hRaff
  have _ : DCAG.Morphisms.IsFiniteLocallyFree (H.map t).left := ht
  have _ : DCAG.Morphisms.IsFiniteLocallyFree (H.map s).left := hs
  have _ : IsEquivalenceRelation (H.map t) (H.map s) :=
    isEquivalenceRelation_of_isPullback B S hS f t s hR
  obtain ⟨A, _, g, π, hsize, hflf, hsurj, hpb⟩ :=
    exists_quotient_of_isFiniteLocallyFree_relation S (H.map t) (H.map s)
  have hA : B.Contains (Spec (CommRingCat.of A)) := hsize.trans_lt p.siteObject.left.2
  have hflat := DCAG.Morphisms.IsFiniteLocallyFree.flat π.left
  obtain ⟨m, d, -, hmono, hfd⟩ := exists_mono_yoneda_of_isPullback B S hS hF.isSheaf f t s hR
    (U' := Over.mk (⟨g⟩ : B.obj hA ⟶ B.obj hS)) π hflat
    (DCAG.Morphisms.IsFiniteLocallyFree.locallyOfFinitePresentation π.left) hsurj hpb
  obtain ⟨_, _, hAfield, -⟩ := exists_algebra_isField_of_isFinite_flat_surjective (A := A) p.carrier
    π.left (DCAG.Morphisms.IsFiniteLocallyFree.isFinite π.left) hflat hsurj
  let q : FieldValuedPoint B S hS F :=
    { carrier := A, field := hAfield.toField, contained := hA, toBase := g, value := yonedaEquiv d }
  have hq : fieldMorphism B S hS F q = d := Equiv.symm_apply_apply _ _
  exact ⟨q, class_eq_class_of_yoneda_map_comp B S hS (p := p) (q := q) m (by rwa [hq]), by rwa [hq]⟩

end AlgebraicGeometry.Space

end
