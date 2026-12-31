/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.SmoothOverField
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.ChartFibreComplete
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.ChartSplitLift
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FlatFieldCover
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IdentityMorphismProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Normal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothMorphismProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Valuative.Criterion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Points.Residual
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import SchemeTheory.ConstructionsOfSchemes.IdealSheafStalk
public import SchemeTheory.MorphismsOfSchemes.Smooth.LocusBaseChange
public import SchemeTheory.PropertiesOfSchemes.RegularIsomorphism
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import SchemeTheory.TopologiesOnSchemes.ResidueFieldInBigSite
public import SchemeTheory.Varieties.GeometricFieldChange.Regular
public import SchemeTheory.Varieties.Geometrically.RegularSmooth
public import SchemeTheory.Varieties.OneDimensional.SmoothNormalizationPurelyInseparable
public import SchemeTheory.Varieties.SmoothOverField.DenseSeparableClosedPoints

/-!
# Smooth morphisms of algebraic spaces, tested on points

A flat morphism `f : Y ⟶ X` of algebraic spaces, locally of finite presentation, is smooth
exactly when its base change along every morphism `Spec k ⟶ X` from the spectrum of a field is
smooth, and it suffices to test one representative of each point of `|X|`; a morphism to the
spectrum of a field, locally of finite presentation, is smooth exactly when it becomes regular
after every field extension ([GL26b, §5]).

## Main results

* `DCAG.AlgebraicSpace.isSmoothHom_pullback_snd`: smoothness is stable under base change.
* `DCAG.AlgebraicSpace.isRegularSpace_of_isSmoothHom`: a space smooth over a field is
  regular.
* `DCAG.AlgebraicSpace.isSmoothHom_of_forall_representative`: **Lemma 5.1**
  (`lem:smooth_if_all_representatives`).
* `DCAG.AlgebraicSpace.isSmoothHom_pullback_snd_of_forall_exists_represents`: **Lemma 5.2**
  (`lem:smooth_if_some_representatives`).
* `DCAG.AlgebraicSpace.isSmoothHom_tfae`: **Lemma 5.3** (`lem:smooth_characterize`).
* `DCAG.AlgebraicSpace.isSmoothHom_iff_forall_isRegularSpace_pullback`: **Lemma 5.4**
  (`lem:regular_iff_for_all_field_extensions`).

## Implementation notes

The fields are those whose spectra lie in the site `B` (`B.Contains`), as everywhere in the
library: a representative of a point is a `Representative`, a morphism `Spec k ⟶ X` with
`Spec k` an object of the site (AxiomMath's `FieldValuedPoint`), as in [GL26, Lemma 2.8]
(`lem:factor_residual_gerbes`).

The proofs are those of [GL26b].  Lemma 5.1: an étale presentation `U ⟶ X`, an étale
presentation `V ⟶ Y ×_X U`, the fibres of `V ⟶ U` over the residue fields of `U` (which lie in
the site, `AlgebraicGeometry.BigFppfSite.contains_spec_residueField`), Stacks 01V8
(`AlgebraicGeometry.Smooth.of_smooth_fiberToSpecResidueField`) and Stacks 03ZF
(`AlgebraicGeometry.Space.isSmooth_tfae`).  Lemma 5.2: a common field `ℓ` of two representatives
(Stacks 03BT, `DCAG.AlgebraicSpace.exists_common_representative`), an étale presentation
`U ⟶ Y`, the schemes `U ×_X Spec k'` and `U ×_X Spec ℓ` (the diagonal of `X` is representable),
Stacks 02V4 (`AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback`) for the flat
surjective morphism `Spec ℓ ⟶ Spec k'`, and Stacks 03ZF.  Smoothness is stable under base change
(Stacks 03ZE).  The proof of Lemma 5.4 reads regularity on the étale
chart `U ×_k Spec k'` of `X ×_k Spec k'` (Stacks 03E8), which is the scheme-theoretic fiber
product since the site's fiber products are those of schemes (Stacks 021U), concludes by
geometric regularity (Stacks 038V, 038X), and returns to `X` by Stacks 04R3 and 03ZF; the
converse is Stacks 06M1.  The site contains the finite extensions of `k`
(`AlgebraicGeometry.Space.contains_spec_of_module_finite`, Stacks 04T7).

## References

* [GL26b] E. Guisado Villalgordo, P. Lank, *Remarks on Fourier–Mukai invariances*.
* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 01V8, 021U, 02V4, 038V, 038X, 03BT,
  03E8, 03ZE, 03ZF, 04R3, 04T7, 06M1.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace


variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Base change and regularity -/

/-- The base change `Z ×_X Y ⟶ Z` of a smooth morphism `f : Y ⟶ X` of algebraic spaces along any
`g : Z ⟶ X` is smooth (Stacks 03ZE). -/
theorem isSmoothHom_pullback_snd {X Y Z : AlgebraicSpaces B S hS} (f : Y ⟶ X) (g : Z ⟶ X)
    (hf : IsSmoothHom f) : IsSmoothHom (pullback.snd f g) :=
  (smoothMorphismProperty B S hS).of_isPullback (IsPullback.of_hasPullback f g) hf

/-- The base change `Z ×_X Y ⟶ Z` of a morphism `f : Y ⟶ X` of algebraic spaces, locally of finite
presentation, along any `g : Z ⟶ X` is locally of finite presentation (AxiomMath's
`isLocallyOfFinitePresentation_isStableUnderBaseChange`). -/
theorem isLocallyOfFinitePresentationHom_pullback_snd {X Y Z : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (g : Z ⟶ X) (hfp : IsLocallyOfFinitePresentationHom f) :
    IsLocallyOfFinitePresentationHom (pullback.snd f g) :=
  MorphismProperty.of_isPullback (P := fun ⦃F G : AlgebraicSpaces B S hS⦄
    (g : F ⟶ G) ↦ IsLocallyOfFinitePresentation B S hS g.hom)
    (IsPullback.of_hasPullback f g) hfp

/-- An algebraic space smooth over the spectrum of a field is regular (Stacks 06M1); the field is
one whose spectrum lies in the site, as in [GL26, Lemma 2.8] (`lem:factor_residual_gerbes`). -/
theorem isRegularSpace_of_isSmoothHom {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))}
    {σ : Spec (.of k) ⟶ S} {X : AlgebraicSpaces B S hS} (f : X ⟶ fieldSpace hS hk σ)
    (hf : IsSmoothHom f) : IsRegularSpace X :=
  isRegular_of_isSmooth_over_field B S hS k (fieldObject hS hk σ) rfl X.2 f.hom hf

/-! ### Charts of base changes -/

/-- The base change of a smooth morphism along a composite `k ≫ g` is the base change along `k`
of its base change along `g`: one is smooth exactly when the other is. -/
theorem isSmoothHom_pullback_snd_comp_iff {X Y Z W : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (g : Z ⟶ X) (k : W ⟶ Z) :
    IsSmoothHom (pullback.snd (pullback.snd f g) k) ↔ IsSmoothHom (pullback.snd f (k ≫ g)) := by
  have sq := (IsPullback.of_hasPullback (pullback.snd f g) k).paste_horiz
    (IsPullback.of_hasPullback f g)
  have e : IsPullback sq.isoPullback.hom (pullback.snd (pullback.snd f g) k)
      (pullback.snd f (k ≫ g)) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [IsPullback.isoPullback_hom_snd, Category.comp_id]⟩
  have e' : IsPullback sq.isoPullback.inv (pullback.snd f (k ≫ g))
      (pullback.snd (pullback.snd f g) k) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [IsPullback.isoPullback_inv_snd, Category.comp_id]⟩
  exact ⟨(smoothMorphismProperty B S hS).of_isPullback e',
    (smoothMorphismProperty B S hS).of_isPullback e⟩

/-- Let `a : U ⟶ X` be an étale chart of an algebraic space with a morphism `f : X ⟶ W` to a
representable space, `φ : U ⟶ W` the morphism of the site under `a ≫ f`, and `κ : V ⟶ W` a
morphism of the site.  Then the scheme `U ×_W V` is an étale chart of the base change `X ×_W V`,
over the projection `U ×_W V ⟶ V`. -/
theorem exists_etale_chart_pullback {X : AlgebraicSpaces B S hS} {U V W : BigFppfOver B S hS}
    (f : X ⟶ yonedaSpace B S hS W) (κ : V ⟶ W) (a : yoneda.obj U ⟶ X.1)
    (het : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a) (φ : U ⟶ W) (hφ : a ≫ f.hom = yoneda.map φ) :
    haveI := hasPullbacks_bigFppfOver B S hS
    ∃ c : yoneda.obj (pullback φ κ) ⟶ (pullback f
        (ObjectProperty.homMk (yoneda.map κ) : yonedaSpace B S hS V ⟶ yonedaSpace B S hS W)).1,
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf c ∧
      c ≫ (pullback.snd f (ObjectProperty.homMk (yoneda.map κ) :
        yonedaSpace B S hS V ⟶ yonedaSpace B S hS W)).hom = yoneda.map (pullback.snd φ κ) := by
  let t : yonedaSpace B S hS V ⟶ yonedaSpace B S hS W := ObjectProperty.homMk (yoneda.map κ)
  have sqX := (IsPullback.of_hasPullback f t).map (ObjectProperty.ι _)
  have hcomm : (yoneda.map (pullback.fst φ κ) ≫ a) ≫ f.hom =
      yoneda.map (pullback.snd φ κ) ≫ t.hom := by
    rw [Category.assoc, hφ, ← yoneda.map_comp, pullback.condition, yoneda.map_comp,
      ObjectProperty.homMk_hom]
  have hsq : IsPullback (sqX.lift _ _ hcomm) (yoneda.map (pullback.fst φ κ))
      (pullback.fst f t).hom a := by
    refine IsPullback.of_right ?_ (sqX.lift_fst _ _ _) sqX.flip
    rw [sqX.lift_snd, ObjectProperty.ι_map, ObjectProperty.ι_map, ObjectProperty.homMk_hom, hφ]
    exact ((IsPullback.of_hasPullback φ κ).map yoneda).flip
  have := MorphismProperty.relative_isStableUnderBaseChange
    (P := MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)) (F := yoneda (C := BigFppfOver B S hS))
  exact ⟨sqX.lift _ _ hcomm,
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq.flip het, sqX.lift_snd _ _ _⟩

variable {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)

/-- Let `s : U ⟶ Y` be an étale presentation and `z : Spec k ⟶ X` a representative.  The fiber
product `U ×_X Spec k` is a scheme `W` of the site (the diagonal of `X` is representable), and
its morphism to `Y ×_X Spec k` is an étale presentation, over the projection
`ψ : W ⟶ Spec k`. -/
theorem exists_chart_pullback_hom {U : BigFppfOver B S hS} (s : yoneda.obj U ⟶ Y.1)
    (hssurj : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf s)
    (hset : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf s) (z : Representative X) :
    ∃ (W : BigFppfOver B S hS) (d : W ⟶ U) (ψ : W ⟶ z.siteObject B S hS X.1)
      (c : yoneda.obj W ⟶ (pullback f z.hom).1),
      IsPullback (yoneda.map d) (yoneda.map ψ) (s ≫ f.hom) z.hom.hom ∧
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf c ∧
      (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf c ∧
      c ≫ (pullback.snd f z.hom).hom = yoneda.map ψ := by
  have hrep : yoneda.relativelyRepresentable z.hom.hom :=
    (Functor.relativelyRepresentable.diag_iff (F := yoneda) (X := X.1)).1
      X.2.diagonal_representable z.hom.hom
  let ψ : hrep.pullback (s ≫ f.hom) ⟶ z.siteObject B S hS X.1 :=
    yoneda.preimage (hrep.fst (s ≫ f.hom))
  have sq : IsPullback (yoneda.map (hrep.snd (s ≫ f.hom))) (yoneda.map ψ) (s ≫ f.hom)
      z.hom.hom := by
    rw [yoneda.map_preimage]
    exact (hrep.isPullback (s ≫ f.hom)).flip
  have sqX := (IsPullback.of_hasPullback f z.hom).map (ObjectProperty.ι _)
  have hcomm : (yoneda.map (hrep.snd (s ≫ f.hom)) ≫ s) ≫ f.hom = yoneda.map ψ ≫ z.hom.hom := by
    rw [Category.assoc]
    exact sq.w
  have hsq : IsPullback (sqX.lift _ _ hcomm) (yoneda.map (hrep.snd (s ≫ f.hom)))
      (pullback.fst f z.hom).hom s := by
    refine IsPullback.of_right ?_ (sqX.lift_fst _ _ _) sqX.flip
    rw [sqX.lift_snd]
    exact sq.flip
  exact ⟨_, _, ψ, sqX.lift _ _ hcomm, sq,
    (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback hsq.flip hset,
    (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback hsq.flip hssurj,
    sqX.lift_snd _ _ _⟩

/-! ### Smoothness tested on representatives -/

/-- Let `t : V ⟶ Y ×_X U` be an étale chart of the base change of `f : Y ⟶ X` along an étale
chart `s : U ⟶ X`, over `φ : V ⟶ U`.  If the base change of `f` along every representative
`Spec k ⟶ X` is smooth, then the fiber of `φ` over each point `u` of `U` is smooth over the
residue field `κ(u)`. -/
theorem smooth_fiberToSpecResidueField_of_forall_representative
    (h : ∀ x : Representative X, IsSmoothHom (pullback.snd f x.hom)) {U V : BigFppfOver B S hS}
    (s : yoneda.obj U ⟶ X.1)
    (t : yoneda.obj V ⟶ (pullback f (ObjectProperty.homMk s : yonedaSpace B S hS U ⟶ X)).1)
    (htet : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf t) (φ : V ⟶ U)
    (hφ : t ≫ (pullback.snd f (ObjectProperty.homMk s : yonedaSpace B S hS U ⟶ X)).hom =
      yoneda.map φ) (u : ↥((BigFppfOver.toScheme B S hS).obj U)) :
    Smooth (((BigFppfOver.toScheme B S hS).map φ).fiberToSpecResidueField u) := by
  let T := BigFppfOver.toScheme B S hS
  let sU : yonedaSpace B S hS U ⟶ X := ObjectProperty.homMk s
  have hk : B.Contains (Spec (.of ((T.obj U).residueField u))) :=
    B.contains_spec_residueField U.left.property u
  let σ : Spec (.of ((T.obj U).residueField u)) ⟶ S :=
    (T.obj U).fromSpecResidueField u ≫ U.hom.hom
  let i : fieldObject hS hk σ ⟶ U := Over.homMk ⟨(T.obj U).fromSpecResidueField u⟩ rfl
  let iU : fieldSpace hS hk σ ⟶ yonedaSpace B S hS U := ObjectProperty.homMk (yoneda.map i)
  -- by hypothesis the base change of `f` along `Spec κ(u) ⟶ U ⟶ X` is smooth
  have hsm : IsSmoothHom (pullback.snd f (iU ≫ sU)) := by
    have := h (ofHom (iU ≫ sU))
    rwa [hom_ofHom] at this
  have hsm' : IsSmoothHom (pullback.snd (pullback.snd f sU) iU) :=
    (isSmoothHom_pullback_snd_comp_iff f sU iU).mpr hsm
  -- `V ×_U Spec κ(u)` is an étale chart of `Y ×_X Spec κ(u)`
  obtain ⟨c, hc, hc'⟩ := exists_etale_chart_pullback (pullback.snd f sU) i t htet φ hφ
  have hW : Smooth (T.map (pullback.snd φ i)) :=
    hsm' _ _ c (𝟙 _) _ hc (etale_presheaf_id_yoneda B S hS _) (by rw [hc']; simp)
  have : MorphismProperty.RespectsIso (@Smooth.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  rw [← PreservesPullback.iso_hom_snd T φ i] at hW
  exact (MorphismProperty.cancel_left_of_respectsIso @Smooth
    (PreservesPullback.iso T φ i).hom _).mp hW

/-- For an étale presentation `s : U ⟶ X` there are an étale chart `t : V ⟶ Y ×_X U` and `φ : V ⟶ U`
over the projection, such that `V ⟶ Y ×_X U ⟶ Y` is étale and surjective. -/
private lemma exists_etale_chart_pullback_fst {U : BigFppfOver B S hS} (s : yoneda.obj U ⟶ X.1)
    (hssurj : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf s)
    (hset : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf s) :
    ∃ (V : BigFppfOver B S hS)
      (t : yoneda.obj V ⟶ (pullback f (ObjectProperty.homMk s : yonedaSpace B S hS U ⟶ X)).1)
      (φ : V ⟶ U),
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf t ∧
      t ≫ (pullback.snd f (ObjectProperty.homMk s : yonedaSpace B S hS U ⟶ X)).hom =
        yoneda.map φ ∧
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf
          (t ≫ (pullback.fst f (ObjectProperty.homMk s : yonedaSpace B S hS U ⟶ X)).hom) ∧
      (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf
          (t ≫ (pullback.fst f (ObjectProperty.homMk s : yonedaSpace B S hS U ⟶ X)).hom) := by
  let T := BigFppfOver.toScheme B S hS
  let Qet := MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u}) T
  let Qsurj := MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u}) T
  let sU : yonedaSpace B S hS U ⟶ X := ObjectProperty.homMk s
  have sqX := (IsPullback.of_hasPullback f sU).map (ObjectProperty.ι _)
  obtain ⟨V, t, htsurj, htet⟩ := (pullback f sU).2.exists_atlas
  exact ⟨V, t, yoneda.preimage (t ≫ (pullback.snd f sU).hom), htet, (yoneda.map_preimage _).symm,
    MorphismProperty.comp_mem _ _ _ htet
      ((MorphismProperty.relative_isStableUnderBaseChange Qet).of_isPullback sqX.flip hset),
    MorphismProperty.comp_mem _ _ _ htsurj
      ((MorphismProperty.relative_isStableUnderBaseChange Qsurj).of_isPullback sqX.flip hssurj)⟩

/-- **Lemma 5.1** (`lem:smooth_if_all_representatives`).  A flat morphism `f : Y ⟶ X` of
algebraic spaces, locally of finite presentation, whose base change along every representative
`Spec k ⟶ X` is smooth, is smooth.

Source statement: Let $f\colon Y \to X$ be a finitely presented flat morphism of Noetherian
algebraic spaces.  If the base change of $f$ along every $\operatorname{Spec}(k)\to X$ is smooth
where $k$ is a field, then $f$ is smooth.

The statement implies the printed one: it asks neither that the spaces be Noetherian nor that
`f` be quasi-compact and quasi-separated, which Stacks 01V8 and 03ZF do not need.  The fields `k`
are those whose spectra lie in the site, as in [GL26, Lemma 2.8] (`lem:factor_residual_gerbes`);
the hypothesis is asked for these only, and the residue fields of the charts are among them
(`AlgebraicGeometry.BigFppfSite.contains_spec_residueField`). -/
@[paper GL26b "lem:smooth_if_all_representatives"]
theorem isSmoothHom_of_forall_representative (hfp : IsLocallyOfFinitePresentationHom f)
    (hfl : IsFlatHom f) (h : ∀ x : Representative X, IsSmoothHom (pullback.snd f x.hom)) :
    IsSmoothHom f := by
  let T := BigFppfOver.toScheme B S hS
  -- an étale presentation `s : U ⟶ X` and the base change `f' : Y ×_X U ⟶ U`
  obtain ⟨U, s, hssurj, hset⟩ := X.2.exists_atlas
  let sU : yonedaSpace B S hS U ⟶ X := ObjectProperty.homMk s
  have sqX := (IsPullback.of_hasPullback f sU).map (ObjectProperty.ι _)
  -- an étale presentation `t : V ⟶ Y ×_X U`
  obtain ⟨V, t, φ, htet, hφ, haet, hasurj⟩ := exists_etale_chart_pullback_fst f s hssurj hset
  let a : yoneda.obj V ⟶ Y.1 := t ≫ (pullback.fst f sU).hom
  have hcomm : yoneda.map φ ≫ s = a ≫ f.hom := by
    rw [← hφ, Category.assoc, Category.assoc]
    exact congrArg (t ≫ ·) sqX.w.symm
  have : Flat (T.map φ) := hfl V U a s φ haet hset hcomm
  have : LocallyOfFinitePresentation (T.map φ) := hfp V U a s φ haet hset hcomm
  -- the fibres of `f' ∘ t : V ⟶ U` are smooth, hence it is smooth (Stacks 01V8)
  have hsmooth : Smooth (T.map φ) := Smooth.of_smooth_fiberToSpecResidueField _
    (smooth_fiberToSpecResidueField_of_forall_representative f h s t htet φ hφ)
  -- Stacks 03ZF
  have h₁₈ := (isSmooth_tfae B S hS Y.2 X.2 f.hom).out 1 8
  exact h₁₈.mpr ⟨V, U, a, s, φ, haet, hset, hasurj, hcomm, hsmooth⟩

/-- Let the base change of `ψ' : W' ⟶ K'` along a flat surjective morphism `q₁ : K ⟶ K'` of schemes
be the smooth morphism `ψ : W ⟶ K`, with `ψ'` locally of finite presentation.  Then `ψ'` is
smooth: its smooth locus pulls back to that of `ψ` (Stacks 02V4), and `W ⟶ W'` is surjective. -/
private lemma smooth_of_isPullback_of_flat_of_surjective {W W' K K' : Scheme.{u}} {q : W ⟶ W'}
    {ψ : W ⟶ K} {ψ' : W' ⟶ K'} {q₁ : K ⟶ K'} (sq : IsPullback q ψ ψ' q₁)
    [LocallyOfFinitePresentation ψ'] (hflat : Flat q₁)
    (hsurj₁ : Surjective q₁) (hψ : Smooth ψ) : Smooth ψ' := by
  have h02V4 := Scheme.Hom.smoothLocus_eq_preimage_of_isPullback sq (Or.inr hflat)
  have hsurj : Surjective q := MorphismProperty.of_isPullback sq.flip hsurj₁
  refine Scheme.Hom.smoothLocus_eq_top_iff.mp (eq_top_iff.mpr fun y _ ↦ ?_)
  obtain ⟨w, rfl⟩ := hsurj.surj y
  have hw : w ∈ ψ.smoothLocus := by
    rw [ψ.smoothLocus_eq_top]
    trivial
  rw [h02V4] at hw
  exact hw

/-- Let `s : U ⟶ Y` be a chart, `q₁ : Spec ℓ ⟶ Spec k'` a morphism between two representatives
`r`, `x'` of `X`, and `ψ' : U ×_X Spec k' ⟶ Spec k'`, `ψ_ℓ : U ×_X Spec ℓ ⟶ Spec ℓ` the
projections, with `ψ'` locally of finite presentation.  If `ψ_ℓ` is smooth, then so is `ψ'`: the
smooth locus of `ψ'` pulls back to that of `ψ_ℓ` (Stacks 02V4, for the flat morphism `q₁`), and
`U ×_X Spec ℓ ⟶ U ×_X Spec k'` is surjective. -/
theorem smooth_of_smooth_of_common_representative {U W' Wℓ : BigFppfOver B S hS}
    (s : yoneda.obj U ⟶ Y.1) {x' r : Representative X}
    (q₁ : r.siteObject B S hS X.1 ⟶ x'.siteObject B S hS X.1) (hq₁ : fieldMap q₁ ≫ x'.hom = r.hom)
    {d' : W' ⟶ U} {ψ' : W' ⟶ x'.siteObject B S hS X.1} {dℓ : Wℓ ⟶ U}
    {ψℓ : Wℓ ⟶ r.siteObject B S hS X.1}
    (sq' : IsPullback (yoneda.map d') (yoneda.map ψ') (s ≫ f.hom) x'.hom.hom)
    (sqℓ : IsPullback (yoneda.map dℓ) (yoneda.map ψℓ) (s ≫ f.hom) r.hom.hom)
    [LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map ψ')]
    (hψℓ : Smooth ((BigFppfOver.toScheme B S hS).map ψℓ)) :
    Smooth ((BigFppfOver.toScheme B S hS).map ψ') := by
  let T := BigFppfOver.toScheme B S hS
  -- the morphism `q''₁ : U ×_X Spec ℓ ⟶ U ×_X Spec k'` and its cartesian square
  have hq₁' : yoneda.map q₁ ≫ x'.hom.hom = r.hom.hom := congrArg (·.hom) hq₁
  have hcomm : yoneda.map dℓ ≫ s ≫ f.hom = yoneda.map (ψℓ ≫ q₁) ≫ x'.hom.hom := by
    rw [sqℓ.w, yoneda.map_comp, Category.assoc, hq₁']
  let q : Wℓ ⟶ W' := yoneda.preimage (sq'.lift _ _ hcomm)
  have hq : IsPullback (yoneda.map q) (yoneda.map ψℓ) (yoneda.map ψ') (yoneda.map q₁) := by
    refine IsPullback.of_right ?_ ?_ sq'
    · rw [yoneda.map_preimage, sq'.lift_fst, hq₁']
      exact sqℓ
    · rw [yoneda.map_preimage, sq'.lift_snd, yoneda.map_comp]
  have sqT : IsPullback (T.map q) (T.map ψℓ) (T.map ψ') (T.map q₁) :=
    (IsPullback.of_map yoneda (yoneda.map_injective (by
      rw [yoneda.map_comp, yoneda.map_comp, hq.w])) hq).map T
  -- the morphism `Spec ℓ ⟶ Spec k'` is flat and surjective
  have hflat : Flat (T.map q₁) :=
    flat_of_isField_stalk _ fun _ ↦ isField_stalk_Spec_field x'.carrier _
  have hne : Nonempty ↥(T.obj (r.siteObject B S hS X.1)) :=
    inferInstanceAs (Nonempty ↥(Spec (CommRingCat.of r.carrier)))
  have hsub : Subsingleton ↥(T.obj (x'.siteObject B S hS X.1)) :=
    inferInstanceAs (Subsingleton ↥(Spec (CommRingCat.of x'.carrier)))
  exact smooth_of_isPullback_of_flat_of_surjective sqT hflat
    ⟨fun _ ↦ ⟨hne.some, hsub.elim _ _⟩⟩ hψℓ

/-- **Lemma 5.2** (`lem:smooth_if_some_representatives`).  Let `f : Y ⟶ X` be a morphism of
algebraic spaces, locally of finite presentation.  If every point of `|X|` has a representative
along which the base change of `f` is smooth, then the base change of `f` along every
representative `Spec k ⟶ X` is smooth.

Source statement: Let $f\colon Y \to X$ be a finitely presented flat morphism of Noetherian
algebraic spaces.  If for every $p\in |X|$ there exists a representative
$\operatorname{Spec}(k) \to X$ of $p$ such that the base change of $f$ along
$\operatorname{Spec}(k)\to X$ is smooth, then the base change of $f$ along every
$\operatorname{Spec}(k)\to X$ is smooth where $k$ is a field.

The statement asks neither that the spaces be Noetherian nor that `f` be quasi-compact and
quasi-separated, and it is stated without the flatness hypothesis of the printed lemma, which it
therefore implies.  The fields `k` are those whose spectra lie in the site, as in
[GL26, Lemma 2.8] (`lem:factor_residual_gerbes`). -/
@[paper GL26b "lem:smooth_if_some_representatives"]
theorem isSmoothHom_pullback_snd_of_forall_exists_represents
    (hfp : IsLocallyOfFinitePresentationHom f)
    (h : ∀ p : Pts X, ∃ x : Representative X, x.Represents p ∧
      IsSmoothHom (pullback.snd f x.hom))
    (x' : Representative X) : IsSmoothHom (pullback.snd f x'.hom) := by
  let T := BigFppfOver.toScheme B S hS
  -- a representative `x` of the point of `x'` along which the base change is smooth
  obtain ⟨x, hx, hsm⟩ := h x'.point
  -- a common field `ℓ` (Stacks 03BT), over which `f_ℓ` is smooth by base change
  obtain ⟨r, q₂, q₁, hq₂, hq₁⟩ := exists_common_representative x x' hx
  have hsmℓ : IsSmoothHom (pullback.snd f r.hom) := by
    rw [← hq₂]
    exact (isSmoothHom_pullback_snd_comp_iff f x.hom (fieldMap q₂)).mp
      (isSmoothHom_pullback_snd _ _ hsm)
  -- an étale presentation `s : U ⟶ Y` and its base changes `s_{k'}`, `s_ℓ`
  obtain ⟨U, s, hssurj, hset⟩ := Y.2.exists_atlas
  obtain ⟨W', d', ψ', c', sq', hc'et, hc'surj, hc'⟩ :=
    exists_chart_pullback_hom f s hssurj hset x'
  obtain ⟨Wℓ, dℓ, ψℓ, cℓ, sqℓ, hcℓet, -, hcℓ⟩ := exists_chart_pullback_hom f s hssurj hset r
  have : LocallyOfFinitePresentation (T.map ψ') :=
    isLocallyOfFinitePresentationHom_pullback_snd f _ hfp _ _ c' (𝟙 _) ψ' hc'et
      (etale_presheaf_id_yoneda B S hS _) (by rw [hc']; simp)
  -- `f_ℓ ∘ s_ℓ` is smooth
  have hψℓ : Smooth (T.map ψℓ) :=
    hsmℓ _ _ cℓ (𝟙 _) ψℓ hcℓet (etale_presheaf_id_yoneda B S hS _) (by rw [hcℓ]; simp)
  -- the smooth locus of `f_{k'} ∘ s_{k'}` is everything, and Stacks 03ZF
  have h₁₈ := (isSmooth_tfae B S hS (pullback f x'.hom).2 x'.space.2
    (pullback.snd f x'.hom).hom).out 1 8
  exact h₁₈.mpr ⟨W', _, c', 𝟙 _, ψ', hc'et, etale_presheaf_id_yoneda B S hS _, hc'surj,
    by rw [hc', Category.comp_id],
    smooth_of_smooth_of_common_representative f s q₁ hq₁ sq' sqℓ hψℓ⟩

/-- **Lemma 5.3** (`lem:smooth_characterize`).  For a flat morphism `f : Y ⟶ X` of algebraic
spaces, locally of finite presentation, the following are equivalent: (1) `f` is smooth; (2) the
base change of `f` along every representative `Spec k ⟶ X` is smooth; (3) every point of `|X|`
has a representative along which the base change of `f` is smooth.

Source statement: Let $f\colon Y \to X$ be a finitely presented flat morphism of Noetherian
algebraic spaces.  Then the following are equivalent: (1) $f$ is smooth (2) the base change of
$f$ along every $\operatorname{Spec}(k)\to X$ is smooth where $k$ is a field (3) for every
$p\in |X|$ there exists a representative $\operatorname{Spec}(k) \to X$ of $p$ such that the base
change of $f$ along $\operatorname{Spec}(k)\to X$ is smooth.

The statement implies the printed one: it asks neither that the spaces be Noetherian nor that
`f` be quasi-compact and quasi-separated.  The fields `k` are those whose spectra lie in the
site, as in [GL26, Lemma 2.8] (`lem:factor_residual_gerbes`). -/
@[paper GL26b "lem:smooth_characterize"]
theorem isSmoothHom_tfae (hfp : IsLocallyOfFinitePresentationHom f) (hfl : IsFlatHom f) :
    List.TFAE [IsSmoothHom f,
      ∀ x : Representative X, IsSmoothHom (pullback.snd f x.hom),
      ∀ p : Pts X, ∃ x : Representative X, x.Represents p ∧
        IsSmoothHom (pullback.snd f x.hom)] := by
  tfae_have 1 → 3 := fun hf p ↦
    let ⟨(x : Representative X), hx⟩ := Quot.exists_rep p
    ⟨x, hx, isSmoothHom_pullback_snd f x.hom hf⟩
  tfae_have 3 → 2 := isSmoothHom_pullback_snd_of_forall_exists_represents f hfp
  tfae_have 2 → 1 := isSmoothHom_of_forall_representative f hfp hfl
  tfae_finish

/-! ### Smoothness over a field and regularity after field extensions -/

section FieldExtension

variable {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S}

/-- Let `a : U ⟶ X` be an étale chart of an algebraic space with a morphism `f : X ⟶ W` to a
representable space, and `κ : V ⟶ W` a morphism of the site.  If the base change
`X ×_W V` is regular, then so is the scheme `U ×_W V`, with `φ : U ⟶ W` the morphism of the site
under `a ≫ f`, granted that `U ×_W V` is locally Noetherian. -/
theorem isRegular_pullback_of_isRegularSpace_pullback {U V W : BigFppfOver B S hS}
    (f : X ⟶ yonedaSpace B S hS W) (κ : V ⟶ W) (a : yoneda.obj U ⟶ X.1)
    (het : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a) (φ : U ⟶ W) (hφ : a ≫ f.hom = yoneda.map φ)
    [IsLocallyNoetherian (pullback ((BigFppfOver.toScheme B S hS).map φ)
      ((BigFppfOver.toScheme B S hS).map κ))]
    (h : IsRegularSpace (pullback f
      (ObjectProperty.homMk (yoneda.map κ) : yonedaSpace B S hS V ⟶ yonedaSpace B S hS W))) :
    IsRegular (pullback ((BigFppfOver.toScheme B S hS).map φ)
      ((BigFppfOver.toScheme B S hS).map κ)) := by
  let t : yonedaSpace B S hS V ⟶ yonedaSpace B S hS W := ObjectProperty.homMk (yoneda.map κ)
  obtain ⟨c, hc, -⟩ := exists_etale_chart_pullback f κ a het φ hφ
  have hV : IsRegular ((BigFppfOver.toScheme B S hS).obj (pullback φ κ)) :=
    (exists_atlas_iff_forall_etale B S hS (pullback f t).1 (fun T : Scheme.{u} ↦ IsRegular T)
      (pullback f t).2).mp h _ c hc
  exact isRegular_of_iso (PreservesPullback.iso (BigFppfOver.toScheme B S hS) φ κ).symm hV

/-- Let `f : X ⟶ Spec k` be a morphism of algebraic spaces and `a : U ⟶ X` an étale presentation,
with `φ : U ⟶ Spec k` the morphism under `a ≫ f`, locally of finite presentation.  If
`U ×_k Spec k'` is regular for every finite purely inseparable extension `k'/k`, then `f` is smooth:
`φ` is geometrically regular (Stacks 038V), hence smooth (Stacks 038X), and smoothness is tested on
an étale presentation (Stacks 03ZF). -/
theorem isSmoothHom_of_forall_isRegular_pullback {X : AlgebraicSpaces B S hS}
    (f : X ⟶ fieldSpace hS hk σ) {U : BigFppfOver B S hS} (a : yoneda.obj U ⟶ X.1)
    (hsurj : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (het : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (φs : (BigFppfOver.toScheme B S hS).obj U ⟶ Spec (.of k)) [LocallyOfFinitePresentation φs]
    (φ : U ⟶ fieldObject hS hk σ) (hφs : (BigFppfOver.toScheme B S hS).map φ = φs)
    (hφ : a ≫ f.hom = yoneda.map φ)
    (h : ∀ (k' : Type u) [Field k'] [Algebra k k'] [Module.Finite k k'] [IsPurelyInseparable k k'],
      IsRegular (pullback φs (Spec.map (CommRingCat.ofHom (algebraMap k k'))))) :
    IsSmoothHom f := by
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U) :=
    LocallyOfFiniteType.isLocallyNoetherian φs
  have hsm : Smooth φs :=
    smooth_of_isGeometricallyRegular k φs (((geometricallyRegular_tfae k _ φs).out 1 3).mpr h)
  have hcomp : IsSmooth B S hS (a ≫ f.hom) := by
    rw [hφ]
    exact holdsOnEveryEtaleChart_yoneda_map B S hS Smooth.isEtaleLocalOnSourceAndTarget φ
      (hφs ▸ hsm)
  have h₁₆ := (isSmooth_tfae B S hS X.2 (fieldSpace hS hk σ).2 f.hom).out 1 6
  exact h₁₆.mpr ⟨U, a, hsurj, het, hcomp⟩

/-- A morphism `f : X ⟶ Spec k` of algebraic spaces, locally of finite presentation, all of whose
base changes `X ×_k Spec k'` along field extensions `k'/k` are regular, is smooth. -/
theorem isSmoothHom_of_forall_isRegularSpace_pullback {X : AlgebraicSpaces B S hS}
    (f : X ⟶ fieldSpace hS hk σ) (hfp : IsLocallyOfFinitePresentationHom f)
    (h : ∀ (k' : Type u) [Field k'] (hk' : B.Contains (Spec (.of k'))) (σ' : Spec (.of k') ⟶ S)
      (t : fieldSpace hS hk' σ' ⟶ fieldSpace hS hk σ), IsRegularSpace (pullback f t)) :
    IsSmoothHom f := by
  obtain ⟨U, a, hsurj, het⟩ := X.2.exists_atlas
  let φ : U ⟶ fieldObject hS hk σ := yoneda.preimage (a ≫ f.hom)
  let φs : (BigFppfOver.toScheme B S hS).obj U ⟶ Spec (.of k) :=
    (BigFppfOver.toScheme B S hS).map φ
  have : LocallyOfFinitePresentation φs :=
    hfp U _ a (𝟙 _) _ het (etale_presheaf_id_yoneda B S hS _) (by rw [yoneda.map_preimage]; simp)
  have hreg : ∀ (k' : Type u) [Field k'] [Algebra k k'] [Module.Finite k k']
      [IsPurelyInseparable k k'],
      IsRegular (pullback φs (Spec.map (CommRingCat.ofHom (algebraMap k k')))) := by
    intro k' _ _ _ _
    have hk' := contains_spec_of_module_finite B (K := k) (K' := k') hk
    let κ : fieldObject hS hk' (Spec.map (CommRingCat.ofHom (algebraMap k k')) ≫ σ) ⟶
        fieldObject hS hk σ :=
      Over.homMk ⟨Spec.map (CommRingCat.ofHom (algebraMap k k'))⟩ rfl
    have : IsLocallyNoetherian (pullback ((BigFppfOver.toScheme B S hS).map φ)
        ((BigFppfOver.toScheme B S hS).map κ)) :=
      inferInstanceAs
        (IsLocallyNoetherian (pullback φs (Spec.map (CommRingCat.ofHom (algebraMap k k')))))
    exact isRegular_pullback_of_isRegularSpace_pullback f κ a het φ (yoneda.map_preimage _).symm
      (h k' hk' _ _)
  exact isSmoothHom_of_forall_isRegular_pullback f a hsurj het φs φ rfl (yoneda.map_preimage _).symm
    hreg

/-- An algebraic space `X` locally of finite presentation over the spectrum of a perfect field is
smooth over it if it is regular: a perfect field has no nontrivial finite purely inseparable
extension (Stacks 038V, 038X and 03ZF). -/
theorem isSmoothHom_of_isRegularSpace [PerfectField k] {X : AlgebraicSpaces B S hS}
    (f : X ⟶ fieldSpace hS hk σ) (hfp : IsLocallyOfFinitePresentationHom f)
    (hreg : IsRegularSpace X) : IsSmoothHom f := by
  obtain ⟨U, a, hsurj, het⟩ := X.2.exists_atlas
  let φ : U ⟶ fieldObject hS hk σ := yoneda.preimage (a ≫ f.hom)
  let φs : (BigFppfOver.toScheme B S hS).obj U ⟶ Spec (.of k) :=
    (BigFppfOver.toScheme B S hS).map φ
  have : LocallyOfFinitePresentation φs :=
    hfp U _ a (𝟙 _) _ het (etale_presheaf_id_yoneda B S hS _) (by rw [yoneda.map_preimage]; simp)
  have hU : IsRegular ((BigFppfOver.toScheme B S hS).obj U) :=
    (exists_atlas_iff_forall_etale B S hS X.1 (fun T : Scheme.{u} ↦ IsRegular T) X.2).mp hreg _ a
      het
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U) :=
    LocallyOfFiniteType.isLocallyNoetherian φs
  refine isSmoothHom_of_forall_isRegular_pullback f a hsurj het φs φ rfl
    (yoneda.map_preimage _).symm fun k' _ _ _ _ ↦ ?_
  have : IsIso (CommRingCat.ofHom (algebraMap k k')) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      (IsPurelyInseparable.bijective_algebraMap_of_isSeparable k k')
  exact isRegular_of_iso (asIso (pullback.fst φs _)) hU

/-- **Lemma 5.4** (`lem:regular_iff_for_all_field_extensions`).  A morphism `f : X ⟶ Spec k` of
algebraic spaces, locally of finite presentation, is smooth if and only if `X ×_k Spec k'` is
regular for every field extension `k'/k`.

Source statement: Let $k$ be a field.  A finitely presented morphism
$f\colon X \to \operatorname{Spec}(k)$ of algebraic spaces is smooth if, and only if,
$X\times_k \operatorname{Spec}(k^\prime)$ is regular for all field extensions $k^\prime/k$.

The statement implies the printed one: it asks `f` to be locally of finite presentation only,
not quasi-compact and quasi-separated.  A field extension `k'/k` is a morphism
`fieldSpace hS hk' σ' ⟶ fieldSpace hS hk σ` over the base, which is `Spec` of a field embedding
`k → k'`; the fields `k'` are those whose spectra lie in the site, as in [GL26, Lemma 2.8]
(`lem:factor_residual_gerbes`).  The site contains the finite extensions of `k` (Stacks 04T7),
the only ones that regularity is tested on (Stacks 038V). -/
@[paper GL26b "lem:regular_iff_for_all_field_extensions"]
theorem isSmoothHom_iff_forall_isRegularSpace_pullback {X : AlgebraicSpaces B S hS}
    (f : X ⟶ fieldSpace hS hk σ) (hfp : IsLocallyOfFinitePresentationHom f) :
    IsSmoothHom f ↔
      ∀ (k' : Type u) [Field k'] (hk' : B.Contains (Spec (.of k'))) (σ' : Spec (.of k') ⟶ S)
        (t : fieldSpace hS hk' σ' ⟶ fieldSpace hS hk σ), IsRegularSpace (pullback f t) := by
  refine ⟨fun hf k' _ hk' σ' t ↦ ?_, isSmoothHom_of_forall_isRegularSpace_pullback f hfp⟩
  exact isRegularSpace_of_isSmoothHom _ (isSmoothHom_pullback_snd f t hf)

end FieldExtension

/-! ### The hypotheses are satisfiable -/

/-- The identity of an algebraic space is smooth. -/
theorem isSmoothHom_id (X : AlgebraicSpaces B S hS) : IsSmoothHom (𝟙 X) :=
  isSmooth_id B S hS X.2

/-- The identity of an algebraic space is flat. -/
theorem isFlatHom_id (X : AlgebraicSpaces B S hS) : IsFlatHom (𝟙 X) :=
  isFlat_id B S hS X.2

/-- The identity of an algebraic space is locally of finite presentation. -/
theorem isLocallyOfFinitePresentationHom_id (X : AlgebraicSpaces B S hS) :
    IsLocallyOfFinitePresentationHom (𝟙 X) :=
  isLocallyOfFinitePresentation_id B S hS X.2

/-- The spectrum of a field is a regular algebraic space (Stacks 06M1, for its identity). -/
theorem isRegularSpace_fieldSpace {k : Type u} [Field k] (hk : B.Contains (Spec (.of k)))
    (σ : Spec (.of k) ⟶ S) : IsRegularSpace (fieldSpace hS hk σ) :=
  isRegularSpace_of_isSmoothHom (𝟙 _) (isSmoothHom_id _)

end DCAG.AlgebraicSpace
