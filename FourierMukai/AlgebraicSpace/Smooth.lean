/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Points.Residual
import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.Smooth
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Cancellation
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.SmoothLocalAtSource
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
import StacksFrontier.AlgebraicGeometry.Spaces.ChowLemma.ChartSplitLift
import StacksFrontier.AlgebraicGeometry.Spaces.IdentityMorphismProperties
import StacksFrontier.AlgebraicGeometry.Spaces.SmoothLocalProperties
import StacksFrontier.AlgebraicGeometry.Spaces.SmoothMorphismProperty
import StacksFrontier.AlgebraicGeometry.Spaces.SmoothOverField
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.FibreProducts
import StacksFrontier.AlgebraicGeometry.Variety.GeometricFieldChange.Regular
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.RegularSmooth
import StacksFrontier.AlgebraicGeometry.Variety.OneDimensional.SmoothNormalizationPurelyInseparable

/-!
# Smooth morphisms of algebraic spaces, tested on points

A flat morphism `f : Y ⟶ X` of algebraic spaces, locally of finite presentation, is smooth
exactly when its base change along every morphism `Spec k ⟶ X` from the spectrum of a field is
smooth, and it suffices to test one representative of each point of `|X|`; a morphism to the
spectrum of a field, locally of finite presentation, is smooth exactly when it becomes regular
after every field extension ([GL26b, §5]).

## Main results

* `RelativeFM.Spaces.Smooth.isSmoothHom_pullback_snd`: smoothness is stable under base change.
* `RelativeFM.Spaces.Smooth.isRegularSpace_of_isSmoothHom`: a space smooth over a field is regular.
* `RelativeFM.Spaces.Smooth.isSmoothHom_of_forall_representative`: **Lemma 5.1**
  (`lem:smooth_if_all_representatives`).
* `RelativeFM.Spaces.Smooth.isSmoothHom_pullback_snd_of_forall_exists_represents`: **Lemma 5.2**
  (`lem:smooth_if_some_representatives`).
* `RelativeFM.Spaces.Smooth.isSmoothHom_tfae`: **Lemma 5.3** (`lem:smooth_characterize`).
* `RelativeFM.Spaces.Smooth.isSmoothHom_iff_forall_isRegularSpace_pullback`: **Lemma 5.4**
  (`lem:regular_iff_for_all_field_extensions`).

## Implementation notes

The fields are those whose spectra lie in the site `B` (`B.Contains`), as everywhere in the
library: a representative of a point is a `Representative`, a morphism `Spec k ⟶ X` with
`Spec k` an object of the site (AxiomMath's `FieldValuedPoint`), as in [GL26, Lemma 2.8]
(`lem:factor_residual_gerbes`).

The proofs of Lemmas 5.1–5.3 read smoothness pointwise (Stacks 03ZF,
`AlgebraicGeometry.Space.isSmooth_tfae`) and transfer it along a base change by Stacks 02V4 for a
flat morphism locally of finite presentation
(`AlgebraicGeometry.Space.isSmoothAt_of_isSmooth_of_isPullback`, with Stacks 03H4); smoothness
is stable under base change (Stacks 03ZE).  The proof of Lemma 5.4 reads regularity on the étale
chart `U ×_k Spec k'` of `X ×_k Spec k'` (Stacks 03E8), which is the scheme-theoretic fiber
product since the site's fiber products are those of schemes (Stacks 021U), concludes by
geometric regularity (Stacks 038V, 038X), and returns to `X` by Stacks 04R3 and 03ZF; the
converse is Stacks 06M1.  The site contains the finite extensions of `k`
(`AlgebraicGeometry.Space.contains_spec_of_module_finite`, Stacks 04T7).

## References

* [GL26b] E. Guisado Villalgordo, P. Lank, *Remarks on Fourier–Mukai invariances*.
* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 021U, 02V4, 038V, 038X, 03E8, 03H4,
  03ZE, 03ZF, 04R3, 04T7, 06M1.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace RelativeFM.Spaces.Smooth

open RelativeFM.Spaces.Statements RelativeFM.Spaces.Points

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Base change and regularity -/

/-- The base change `Z ×_X Y ⟶ Z` of a smooth morphism `f : Y ⟶ X` of algebraic spaces along any
`g : Z ⟶ X` is smooth (Stacks 03ZE). -/
theorem isSmoothHom_pullback_snd {X Y Z : AlgebraicSpaces B S hS} (f : Y ⟶ X) (g : Z ⟶ X)
    (hf : IsSmoothHom f) : IsSmoothHom (pullback.snd f g) :=
  (smoothMorphismProperty B S hS).of_isPullback (IsPullback.of_hasPullback f g) hf

/-- An algebraic space smooth over the spectrum of a field is regular (Stacks 06M1); the field is
one whose spectrum lies in the site, as in [GL26, Lemma 2.8] (`lem:factor_residual_gerbes`). -/
theorem isRegularSpace_of_isSmoothHom {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))}
    {σ : Spec (.of k) ⟶ S} {X : AlgebraicSpaces B S hS} (f : X ⟶ fieldSpace hS hk σ)
    (hf : IsSmoothHom f) : IsRegularSpace X :=
  isRegular_of_isSmooth_over_field B S hS k (fieldObject hS hk σ) rfl X.2 f.hom hf

/-! ### Smoothness tested on representatives -/

/-- The morphism `x.hom : Spec k ⟶ X` of a representative `x` sends every point of `Spec k` to
the point `x.point` that `x` represents. -/
theorem ptsMap_hom_eq_point {X : AlgebraicSpaces B S hS} (x : Representative X)
    (q : Pts x.space) : ptsMap x.hom q = x.point := by
  rw [pts_fieldSpace_eq hS x.contained x.toBase q, ptsMap_tautological, ofHom_hom]

variable {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)

/-- A flat morphism locally of finite presentation is smooth at a point `y` of its source as soon
as its base change along some representative of `f(y)` is smooth. -/
theorem isSmoothAt_of_represents (hfp : IsLocallyOfFinitePresentationHom f) (hfl : IsFlatHom f)
    (x : Representative X) (y : Pts Y) (hx : x.Represents (ptsMap f y))
    (h : IsSmoothHom (pullback.snd f x.hom)) : IsSmoothAt B S hS f.hom y :=
  isSmoothAt_of_isSmooth_of_isPullback (IsPullback.of_hasPullback f x.hom) hfl hfp h y
    (tautological hS x.contained x.toBase).point ((ptsMap_hom_eq_point x _).trans hx)

/-- **Lemma 5.1** (`lem:smooth_if_all_representatives`).  A flat morphism `f : Y ⟶ X` of
algebraic spaces, locally of finite presentation, whose base change along every representative
`Spec k ⟶ X` is smooth, is smooth.

Source statement: Let $f\colon Y \to X$ be a finitely presented flat morphism of Noetherian
algebraic spaces.  If the base change of $f$ along every $\operatorname{Spec}(k)\to X$ is smooth
where $k$ is a field, then $f$ is smooth.

The statement implies the printed one: it asks neither that the spaces be Noetherian nor that
`f` be quasi-compact and quasi-separated, which Stacks 02V4 and 03ZF do not need.  The fields `k`
are those whose spectra lie in the site, as in [GL26, Lemma 2.8] (`lem:factor_residual_gerbes`);
the hypothesis is asked for these only. -/
@[paper GL26b "lem:smooth_if_all_representatives"]
theorem isSmoothHom_of_forall_representative (hfp : IsLocallyOfFinitePresentationHom f)
    (hfl : IsFlatHom f) (h : ∀ x : Representative X, IsSmoothHom (pullback.snd f x.hom)) :
    IsSmoothHom f := by
  have h₁₂ := (isSmooth_tfae B S hS Y.2 X.2 f.hom).out 1 2
  refine h₁₂.mpr fun y ↦ ?_
  obtain ⟨x, hx⟩ := Quot.exists_rep (ptsMap f y)
  exact isSmoothAt_of_represents f hfp hfl x y hx (h x)

/-- **Lemma 5.2** (`lem:smooth_if_some_representatives`).  Let `f : Y ⟶ X` be a flat morphism
of algebraic spaces, locally of finite presentation.  If every point of `|X|` has a
representative along which the base change of `f` is smooth, then the base change of `f` along
every representative `Spec k ⟶ X` is smooth.

Source statement: Let $f\colon Y \to X$ be a finitely presented flat morphism of Noetherian
algebraic spaces.  If for every $p\in |X|$ there exists a representative
$\operatorname{Spec}(k) \to X$ of $p$ such that the base change of $f$ along
$\operatorname{Spec}(k)\to X$ is smooth, then the base change of $f$ along every
$\operatorname{Spec}(k)\to X$ is smooth where $k$ is a field.

The statement implies the printed one: it asks neither that the spaces be Noetherian nor that
`f` be quasi-compact and quasi-separated, which Stacks 02V4 and 03ZF do not need.  The fields `k`
are those whose spectra lie in the site, as in [GL26, Lemma 2.8] (`lem:factor_residual_gerbes`).
-/
@[paper GL26b "lem:smooth_if_some_representatives"]
theorem isSmoothHom_pullback_snd_of_forall_exists_represents
    (hfp : IsLocallyOfFinitePresentationHom f) (hfl : IsFlatHom f)
    (h : ∀ p : Pts X, ∃ x : Representative X, x.Represents p ∧
      IsSmoothHom (pullback.snd f x.hom))
    (x' : Representative X) : IsSmoothHom (pullback.snd f x'.hom) := by
  have h₁₂ := (isSmooth_tfae B S hS (pullback f x'.hom).2 x'.space.2
    (pullback.snd f x'.hom).hom).out 1 2
  refine h₁₂.mpr fun w ↦ ?_
  refine (isSmoothAt_iff_isSmoothAt_of_isPullback B S hS (IsPullback.of_hasPullback f x'.hom) hfl
    hfp w).mpr ?_
  obtain ⟨x, hx, hsm⟩ := h (ptsMap f (ptsMap (pullback.fst f x'.hom) w))
  exact isSmoothAt_of_represents f hfp hfl x _ hx hsm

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
  tfae_have 1 → 2 := fun hf x ↦ isSmoothHom_pullback_snd f x.hom hf
  tfae_have 2 → 3 := fun h p ↦
    let ⟨x, hx⟩ := Quot.exists_rep p
    ⟨x, hx, h x⟩
  tfae_have 3 → 2 := isSmoothHom_pullback_snd_of_forall_exists_represents f hfp hfl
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
  have := hasPullbacks_bigFppfOver B S hS
  have := preservesPullbacks_bigFppfOverToScheme B S hS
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
  have hV : IsRegular ((BigFppfOver.toScheme B S hS).obj (pullback φ κ)) :=
    (exists_atlas_iff_forall_etale B S hS (pullback f t).1 (fun T : Scheme.{u} ↦ IsRegular T)
      (pullback f t).2).mp h _ _
        (MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq.flip het)
  exact isRegular_of_iso (PreservesPullback.iso (BigFppfOver.toScheme B S hS) φ κ).symm hV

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
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U) :=
    LocallyOfFiniteType.isLocallyNoetherian φs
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
  have hsm : Smooth φs :=
    smooth_of_isGeometricallyRegular k φs (((geometricallyRegular_tfae k _ φs).out 1 3).mpr hreg)
  have hcomp : IsSmooth B S hS (a ≫ f.hom) := by
    rw [← yoneda.map_preimage (a ≫ f.hom)]
    exact holdsOnEveryEtaleChart_yoneda_map B S hS Smooth.isEtaleLocalOnSourceAndTarget φ hsm
  have h₁₆ := (isSmooth_tfae B S hS X.2 (fieldSpace hS hk σ).2 f.hom).out 1 6
  exact h₁₆.mpr ⟨U, a, hsurj, het, hcomp⟩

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

end RelativeFM.Spaces.Smooth
