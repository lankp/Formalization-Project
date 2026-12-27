/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Points.Residual
public import FourierMukai.BaseChange.BoundedCoherent.Coherent
public import FourierMukai.Examples.EllipticFibration.FibreField
public import FourierMukai.Examples.EllipticFibration.FibreScheme
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.FinitePresentation
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.Gorenstein.Invariance
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.Gorenstein.Locus

/-!
# Base change of elliptic fibrations

The base change of an elliptic fibration `f : Y ⟶ X` of algebraic spaces along a morphism
`g : T ⟶ X` from a Noetherian algebraic space is an elliptic fibration.  In particular, for
elliptic fibrations `X ⟶ S` and `Y ⟶ S`, both projections of `X ×_S Y` are elliptic fibrations,
and so is `Y ×_S Y ⟶ Y`.

## Main results

* `fibreIsScheme_iff_exists_isPullback`: the fibre over a field-valued point is a scheme with
  property `P` exactly when there is a cartesian square with a scheme over the field with `P`.
* `IsEllipticFibration.of_isPullback`: base change along a morphism from a Noetherian space.
* `isEllipticFibration_pullback`: the projections of the product of two elliptic fibrations.
* `IsEllipticFibration.pullback_snd_self`: the projection `Y ×_S Y ⟶ Y`.

## References

* [GL26, Example 11.3]
* [Stacks Project, Tags 03BT, 04WP, 0E19, 0BY9]
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Examples.Elliptic

open FourierMukai.AlgebraicSpace.Elliptic

open FourierMukai.AlgebraicSpace

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y T : AlgebraicSpaces B S hS} {f : Y ⟶ X}

/-! ### Fibres as cartesian squares -/

/-- The fibre of `f : Y ⟶ X` over a field-valued point `x : Spec k ⟶ X` is a `k`-scheme with
property `P` if and only if there is a cartesian square of algebraic spaces with sides `f` and
`x`, whose fourth corner is a scheme `W` with `P (W ⟶ Spec k)`. -/
theorem fibreIsScheme_iff_exists_isPullback
    {P : ∀ {k : Type u} [Field k] {Z : Scheme.{u}}, (Z ⟶ Spec (.of k)) → Prop}
    {x : Representative X} :
    FibreIsScheme P f x ↔
      ∃ (W : BigFppfOver B S hS) (π : W ⟶ x.siteObject B S hS X.1) (q : schemeSpace W ⟶ Y),
        IsPullback q (schemeSpaceMap π) f x.hom ∧
          @P x.carrier _ ((BigFppfOver.toScheme B S hS).obj W)
            ((BigFppfOver.toScheme B S hS).map π) := by
  constructor
  · intro h
    obtain ⟨W, π, e, he, hP⟩ := fibreIsScheme_iff.1 h
    let e' : schemeSpace W ≅ pullback f x.hom := (ObjectProperty.fullyFaithfulι _).preimageIso e
    have he' : e'.hom ≫ pullback.snd f x.hom = schemeSpaceMap π := InducedCategory.hom_ext he
    exact ⟨W, π, e'.hom ≫ pullback.fst f x.hom,
      .of_iso_pullback ⟨(Category.assoc _ _ _).trans ((e'.hom ≫= pullback.condition).trans
        ((Category.assoc _ _ _).symm.trans (he' =≫ x.hom)))⟩ e' rfl he', hP⟩
  · rintro ⟨W, π, q, sq, hP⟩
    exact fibreIsScheme_iff.2 ⟨W, π, (ObjectProperty.ι _).mapIso sq.isoPullback,
      congrArg (fun t ↦ t.hom) sq.isoPullback_hom_snd, hP⟩

/-- A cartesian square of schemes in the site gives a cartesian square of algebraic spaces. -/
theorem isPullback_schemeSpaceMap {U V W Z : BigFppfOver B S hS} {a : U ⟶ V} {b : U ⟶ W}
    {c : V ⟶ Z} {d : W ⟶ Z} (sq : IsPullback a b c d) :
    IsPullback (schemeSpaceMap a) (schemeSpaceMap b) (schemeSpaceMap c) (schemeSpaceMap d) :=
  .of_map (ObjectProperty.ι _) (InducedCategory.hom_ext (sq.map yoneda).w) (sq.map yoneda)

/-- **Genus one curves stay so after extension of the field**: if the fibre of a proper morphism
`f` over `y : Spec k ⟶ X` is a geometrically integral curve of genus one and `Spec ℓ ⟶ X`
factors through `y`, there is a cartesian square over `Spec ℓ ⟶ X` whose fourth corner is a
geometrically integral curve of genus one over `ℓ` (Stacks 0BY9). -/
theorem exists_isPullback_of_factorization (hf : IsProperHom f) {y r : Representative X}
    (hy : FibreIsScheme IsGenusOneCurve f y)
    (b : r.siteObject B S hS X.1 ⟶ y.siteObject B S hS X.1) (hb : fieldMap b ≫ y.hom = r.hom) :
    ∃ (W : BigFppfOver B S hS) (π : W ⟶ r.siteObject B S hS X.1) (q : schemeSpace W ⟶ Y),
      IsPullback q (schemeSpaceMap π) f r.hom ∧
        @IsGenusOneCurve r.carrier _ _ ((BigFppfOver.toScheme B S hS).map π) := by
  obtain ⟨W, π, q, sq, hπ⟩ := fibreIsScheme_iff_exists_isPullback.1 hy
  have : IsProper ((BigFppfOver.toScheme B S hS).map π) := (isProper_yoneda_map_iff π).1
    ((isProper_isStableUnderBaseChange B S hS).of_isPullback sq hf)
  let φ : CommRingCat.of y.carrier ⟶ .of r.carrier :=
    Spec.preimage ((BigFppfOver.toScheme B S hS).map b)
  let : Algebra y.carrier r.carrier := φ.hom.toAlgebra
  have hφ : Spec.map (CommRingCat.ofHom (algebraMap y.carrier r.carrier)) =
      (BigFppfOver.toScheme B S hS).map b := Spec.map_preimage _
  have sqW := IsPullback.of_hasPullback π b
  have sqS : IsPullback ((BigFppfOver.toScheme B S hS).map (pullback.fst π b))
      ((BigFppfOver.toScheme B S hS).map (pullback.snd π b))
      ((BigFppfOver.toScheme B S hS).map π)
      (Spec.map (CommRingCat.ofHom (algebraMap y.carrier r.carrier))) := by
    rw [hφ]
    exact sqW.map (BigFppfOver.toScheme B S hS)
  refine ⟨pullback π b, pullback.snd π b, schemeSpaceMap (pullback.fst π b) ≫ q, ?_,
    IsGenusOneCurve.of_isPullback _ r.carrier _ _ sqS hπ⟩
  rw [← hb]
  exact (isPullback_schemeSpaceMap sqW).paste_horiz sq

/-! ### Base change -/

/-- **Two field-valued points along a morphism**: for `g : T ⟶ X`, a field-valued point `t` of
`T` and a field-valued point `y` of `X` that represents `g(t)`, there are a field-valued point
`t'` of `T` with the same class as `t`, a field-valued point `r` of `X` and a morphism `b` from
`r` to `y` over `X`, such that `r` is `g ∘ t'` (Stacks 03BT). -/
theorem exists_representative_factorization (g : T ⟶ X) (t : Representative T)
    (y : Representative X) (h : y.point = ptsMap g t.point) :
    ∃ (r : Representative X) (b : r.siteObject B S hS X.1 ⟶ y.siteObject B S hS X.1)
      (s : r.space ⟶ T), (ofHom s).point = t.point ∧ s ≫ g = r.hom ∧
        fieldMap b ≫ y.hom = r.hom := by
  have ht : ptsMap g t.point = (ofHom (t.hom ≫ g)).point := by
    rw [← ptsMap_tautological, ← ofHom_hom t, ← ptsMap_tautological, hom_ofHom]
    exact (pointsMap_comp_apply B S hS _ _ _).symm
  obtain ⟨r, a, b, ha, hb⟩ := exists_common_representative (ofHom (t.hom ≫ g)) y
    (ht.symm.trans h.symm)
  let c : r.space ⟶ t.space := fieldMap (x := ofHom (t.hom ≫ g)) a
  refine ⟨r, b, c ≫ t.hom, ?_, ?_, hb⟩
  · calc
      (ofHom (c ≫ t.hom)).point =
          ptsMap (c ≫ t.hom) (tautological hS r.contained r.toBase).point :=
        (ptsMap_tautological _).symm
      _ = ptsMap t.hom (ptsMap c (tautological hS r.contained r.toBase).point) :=
        pointsMap_comp_apply B S hS c.hom t.hom.hom _
      _ = ptsMap t.hom (tautological hS t.contained t.toBase).point :=
        congrArg _ (pts_fieldSpace_eq hS t.contained t.toBase _)
      _ = (ofHom t.hom).point := ptsMap_tautological _
      _ = t.point := by rw [ofHom_hom]
  · rw [← ha, hom_ofHom]
    exact Category.assoc _ _ _

section BaseChange

variable {Y' : AlgebraicSpaces B S hS} {q : Y' ⟶ Y} {f' : Y' ⟶ T}
  {g : T ⟶ X}

/-- **Base change of a Gorenstein morphism**: if `f : Y ⟶ X` is proper and Gorenstein with `X`
Noetherian, then its base change along any morphism `g : T ⟶ X` is Gorenstein (the Gorenstein
locus of a flat morphism locally of finite presentation commutes with base change,
Stacks 0E19). -/
theorem isGorensteinHom_of_isPullback (sq : IsPullback q f' f g) (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (hG : IsGorensteinHom f) : IsGorensteinHom f' := by
  have hflat : IsFlat B S hS f.hom := (isFlat_iff_forall_isFlatAt B S hS f.hom).2 fun y ↦ (hG y).1
  have hlfp : IsLocallyOfFinitePresentation B S hS f.hom :=
    (isFinitePresentation_of_isFiniteType B S hS Y.2 X.2 f.hom hX.2.2 hf.2.1
      (isQuasiSeparated_of_isSeparated B S hS hf.1)).1
  have sq' := AlgebraicSpaces.isPullback_hom B S hS sq
  have hcomm : sq'.isoPullback.hom ≫ pullback.snd f.hom g.hom = f'.hom ≫ (Iso.refl _).hom := by
    rw [IsPullback.isoPullback_hom_snd, Iso.refl_hom, Category.comp_id]
  intro p
  refine (isGorensteinAt_iso_iff B S hS sq'.isoPullback (Iso.refl _) _ _ hcomm p).2 ?_
  have h := Set.ext_iff.1 (isGorensteinAt_pullback_locus B S hS f g hflat hlfp)
    (pointsMap B S hS _ sq'.isoPullback.hom p)
  rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_ofPred_eq] at h
  exact h.2 (hG _)

/-- **Base change of an elliptic fibration**: if `f : Y ⟶ X` is an elliptic fibration and
`g : T ⟶ X` is a morphism from a Noetherian algebraic space, then the base change of `f` along
`g` is an elliptic fibration.  A point of `T` has a representative `Spec ℓ ⟶ T` whose composite
with `g` factors through a representative `Spec k ⟶ X` with a good fibre `C`; the fibre over
`Spec ℓ` is then the base change of `C` along `ℓ / k`. -/
theorem IsEllipticFibration.of_isPullback (hf : IsEllipticFibration f)
    (sq : IsPullback q f' f g) (hT : IsNoetherianSpace T) : IsEllipticFibration f' := by
  have hp : IsProperHom f' :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback sq hf.isProper
  refine ⟨hT, BaseChange.isNoetherianSpace_of_isProperHom _ hT hp, hp,
    isGorensteinHom_of_isPullback sq hf.isNoetherian_base hf.isProper hf.isGorenstein, fun p ↦ ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t : Representative T, t.point = p := Quot.exists_rep p
  obtain ⟨y, hy, hfy⟩ := hf.fibre (ptsMap g t.point)
  obtain ⟨r, b, s, hs, hsg, hb⟩ := exists_representative_factorization g t y hy
  obtain ⟨W, π, c, sqW, hπ⟩ := exists_isPullback_of_factorization hf.isProper hfy b hb
  rw [← hsg] at sqW
  have hw : c ≫ f = (schemeSpaceMap π ≫ s) ≫ g := sqW.w.trans (Category.assoc _ _ _).symm
  refine ⟨ofHom s, hs, fibreIsScheme_iff_exists_isPullback.2 ⟨W, π, sq.lift c _ hw, ?_, hπ⟩⟩
  rw [hom_ofHom]
  exact .of_right (by rwa [sq.lift_fst]) (sq.lift_snd _ _ _) sq

/-- The base change `Y ×_X T ⟶ T` of an elliptic fibration `Y ⟶ X` along a morphism `T ⟶ X` from
a Noetherian algebraic space is an elliptic fibration. -/
theorem IsEllipticFibration.pullback_snd (hf : IsEllipticFibration f) (g : T ⟶ X)
    (hT : IsNoetherianSpace T) : IsEllipticFibration (pullback.snd f g) :=
  hf.of_isPullback (.of_hasPullback f g) hT

/-- The base change `T ×_X Y ⟶ T` of an elliptic fibration `Y ⟶ X` along a morphism `T ⟶ X` from
a Noetherian algebraic space is an elliptic fibration. -/
theorem IsEllipticFibration.pullback_fst (hf : IsEllipticFibration f) (g : T ⟶ X)
    (hT : IsNoetherianSpace T) : IsEllipticFibration (pullback.fst g f) :=
  hf.of_isPullback (IsPullback.of_hasPullback g f).flip hT

/-- **Example 11.3** (`ex:elliptic_fibrations`), self-products: if `f : Y ⟶ X` is an elliptic
fibration, so is the projection `Y ×_X Y ⟶ Y`.

Source statement: "More generally, if $Y\to S$ is an elliptic fibration, then
$Y\times_S Y\to Y$ is an elliptic fibration." -/
@[paper GL26 "ex:elliptic_fibrations" "self-product"]
theorem IsEllipticFibration.pullback_snd_self (hf : IsEllipticFibration f) :
    IsEllipticFibration (pullback.snd f f) :=
  hf.pullback_snd f hf.isNoetherian_source

/-- **Example 11.3** (`ex:elliptic_fibrations`), products: if `g : T ⟶ X` and `f : Y ⟶ X` are
elliptic fibrations, so are both projections of `T ×_X Y`.

Source statement: "In fact, if $Y\to S$ and $X\to S$ are elliptic fibrations, then the natural
projections of $X\times_S Y$ to $X$ and $Y$ are elliptic fibrations." -/
@[paper GL26 "ex:elliptic_fibrations" "product"]
theorem isEllipticFibration_pullback (hg : IsEllipticFibration g)
    (hf : IsEllipticFibration f) :
    IsEllipticFibration (pullback.fst g f) ∧ IsEllipticFibration (pullback.snd g f) :=
  ⟨hf.pullback_fst g hg.isNoetherian_source, hg.pullback_snd f hf.isNoetherian_source⟩

end BaseChange

end FourierMukai.Examples.Elliptic
