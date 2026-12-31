/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/ThickeningMorphism/Filtration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import SchemeTheory.MoreOnMorphisms.Thickenings

/-!
# The filtration of a thickening of finite order

Let `t : S ⟶ S'` be a closed immersion with ideal sheaf `I`.  The closed subschemes of the powers `I
^ (i + 1)` form a filtration `S = V(I) ⟶ V(I ^ 2) ⟶ ⋯ ⟶ S'` by thickenings of first order.

## Main definitions

* `DCAG.Thickenings.PowerFiltration.baseLevel`, `DCAG.Thickenings.PowerFiltration.baseInclusion`:
  the closed subscheme `V(I ^ (i + 1))` and its inclusion.
* `DCAG.Thickenings.PowerFiltration.baseStep`: the inclusion `V(I ^ (i + 1)) ⟶ V(I ^ (i + 2))`.
* `DCAG.Thickenings.PowerFiltration.baseInitialMap`: the morphism `S ⟶ V(I)`.

## Main results

* `DCAG.Thickenings.PowerFiltration.baseStep_firstOrder`: each step is a thickening of first order.
* `DCAG.Thickenings.PowerFiltration.baseInitialMap_isIso`: `S = V(I)`.
* `DCAG.Thickenings.PowerFiltration.baseInclusion_isIso`: `V(I ^ (n + 1)) = S'` if `I ^ (n + 1) =
  0`.

## References

* [Stacks Project, Tag 04EX](https://stacks.math.columbia.edu/tag/04EX)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace DCAG.Thickenings.PowerFiltration

universe u

/-- The closed subscheme `V(I ^ (i + 1))` of `S'`, for the ideal sheaf `I` of `t`. -/
abbrev baseLevel {S S' : Scheme.{u}} (t : S ⟶ S') (i : ℕ) : Scheme.{u} :=
  (t.ker ^ (i + 1)).subscheme

/-- The inclusion of `V(I ^ (i + 1))` in `S'`. -/
abbrev baseInclusion {S S' : Scheme.{u}} (t : S ⟶ S') (i : ℕ) :
    baseLevel t i ⟶ S' :=
  (t.ker ^ (i + 1)).subschemeι

/-- The canonical morphism `S ⟶ V(I)`. -/
def baseInitialMap {S S' : Scheme.{u}} (t : S ⟶ S') :
    S ⟶ baseLevel t 0 :=
  t.toImage ≫ eqToHom (show t.image = baseLevel t 0 by
    simp [baseLevel, Scheme.Hom.image])

/-- The inclusion `V(I ^ (i + 1)) ⟶ V(I ^ (i + 2))`. -/
def baseStep {S S' : Scheme.{u}} (t : S ⟶ S') (i : ℕ) :
    baseLevel t i ⟶ baseLevel t (i + 1) :=
  Scheme.IdealSheafData.inclusion (by
    intro U
    exact Ideal.pow_le_pow_right (Nat.le_succ (i + 1)))

/-- The inclusions `V(I ^ (i + 1)) ⟶ V(I ^ (i + 2)) ⟶ S'` compose to the inclusion in `S'`. -/
lemma baseStep_comp_inclusion {S S' : Scheme.{u}} (t : S ⟶ S') (i : ℕ) :
    baseStep t i ≫ baseInclusion t (i + 1) = baseInclusion t i := by
  change Scheme.IdealSheafData.inclusion _ ≫ _ = _
  exact Scheme.IdealSheafData.inclusion_subschemeι _

/-- The square of an ideal is zero if and only if that of its inverse image under a bijective ring
map is. -/
private lemma comap_pow_two_eq_bot_iff {R T : Type*} [CommRing R] [CommRing T] (e : R →+* T)
    (he : Function.Bijective e) (K : Ideal T) : (K.comap e) ^ 2 = ⊥ ↔ K ^ 2 = ⊥ := by
  rw [← Ideal.map_eq_bot_iff_of_injective he.1, Ideal.map_pow,
    Ideal.map_comap_of_surjective e he.2]

/-- For `I ≤ J`, the map `V(J) ⟶ V(I)` of affine charts is a closed immersion. -/
private lemma isClosedImmersion_glueDataObjHom {X : Scheme.{u}} {I J : X.IdealSheafData}
    (h : I ≤ J) (U : X.affineOpens) :
    IsClosedImmersion (Scheme.IdealSheafData.glueDataObjHom h U) :=
  IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.factor_surjective (h U))

/-- For `I ≤ J` and `J * J ≤ I`, the ideal sheaf of `V(J) ⟶ V(I)` on an affine chart has square
zero. -/
private lemma glueDataObjHom_ker_sq {X : Scheme.{u}} (I J : X.IdealSheafData)
    (h : I ≤ J) (hsq : J * J ≤ I) (U : X.affineOpens) :
    (Scheme.IdealSheafData.glueDataObjHom h U).ker ^ 2 = ⊥ := by
  let q := Ideal.Quotient.factor (h U)
  let f := Scheme.IdealSheafData.glueDataObjHom h U
  have _ : IsAffine (I.glueDataObj U) := inferInstanceAs (IsAffine (Spec _))
  have _ : IsAffine (J.glueDataObj U) := inferInstanceAs (IsAffine (Spec _))
  have _ : IsClosedImmersion f := isClosedImmersion_glueDataObjHom h U
  let Wtop : (I.glueDataObj U).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let eI : Γ(I.glueDataObj U, Wtop) ≃+* (Γ(X, U) ⧸ I.ideal U) :=
    (Scheme.ΓSpecIso (CommRingCat.of (Γ(X, U) ⧸ I.ideal U))).commRingCatIsoToRingEquiv
  let eJ : Γ(J.glueDataObj U, ⊤) ≃+* (Γ(X, U) ⧸ J.ideal U) :=
    (Scheme.ΓSpecIso (CommRingCat.of (Γ(X, U) ⧸ J.ideal U))).commRingCatIsoToRingEquiv
  have hmap : eJ.toRingHom.comp f.appTop.hom = q.comp eI.toRingHom :=
    congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom q))
  have hker : RingHom.ker f.appTop.hom = Ideal.comap eI.toRingHom (RingHom.ker q) := by
    ext x
    have hh : eJ (f.appTop.hom x) = q (eI x) := RingHom.congr_fun hmap x
    change f.appTop.hom x = 0 ↔ eI x ∈ RingHom.ker q
    exact ⟨fun hx ↦ RingHom.mem_ker.mpr (by rw [← hh, hx, map_zero]),
      fun hx ↦ eJ.injective (by rw [hh, RingHom.mem_ker.mp hx, map_zero])⟩
  have hfac : (RingHom.ker q) ^ 2 = ⊥ := by
    rw [Ideal.Quotient.factor_ker (h U), ← Ideal.map_pow]
    refine le_bot_iff.mp fun x hx ↦ ?_
    obtain ⟨y, hy, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective (f := Ideal.Quotient.mk (I.ideal U))
        (hf := Ideal.Quotient.mk_surjective)).mp hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hsq U (by simpa [pow_two] using hy))
  apply Scheme.IdealSheafData.ext_of_isAffine
  change (f.ker.ideal Wtop) ^ 2 = ⊥
  rw [show f.ker.ideal Wtop = RingHom.ker f.appTop.hom from Scheme.Hom.ker_apply f Wtop, hker]
  exact (comap_pow_two_eq_bot_iff _ eI.bijective _).mpr hfac

/-- The affine chart of `V(I)` on the affine open `U` of `X`. -/
private def chartOpen {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    I.subscheme.affineOpens :=
  have : IsOpenImmersion (I.subschemeCover.f U) := I.subschemeCover.map_prop U
  have : IsAffine (I.glueDataObj U) := inferInstanceAs (IsAffine (Spec _))
  ⟨(I.subschemeCover.f U) ''ᵁ (⊤ : (Spec (I.subschemeCover.X U)).Opens),
    (I.subschemeCover.f U).isAffineOpen_iff_of_isOpenImmersion.mpr (isAffineOpen_top _)⟩

/-- The affine charts cover `V(I)`. -/
private lemma iSup_chartOpen_eq_top {X : Scheme.{u}} (I : X.IdealSheafData) :
    (⨆ U : X.affineOpens, (chartOpen I U).1) = ⊤ := by
  have (U : X.affineOpens) : (chartOpen I U).1 = I.subschemeι ⁻¹ᵁ U.1 := by
    have : IsOpenImmersion (I.subschemeCover.f U) := I.subschemeCover.map_prop U
    exact (Scheme.Hom.image_top_eq_opensRange _).trans (I.opensRange_subschemeCover_map U)
  exact (iSup_congr this).trans
    (I.subschemeι.iSup_preimage_eq_top (iSup_affineOpens_eq_top X))

/-- For `I ≤ J` and `J * J ≤ I`, the ideal of `V(J)` on an affine chart of `V(I)` has square zero.
-/
private lemma idealSheafInclusion_ker_ideal_chartOpen_sq {X : Scheme.{u}} (I J : X.IdealSheafData)
    (h : I ≤ J) (hsq : J * J ≤ I) (U : X.affineOpens) :
    ((Scheme.IdealSheafData.inclusion h).ker.ideal (chartOpen I U)) ^ 2 = ⊥ := by
  let f := Scheme.IdealSheafData.inclusion h
  let chartI := I.subschemeCover.f U
  let chartJ := J.subschemeCover.f U
  let g := Scheme.IdealSheafData.glueDataObjHom h U
  let Wtop : (Spec (I.subschemeCover.X U)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have _ : IsAffine (I.glueDataObj U) := inferInstanceAs (IsAffine (Spec _))
  have _ : IsAffine (J.glueDataObj U) := inferInstanceAs (IsAffine (Spec _))
  have _ : IsOpenImmersion chartI := I.subschemeCover.map_prop U
  have _ : IsOpenImmersion chartJ := J.subschemeCover.map_prop U
  have _ : IsClosedImmersion g := isClosedImmersion_glueDataObjHom h U
  have hrange : f ⁻¹ᵁ chartI.opensRange = chartJ.opensRange := by
    rw [Scheme.IdealSheafData.opensRange_subschemeCover_map,
      Scheme.IdealSheafData.opensRange_subschemeCover_map, ← Scheme.Hom.comp_preimage,
      Scheme.IdealSheafData.inclusion_subschemeι]
  have hpull : IsPullback g chartJ chartI f :=
    @IsOpenImmersion.isPullback _ _ _ _ g chartJ chartI f
      (J.subschemeCover.map_prop U) (I.subschemeCover.map_prop U)
      (Scheme.IdealSheafData.subSchemeCover_map_inclusion h U) hrange
  have hker := @Scheme.ker_ideal_of_isPullback_of_isOpenImmersion _ _ _ _
    f g chartJ chartI (I.subschemeCover.map_prop U) inferInstance hpull Wtop
  have hlocal : (g.ker.ideal Wtop) ^ 2 = ⊥ :=
    congrArg (fun K : (I.glueDataObj U).IdealSheafData ↦ K.ideal Wtop)
      (glueDataObjHom_ker_sq I J h hsq U)
  have hcomapSq :
      ((f.ker.ideal (chartOpen I U)).comap (chartI.appIso Wtop).inv.hom) ^ 2 = ⊥ :=
    (congrArg (fun K ↦ K ^ 2) hker).symm.trans hlocal
  exact (comap_pow_two_eq_bot_iff _
    (ConcreteCategory.bijective_of_isIso (chartI.appIso Wtop).inv) _).mp hcomapSq

/-- For ideal sheaves `I ≤ J` with `J * J ≤ I`, the ideal sheaf of `V(J)` in `V(I)` has square zero.
-/
private lemma idealSheafInclusion_ker_sq {X : Scheme.{u}} (I J : X.IdealSheafData)
    (h : I ≤ J) (hsq : J * J ≤ I) :
    (Scheme.IdealSheafData.inclusion h).ker ^ 2 = ⊥ :=
  Scheme.IdealSheafData.ext_of_iSup_eq_top (chartOpen I) (iSup_chartOpen_eq_top I)
    (idealSheafInclusion_ker_ideal_chartOpen_sq I J h hsq)

/-- The step `V(I ^ (i + 1)) ⟶ V(I ^ (i + 2))` is a thickening of first order. -/
lemma baseStep_firstOrder {S S' : Scheme.{u}} (t : S ⟶ S') (i : ℕ) :
    IsFirstOrderThickening (baseStep t i) := by
  refine ⟨?_, ?_⟩
  · change IsClosedImmersion (Scheme.IdealSheafData.inclusion _)
    infer_instance
  · let J := t.ker ^ (i + 1)
    let I := t.ker ^ (i + 2)
    have hIJ : I ≤ J := fun _ ↦ Ideal.pow_le_pow_right (Nat.le_succ (i + 1))
    have hsq : J * J ≤ I := by
      intro U
      change J.ideal U * J.ideal U ≤ I.ideal U
      dsimp [J, I]
      rw [← Submodule.pow_add _ (by lia)]
      exact Ideal.pow_le_pow_right (by lia)
    change (Scheme.IdealSheafData.inclusion hIJ).ker ^ 2 = ⊥
    exact idealSheafInclusion_ker_sq I J hIJ hsq

/-- The morphism `S ⟶ V(I)` is an isomorphism if `t` is a closed immersion. -/
lemma baseInitialMap_isIso {S S' : Scheme.{u}} (t : S ⟶ S')
    (ht : IsClosedImmersion t) : IsIso (baseInitialMap t) := by
  dsimp [baseInitialMap]
  infer_instance

/-- The composite `S ⟶ V(I) ⟶ S'` is `t`. -/
lemma baseInitialMap_comp_inclusion {S S' : Scheme.{u}} (t : S ⟶ S') :
    baseInitialMap t ≫ baseInclusion t 0 = t := by
  dsimp [baseInitialMap, baseInclusion, baseLevel]
  have hcomm := eqToHom_naturality
    (fun I : S'.IdealSheafData ↦ I.subschemeι) (by simp : t.ker ^ (0 + 1) = t.ker).symm
  calc
    (t.toImage ≫ eqToHom (show t.image = (t.ker ^ (0 + 1)).subscheme by
      simp [Scheme.Hom.image])) ≫ (t.ker ^ (0 + 1)).subschemeι =
        t.toImage ≫ (eqToHom (show t.image = (t.ker ^ (0 + 1)).subscheme by
          simp [Scheme.Hom.image]) ≫ (t.ker ^ (0 + 1)).subschemeι) := by
            rw [Category.assoc]
    _ = t.toImage ≫ t.ker.subschemeι := by
      rw [← hcomm]
      simp only [eqToHom_refl, Category.comp_id]
    _ = t := t.toImage_imageι

/-- If `I ^ (n + 1) = 0`, then the inclusion of `V(I ^ (n + 1))` in `S'` is an isomorphism. -/
lemma baseInclusion_isIso {S S' : Scheme.{u}} (t : S ⟶ S')
    {n : ℕ} (hn : t.ker ^ (n + 1) = ⊥) : IsIso (baseInclusion t n) := by
  change IsIso ((t.ker ^ (n + 1)).subschemeι)
  rwa [Scheme.isIso_subschemeι_iff_eq_bot]

end DCAG.Thickenings.PowerFiltration
