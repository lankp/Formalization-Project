/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.Tags.Attribute
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.Birational.Defs
public import SchemeTheory.MorphismsOfSchemes.Dominant.FunctionFieldMap
public import SchemeTheory.MorphismsOfSchemes.Normalization.Functorial
public import SchemeTheory.MorphismsOfSchemes.NormalizationIn.Defs
public import SchemeTheory.MorphismsOfSchemes.Properties.Excellent
import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition
import SchemeTheory.ChowHomologyAndChernClasses.CohenMacaulay
import SchemeTheory.ChowHomologyAndChernClasses.DominantMorphisms
import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
import SchemeTheory.ChowHomologyAndChernClasses.JacobsonDimension
import SchemeTheory.ChowHomologyAndChernClasses.OrderOfVanishing
import SchemeTheory.MorphismsOfSchemes.Birational.StrictTransform.Basic
import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
import SchemeTheory.MorphismsOfSchemes.Normalization.RelativeSmoothBaseChange
import SchemeTheory.MorphismsOfSchemes.NormalizationIn.Basic
import SchemeTheory.MorphismsOfSchemes.NormalizationIn.Dominant
import SchemeTheory.MorphismsOfSchemes.NormalizationIn.GenericFibre
import SchemeTheory.MorphismsOfSchemes.Properties.ExcellentCriteria
import SchemeTheory.PropertiesOfSchemes.Ample.Defs
import SchemeTheory.Schemes.Glueing.ProjectiveLinePoints
import SchemeTheory.Varieties.AmpleDimensionOne.Basic
import SchemeTheory.Varieties.CurveLocalRing.Basic
import SchemeTheory.Varieties.NoetherianDimensionOne.GloballyGenerated

/-!
# Normalizations in a finite algebra along a birational morphism

Let `h : Y ⟶ W` be a proper birational morphism of integral schemes and `L` a reduced finite algebra
over the function field.  The normalization of `Y` in `L` maps to that of `W` in `L`, and this
morphism is again proper and birational.

## Main results

* `AlgebraicGeometry.Scheme.exists_isIntegral_and_bijective_dominantFunctionFieldMap`: `Y` is
  integral and excellent, with the function field of `W`.
* `AlgebraicGeometry.Scheme.existsUnique_normalizationIn_hom`: the morphism $h_L$ exists and is
  unique.
* `AlgebraicGeometry.Scheme.isProper_and_isBirational_of_comp_fromNormalizationIn`: $h_L$ is proper,
  birational, and an isomorphism over the inverse image of $U_h$.

## Implementation notes

The print glues the inclusions of integral closures over affine open subschemes to $h_L$.
AxiomMath's `AlgebraicGeometry.Scheme.Hom.normalizationMap` [Stacks, Tag 035J] is this morphism.

## References

* [Lan26m, Lemma 9.17]
* [Stacks Project, Tag 035J](https://stacks.math.columbia.edu/tag/035J)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Limits Order

universe u

namespace AlgebraicGeometry.Scheme

variable {W Y : Scheme.{u}}

/-- A morphism which factors through a monomorphism is its own base change along it. -/
private theorem isPullback_id_of_mono {X U V : Scheme.{u}} {i : U ⟶ V} [Mono i] {f' : X ⟶ U}
    {g : X ⟶ V} (hf : f' ≫ i = g) : IsPullback (𝟙 X) f' g i := by
  simpa [hf] using (IsPullback.id_horiz f').paste_vert (IsKernelPair.id_of_mono i)

/-- If `m` is the base change of an open immersion `i : U ⟶ W` along `g`, and the base change of `p`
along `m` is an isomorphism, then `p` is an isomorphism over the inverse image of `U`. -/
private theorem isIso_morphismRestrict_of_isPullback {N V Z : Scheme.{u}} {g : V ⟶ W} {U : W.Opens}
    {m : N ⟶ V} {q : N ⟶ U} (hm : IsPullback m q g U.ι) {p : Z ⟶ V} {n : N ⟶ Z}
    (hn : IsPullback n (𝟙 N) p m) : IsIso (p ∣_ (g ⁻¹ᵁ U)) := by
  have h₁ := (isPullback_morphismRestrict p (g ⁻¹ᵁ U)).flip
  have h₂ := (isPullback_morphismRestrict g U).w.symm
  let k := hm.lift (g ⁻¹ᵁ U).ι (g ∣_ U) h₂
  have hk : k ≫ m = (g ⁻¹ᵁ U).ι := hm.lift_fst ..
  have hw : (p ⁻¹ᵁ g ⁻¹ᵁ U).ι ≫ p = (p ∣_ (g ⁻¹ᵁ U) ≫ k) ≫ m := by
    rw [Category.assoc, hk, h₁.w]
  have h₃ : IsPullback (hn.lift _ _ hw) (p ∣_ (g ⁻¹ᵁ U)) (𝟙 N) k :=
    IsPullback.of_right (by rwa [hn.lift_fst, hk]) (by rw [hn.lift_snd]) hn
  exact h₃.isIso_snd_of_isIso

/-- Let `h : Y ⟶ W` be an isomorphism over an open subset `U` of `W` which contains the image of a
morphism `f : X ⟶ Y ⟶ W`.  Then the morphism from the normalization of `Y` in `X` to that of `W` in
`X` is an isomorphism over the inverse image of `U`: over `U` both are the normalization of `U`. -/
theorem Hom.isIso_normalizationMap_morphismRestrict {X : Scheme.{u}} (f : X ⟶ Y) (h : Y ⟶ W)
    {f₁ : X ⟶ W} (hf : f ≫ h = f₁)
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f₁] [QuasiSeparated f₁]
    {U : W.Opens} [IsIso (h ∣_ U)] (hU : f₁ ⁻¹ᵁ U = ⊤) :
    IsIso (normalizationMap f₁ f (𝟙 X) h (hf ▸ Category.id_comp _) ∣_
      (f₁.fromNormalization ⁻¹ᵁ U)) := by
  let j : U.toScheme ⟶ Y := inv (h ∣_ U) ≫ (h ⁻¹ᵁ U).ι
  have hj : IsPullback j (𝟙 _) h U.ι := by
    simpa using (IsPullback.of_horiz_isIso (fst := inv (h ∣_ U)) (snd := 𝟙 _) (f := h ∣_ U)
      (g := 𝟙 _) ⟨by simp⟩).paste_horiz
        (isPullback_morphismRestrict h U).flip
  let f' : X ⟶ U.toScheme := IsOpenImmersion.lift U.ι f₁ (by
    rintro _ ⟨x, rfl⟩
    simpa using (hU.ge (Set.mem_univ x) : x ∈ f₁ ⁻¹ᵁ U))
  have hf' : f' ≫ U.ι = f₁ := IsOpenImmersion.lift_fac ..
  have hfj : f' ≫ j = f := by
    have h₂ := hj.lift_snd f f' (hf.trans hf'.symm)
    rw [Category.comp_id] at h₂
    exact h₂ ▸ hj.lift_fst f f' (hf.trans hf'.symm)
  have : QuasiCompact f' := by
    have : QuasiCompact (f' ≫ U.ι) := hf' ▸ inferInstance
    exact .of_comp f' U.ι
  have : QuasiSeparated f' := by
    have : QuasiSeparated (f' ≫ U.ι) := hf' ▸ inferInstance
    exact .of_comp f' U.ι
  have s₁ := isPullback_id_of_mono hf'
  have s₂ := isPullback_id_of_mono hfj
  have p₁ := isPullback_normalizationMap_of_smooth f₁ U.ι s₁
  have p₂ := isPullback_normalizationMap_of_smooth f j s₂
  refine isIso_morphismRestrict_of_isPullback p₁ (n := normalizationMap f f' (𝟙 X) j s₂.w)
    (IsPullback.of_bot (v₂₁ := f'.fromNormalization) (v₂₂ := f₁.fromNormalization) (h₃₁ := U.ι)
      ?_ ?_ p₁)
  · rw [normalizationMap_fromNormalization]
    simpa using p₂.paste_vert hj
  · rw [Category.id_comp]
    refine normalizationMap_unique _ _ _ _ s₁.w _ ?_ ?_
    · rw [← Category.assoc, toNormalization_normalizationMap, Category.assoc,
        toNormalization_normalizationMap, Category.id_comp]
    · rw [Category.assoc, normalizationMap_fromNormalization, ← Category.assoc,
        normalizationMap_fromNormalization, Category.assoc, hj.w, Category.id_comp]

/-- If `f` and `g ∘ f` are bijective onto their targets, then so is `g`. -/
private theorem bijOn_of_bijOn_comp {α β γ : Type*} {f : α → β} {g : β → γ} {s : Set α} {t : Set β}
    {u : Set γ} (hf : Set.BijOn f s t) (hgf : Set.BijOn (g ∘ f) s u) : Set.BijOn g t u := by
  rw [← hf.image_eq]
  exact ⟨Set.mapsTo_image_iff.2 hgf.mapsTo, hgf.injOn.image_of_comp, by
    simpa only [Set.SurjOn, Set.image_comp] using hgf.surjOn⟩

section FunctionField

variable [AlgebraicGeometry.IsIntegral W] [AlgebraicGeometry.IsIntegral Y] {L : CommRingCat.{u}}

/-- **Lemma 9.17** (`lem:vanishing-finite-models`), the morphism $h_L$.

Source statement: "For the normalization $g_Y\colon Y_L \to Y$ of $Y$ in $L$, there exists a unique
morphism $h_L\colon Y_L \to V$ with $g \circ h_L = h \circ g_Y$ which induces the identity of $L$ at
the generic points."

The morphism `h` need only be dominant.  If it is birational, then it identifies the function fields
of `Y` and `W`; hence every finite `K`-algebra arises from a finite algebra `ψ` over the function
field of `Y`. -/
@[paper Lan26m "lem:vanishing-finite-models" "(the morphism h_L)"]
theorem existsUnique_normalizationIn_hom (h : Y ⟶ W) [IsDominant h] (ψ : Y.functionField ⟶ L) :
    ∃! hL : normalizationIn ψ ⟶
        normalizationIn (CommRingCat.ofHom (dominantFunctionFieldMap h) ≫ ψ),
      hL ≫ fromNormalizationIn _ = fromNormalizationIn ψ ≫ h ∧
        toNormalizationIn ψ ≫ hL = toNormalizationIn _ := by
  have hf := specOfFunctionField_comp h ψ
  refine ⟨Hom.normalizationMap _ _ (𝟙 _) h (by rw [Category.id_comp, hf]),
    ⟨Hom.normalizationMap_fromNormalization .., ?_⟩, fun k hk ↦ ?_⟩
  · exact (Hom.toNormalization_normalizationMap ..).trans (Category.id_comp _)
  · exact Hom.normalizationMap_unique _ _ _ _ _ k (hk.2.trans (Category.id_comp _).symm) hk.1

/-- **Lemma 9.17** (`lem:vanishing-finite-models`), the scheme `Y`.

Source statement: "[…] let $h\colon Y \to W$ be a proper birational morphism with $Y$ normal.  Then
$Y$ is integral and excellent, and $h$ identifies its function field with $K$." -/
@[paper Lan26m "lem:vanishing-finite-models" "(the scheme Y)"]
theorem exists_isIntegral_and_bijective_dominantFunctionFieldMap {W Y : Scheme.{u}}
    [AlgebraicGeometry.IsIntegral W] (hW : IsExcellentScheme W) [IsNormal Y] (h : Y ⟶ W)
    [LocallyOfFiniteType h] (hh : IsBirational h) :
    ∃ (_ : AlgebraicGeometry.IsIntegral Y) (_ : IsDominant h),
      Function.Bijective (dominantFunctionFieldMap h) ∧ IsExcellentScheme Y := by
  obtain ⟨η, hη, hηW⟩ := hh.bijOn.surjOn (genericPoint_mem_genericPoints W)
  have hs (y : Y) : η ⤳ y := by
    have hy := hh.bijOn.mapsTo (Y.componentGenericPoint y).2
    rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hy
    exact hh.bijOn.injOn (Y.componentGenericPoint y).2 hη (hy.trans hηW.symm) ▸
      Y.componentGenericPoint_specializes y
  have hc : closure {η} = Set.univ :=
    Set.eq_univ_of_forall fun y ↦ specializes_iff_mem_closure.1 (hs y)
  have : IrreducibleSpace Y := (irreducibleSpace_def Y).2
    (show IsIrreducible Set.univ from hc ▸ isIrreducible_singleton.closure)
  have : IsReduced Y := isReduced_of_isNormal Y
  have hY : AlgebraicGeometry.IsIntegral Y := isIntegral_of_irreducibleSpace_of_isReduced Y
  have hd : IsDominant h := ⟨fun w ↦ closure_mono (Set.singleton_subset_iff.2
    (show genericPoint W ∈ Set.range h from ⟨η, hηW⟩))
      (specializes_iff_mem_closure.1 (genericPoint_specializes w))⟩
  exact ⟨hY, hd, DCAG.Chow.bijective_dominantFunctionFieldMap_of_isBirational h hh,
    (isQuasiExcellentScheme_and_isExcellentScheme_of_locallyOfFiniteType h).2 hW⟩

/-- **Lemma 9.17** (`lem:vanishing-finite-models`), the properties of $h_L$.

Source statement: "The morphism $h_L$ is proper and birational, and it is an isomorphism over
$|g|^{-1}(U_h)$."

The last claim says that the inverse image of $U_h$ is contained in the largest open subset over
which $h_L$ is an isomorphism.  It suffices that `W` is quasi-excellent. -/
@[paper Lan26m "lem:vanishing-finite-models" "(properties of h_L)"]
theorem isProper_and_isBirational_of_comp_fromNormalizationIn [IsNoetherian W] [IsNormal W]
    (hW : IsQuasiExcellentScheme W) (h : Y ⟶ W) [IsProper h] [IsDominant h] (hh : IsBirational h)
    [_root_.IsReduced L] (ψ : Y.functionField ⟶ L) (hψ : ψ.hom.Finite)
    {hL : normalizationIn ψ ⟶ normalizationIn (CommRingCat.ofHom (dominantFunctionFieldMap h) ≫ ψ)}
    (h₁ : hL ≫ fromNormalizationIn _ = fromNormalizationIn ψ ≫ h)
    (h₂ : toNormalizationIn ψ ≫ hL = toNormalizationIn _) :
    IsProper hL ∧ IsBirational hL ∧ fromNormalizationIn _ ⁻¹ᵁ h.isoOpen ≤ hL.isoOpen := by
  have hY := (isQuasiExcellentScheme_and_isExcellentScheme_of_locallyOfFiniteType h).1 hW
  have := isFinite_fromNormalizationIn ψ hψ hY
  have hp : IsProper hL := by
    have : IsProper (hL ≫ fromNormalizationIn _) := h₁ ▸ inferInstance
    exact .of_comp hL (fromNormalizationIn _)
  have hη : genericPoint W ∈ h.isoOpen := by
    have h0 : coheight (genericPoint W) = 0 :=
      coheight_eq_zero.2 fun w _ ↦ le_iff_specializes.2 (genericPoint_specializes w)
    exact mem_isoOpen_of_coheight_le_one h hh (h0.trans_le zero_le_one)
  have hf := specOfFunctionField_comp h ψ
  have hU : fromNormalizationIn _ ⁻¹ᵁ h.isoOpen ≤ hL.isoOpen := by
    have := Hom.isIso_normalizationMap_morphismRestrict (specOfFunctionField ψ) h hf
      (specOfFunctionField_preimage _ hη)
    rw [← Hom.normalizationMap_unique _ _ _ _ (by rw [Category.id_comp, hf]) hL
      (h₂.trans (Category.id_comp _).symm) h₁] at this
    exact hL.isGreatest_isoOpen.2 this
  have hφ : (CommRingCat.ofHom (dominantFunctionFieldMap h) ≫ ψ).hom.Finite :=
    hψ.comp (.of_surjective _
      (DCAG.Chow.bijective_dominantFunctionFieldMap_of_isBirational h hh).surjective)
  refine ⟨hp, isBirational_of_bijOn_of_isIso_stalkMap hL ?_ fun y hy ↦ ?_, hU⟩
  · exact bijOn_of_bijOn_comp (bijOn_toNormalizationIn ψ hψ)
      ((bijOn_toNormalizationIn _ hφ).congr fun p _ ↦ congr($(h₂.symm) p))
  · obtain ⟨p, -, rfl⟩ := (bijOn_toNormalizationIn ψ hψ).surjOn hy
    refine isIso_stalkMap_of_isIso_restrict hL hL.isoOpen (hU ?_)
    have hp' : hL (toNormalizationIn ψ p) = toNormalizationIn _ p := congr($h₂ p)
    rw [hp']
    have hg := fromNormalizationIn_toNormalizationIn_apply
      (CommRingCat.ofHom (dominantFunctionFieldMap h) ≫ ψ) p
    exact (hg.symm ▸ hη :)

end FunctionField

end AlgebraicGeometry.Scheme
