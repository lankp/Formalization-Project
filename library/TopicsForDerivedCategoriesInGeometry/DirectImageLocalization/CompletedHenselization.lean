/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.RegularBaseChange
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Completion
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.HenselianBase
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Noetherian
import Preliminaries.CommutativeAlgebra.AdicCompletion.ResidueField
import Preliminaries.CommutativeAlgebra.Henselian.Criteria
import Preliminaries.CommutativeAlgebra.Henselian.HenselizationMinimalPrimes
import Preliminaries.Tags.Attribute
import SchemeTheory.PropertiesOfSchemes.Noetherian
import SchemeTheory.TopologiesOnSchemes.HenselizationSize
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.FactorizationDescent

/-!
# Reduction to the completed strict henselization

Let `R` be a Noetherian local ring, and `R''` the completion of the strict henselization of the
completion of `R`: a complete Noetherian local ring with separably closed residue field.  Let `f : Y
⟶ Spec R` be a proper morphism with `𝒪 ≅ Rf_*𝒪_Y`, and `p` its base change to `R''`.  Then `p` has
the same properties, its source is regular if `Y` is regular, and the functor `Φ` of `f` over the
closed point is fully faithful if that of `p` is.

## Main results

* `isProperHom_and_isStructureUnitIso_pullback_snd_completion_strictHenselization`: the properties
  of the base change, in the namespace `DCAG.DirectImageLocalization`.
* `full_and_faithful_quotientPush_of_completion_strictHenselization`: the descent of full
  faithfulness, in the same namespace.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Theorem 5.6.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 04GM.

## Tags

completion, strict henselization, derived direct image, Verdier quotient, fully faithful
-/

public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Space IsLocalRing AlgebraicGeometry.BigFppfOver

universe u

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {T T' : BigFppfOver B S hS} {c : T' ⟶ T} {Y : AlgebraicSpaces B S hS}
  {f : Y ⟶ Space.yonedaSpace B S hS T}
  {x : Pts (Space.yonedaSpace B S hS T)} {x' : Pts (Space.yonedaSpace B S hS T')}

/-- The spectrum of a Noetherian ring is a Noetherian algebraic space. -/
private theorem isNoetherianSpace_of_iso_spec {V : BigFppfOver B S hS} {C : Type u} [CommRing C]
    [IsNoetherianRing C] (e : (toScheme B S hS).obj V ≅ Spec (.of C)) :
    IsNoetherianSpace (Space.yonedaSpace B S hS V) :=
  have : IsNoetherian ((toScheme B S hS).obj V) := .of_iso e
  isNoetherian_yoneda_of_isNoetherian V

/-- The morphism of spectra of a flat homomorphism of rings is flat. -/
private theorem isFlatHom_representedSpaceMap_of_flat {R R' : Type u} [CommRing R] [CommRing R']
    {ψ : R →+* R'} (hψ : ψ.Flat) {e : (toScheme B S hS).obj T ≅ Spec (.of R)}
    {e' : (toScheme B S hS).obj T' ≅ Spec (.of R')}
    (hc : (toScheme B S hS).map c ≫ e.hom = e'.hom ≫ Spec.map (CommRingCat.ofHom ψ)) :
    IsFlatHom (representedSpaceMap B S hS c) :=
  let := ψ.toAlgebra
  have : Module.Flat R R' := hψ
  isFlatHom_representedSpaceMap hc

/-- The composite of two flat morphisms of schemes of the site is flat. -/
private theorem isFlatHom_representedSpaceMap_comp {T'' : BigFppfOver B S hS} {d : T'' ⟶ T'}
    (hd : IsFlatHom (representedSpaceMap B S hS d))
    (hc : IsFlatHom (representedSpaceMap B S hS c)) :
    IsFlatHom (representedSpaceMap B S hS (d ≫ c)) := by
  have h : representedSpaceMap B S hS (d ≫ c) = representedSpaceMap B S hS d ≫
      representedSpaceMap B S hS c := (schemeSpaceFunctor B S hS).map_comp d c
  rw [h]
  exact isFlat_comp B S hS (isAlgebraicSpace_yoneda B S hS _) (isAlgebraicSpace_yoneda B S hS _)
    (isAlgebraicSpace_yoneda B S hS _) _ _ hd hc

/-- Let `f : Y ⟶ Spec R` be proper with `𝒪 ≅ Rf_*𝒪_Y`, and `Spec R'' ⟶ Spec R' ⟶ Spec R` flat.  If
`Φ` is fully faithful for the base change of `Y` to `R''`, then it is so for the base change to
`R''` of the base change to `R'`. -/
theorem full_and_faithful_quotientPush_snd_snd {T'' : BigFppfOver B S hS} {d : T'' ⟶ T'}
    {b : T'' ⟶ T} (w : d ≫ c = b) (hf : IsProperHom f) (h : IsStructureUnitIso f)
    (hc : IsFlatHom (representedSpaceMap B S hS c)) (hd : IsFlatHom (representedSpaceMap B S hS d))
    (hT'' : IsNoetherianSpace (Space.yonedaSpace B S hS T''))
    (hp : IsProperHom (pullback.snd f (representedSpaceMap B S hS b)))
    (hp' : IsProperHom (pullback.snd (pullback.snd f (representedSpaceMap B S hS c))
      (representedSpaceMap B S hS d))) {x'' : Pts (Space.yonedaSpace B S hS T'')}
    (hx : IsClosedPt x'')
    (H : (quotientPush _ hT'' hp hx).Full ∧ (quotientPush _ hT'' hp hx).Faithful) :
    (quotientPush _ hT'' hp' hx).Full ∧ (quotientPush _ hT'' hp' hx).Faithful := by
  have hw : representedSpaceMap B S hS b =
      representedSpaceMap B S hS d ≫ representedSpaceMap B S hS c :=
    w ▸ (schemeSpaceFunctor B S hS).map_comp d c
  have hb : IsFlatHom (representedSpaceMap B S hS b) := w ▸ isFlatHom_representedSpaceMap_comp hd hc
  let i := (IsPullback.of_hasPullback f (representedSpaceMap B S hS b)).isoIsPullback _ _
    (hw ▸ (IsPullback.of_hasPullback _ (representedSpaceMap B S hS d)).paste_horiz
      (IsPullback.of_hasPullback f (representedSpaceMap B S hS c)))
  exact full_and_faithful_quotientPush_of_iso i (by simp [i]) hT'' hp' hp
    ((h.pullback_snd hf hc).pullback_snd (BaseChange.isProperHom_snd hf) hd)
    (h.pullback_snd hf hb) hx H

/-- **Lemma 2.19** for a homomorphism of rings and the chosen fibre product. -/
private theorem isRegularSpace_pullback {R R' : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [CommRing R'] [IsLocalRing R'] [IsNoetherianRing R'] {ψ : R →+* R'}
    [IsLocalHom ψ] (hψ : ψ.Flat) (hm : (maximalIdeal R).map ψ = maximalIdeal R')
    (hs : @Algebra.IsSeparable (ResidueField R) (ResidueField R') _ _
      (ResidueField.map ψ).toAlgebra)
    {e : (toScheme B S hS).obj T ≅ Spec (.of R)} {e' : (toScheme B S hS).obj T' ≅ Spec (.of R')}
    (hc : (toScheme B S hS).map c ≫ e.hom = e'.hom ≫ Spec.map (CommRingCat.ofHom ψ))
    (hf : IsProperHom f) (hY : IsRegularSpace Y) :
    IsRegularSpace (pullback f (representedSpaceMap B S hS c)) :=
  let := ψ.toAlgebra
  have : Module.Flat R R' := hψ
  have : IsLocalHom (algebraMap R R') := ‹IsLocalHom ψ›
  have : Algebra.IsSeparable (ResidueField R) (ResidueField R') := by
    convert hs
    exact Algebra.algebra_ext _ _ fun r ↦ by obtain ⟨r, rfl⟩ := residue_surjective r; rfl
  (isRegularSpace_and_isNoetherianSpace_of_isPullback hm e e' c hc
    (IsPullback.of_hasPullback _ _) hf hY).1

/-- The completion of a strict henselization `A` of a Noetherian local ring `R` is flat over `R`,
and its maximal ideal is generated by that of `R`. -/
private theorem flat_and_map_maximalIdeal_eq {R A : Type u} [CommRing R] [IsLocalRing R]
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra R A]
    (K : Type u) [Field K] [Algebra (ResidueField R) K] [IsHenselization R K A] :
    ((algebraMap A (AdicCompletion (maximalIdeal A) A)).comp (algebraMap R A)).Flat ∧
      (maximalIdeal R).map ((algebraMap A (AdicCompletion (maximalIdeal A) A)).comp
        (algebraMap R A)) = maximalIdeal (AdicCompletion (maximalIdeal A) A) := by
  have : Module.Flat R A := IsHenselization.flat (L := K)
  obtain ⟨-, -, hm, -⟩ := AdicCompletion.isNoetherianRing_and_flat_and_map_maximalIdeal_eq A
  exact ⟨(RingHom.flat_algebraMap_iff.2 inferInstance).comp
    (RingHom.flat_algebraMap_iff.2 inferInstance), (Ideal.map_map _ _).symm.trans
      ((congrArg _ (IsHenselization.map_maximalIdeal (R := R) (L := K))).trans hm)⟩

/-- Descent from the completion of a strict henselization `A` of a henselian Noetherian local ring
`R` to `R`. -/
private theorem full_and_faithful_quotientPush_of_henselianLocalRing {R A : Type u} [CommRing R]
    [HenselianLocalRing R] [IsNoetherianRing R] [CommRing A] [IsLocalRing A] [Algebra R A]
    (K : Type u) [Field K] [Algebra (ResidueField R) K] [IsSepClosure (ResidueField R) K]
    [IsHenselization R K A] {e : (toScheme B S hS).obj T ≅ Spec (.of R)}
    {e' : (toScheme B S hS).obj T' ≅ Spec (.of (AdicCompletion (maximalIdeal A) A))}
    (hc : (toScheme B S hS).map c ≫ e.hom = e'.hom ≫ Spec.map (CommRingCat.ofHom
      ((algebraMap A (AdicCompletion (maximalIdeal A) A)).comp (algebraMap R A))))
    (hf : IsProperHom f) (h : IsStructureUnitIso f)
    (hT : IsNoetherianSpace (Space.yonedaSpace B S hS T))
    (hT' : IsNoetherianSpace (Space.yonedaSpace B S hS T'))
    (hp : IsProperHom (pullback.snd f (representedSpaceMap B S hS c)))
    (hx : IsClosedPt x) (hx' : IsClosedPt x')
    (H : (quotientPush _ hT' hp hx').Full ∧ (quotientPush _ hT' hp hx').Faithful) :
    (quotientPush f hT hf hx).Full ∧ (quotientPush f hT hf hx).Faithful := by
  have : Algebra.IsAlgebraic (ResidueField R) K :=
    have := IsSepClosure.separable (k := ResidueField R) (K := K); inferInstance
  have : IsNoetherianRing A := isNoetherianRing_of_isHenselization (A := R) K
  have : Module.Flat R A := IsHenselization.flat (L := K)
  have hR : B.Contains (Spec (.of R)) := (Scheme.size_congr e).symm.trans_lt T.left.property
  have hA : B.Contains (Spec (.of A)) := B.contains_spec_of_isHenselization hR K A
  obtain ⟨d, h₁, hd⟩ := exists_comp_specAlgHom_eq e hA e' _ hc
  have hc₁ := toScheme_map_specAlgHom e hA
  obtain ⟨x₁, hx₁⟩ := exists_isClosedPt (specAlgIso e hA)
  have hp₁ : IsProperHom (pullback.snd f (representedSpaceMap B S hS (specAlgHom e hA))) :=
    BaseChange.isProperHom_snd hf
  have hT₁ := isNoetherianSpace_of_iso_spec (specAlgIso e hA)
  have H₁ := full_and_faithful_quotientPush_snd_snd h₁ hf h (isFlatHom_representedSpaceMap hc₁)
    (isFlatHom_representedSpaceMap hd) hT' hp (BaseChange.isProperHom_snd hp₁) hx' H
  exact full_and_faithful_quotientPush_of_isHenselization K hc₁ hf h hT hT₁ hp₁ hx hx₁
    ((full_and_faithful_quotientPush_iff_adicCompletion (h.pullback_snd_of_flat hc₁ hf) hd hp₁ hT₁
      hT' _ hx₁ hx').2.2 H₁)

section

variable {R A : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing A]
  [IsLocalRing A] [Algebra (AdicCompletion (maximalIdeal R) R) A]
  (K : Type u) [Field K] [Algebra (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
  [IsSepClosure (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
  [IsHenselization (AdicCompletion (maximalIdeal R) R) K A]

include K in
/-- The residue field extension of `R → R''`, for the completion `R''` of a strict henselization `A`
of the completion of `R`, is separable. -/
private theorem isSeparable_residueField_adicCompletion [IsNoetherianRing A]
    {ψ : R →+* AdicCompletion (maximalIdeal A) A} [IsLocalHom ψ]
    (h : ψ = (algebraMap A (AdicCompletion (maximalIdeal A) A)).comp
      ((algebraMap (AdicCompletion (maximalIdeal R) R) A).comp
        (algebraMap R (AdicCompletion (maximalIdeal R) R)))) :
    @Algebra.IsSeparable (ResidueField R) (ResidueField (AdicCompletion (maximalIdeal A) A)) _ _
      (ResidueField.map ψ).toAlgebra := by
  let := (ResidueField.map ψ).toAlgebra
  let Rc := AdicCompletion (maximalIdeal R) R
  let Ac := AdicCompletion (maximalIdeal A) A
  obtain ⟨-, -, -, hk₁⟩ := AdicCompletion.isNoetherianRing_and_flat_and_map_maximalIdeal_eq R
  obtain ⟨-, -, -, hk₃⟩ := AdicCompletion.isNoetherianRing_and_flat_and_map_maximalIdeal_eq A
  obtain ⟨ε, hε⟩ := IsHenselization.exists_residueFieldEquiv (R := Rc) (L := K) (Rh := A)
  have := IsSepClosure.separable (k := ResidueField Rc) (K := K)
  refine .of_equiv_equiv (RingEquiv.ofBijective _ hk₁).symm
    (ε.trans (RingEquiv.ofBijective _ hk₃)) (RingHom.ext fun a ↦ ?_)
  obtain ⟨b, rfl⟩ := (RingEquiv.ofBijective _ hk₁).surjective a
  obtain ⟨r, rfl⟩ := residue_surjective b
  refine (congrArg (ResidueField.map ψ)
    ((RingEquiv.ofBijective _ hk₁).symm_apply_apply (residue R r))).trans
    ((congrArg (residue Ac) (RingHom.congr_fun h r)).trans ?_)
  exact (congrArg (ResidueField.map (algebraMap A Ac)) (hε (algebraMap R Rc r))).symm

variable {e : (toScheme B S hS).obj T ≅ Spec (.of R)}
  {e' : (toScheme B S hS).obj T' ≅ Spec (.of (AdicCompletion (maximalIdeal A) A))}

include K in
/-- **Theorem 5.6 (1)** (`thm:residue-proper`): let `R` be a Noetherian local ring, `R''` the
completion of the strict henselization of the completion of `R`, and `f : Y ⟶ Spec R` a proper
morphism with `𝒪 ≅ Rf_*𝒪_Y`.  The base change `p` of `f` to `R''` is a proper morphism of Noetherian
algebraic spaces with `𝒪 ≅ Rp_*𝒪`, and its source is regular if `Y` is regular.  Here `T` and `T'`
are the schemes `Spec R` and `Spec R''` over the base `S`, and `A` is a strict henselization of the
completion of `R`.

Source statement: "Let $(R,\mathfrak{m},k)$ be a Noetherian local ring with closed point $x$.
Suppose $f\colon Y \to \operatorname{Spec}(R)$ is a proper morphism of Noetherian algebraic spaces
satisfying $\mathcal{O}_{\operatorname{Spec}(R)} \cong \mathbf{R}f_\ast\mathcal{O}_Y$. Define $k^s$
to be a separable closure of $k$. Denote by $R^{\prime\prime} :=
\widehat{(\widehat{R})^{\textrm{sh}}}$ the completion of the strict Henselization of $\widehat{R}$
with respect to $k \subseteq k^s$. Set $x^{\prime\prime}$ to be its closed point and $p\colon Y
\times_{\operatorname{Spec}(R)} \operatorname{Spec}(R^{\prime\prime}) \to
\operatorname{Spec}(R^{\prime\prime})$ to be the projection. Then the following hold: (1) The
morphism $p$ is a proper morphism of Noetherian algebraic spaces satisfying the condition of
[Definition 2.7]. If $Y$ is regular, then so is $Y \times_{\operatorname{Spec}(R)}
\operatorname{Spec}(R^{\prime\prime})$."

The space `Y` is Noetherian because it is proper over `Spec R`. -/
@[paper Lan26m "thm:residue-proper"]
theorem isProperHom_and_isStructureUnitIso_pullback_snd_completion_strictHenselization
    (hc : (toScheme B S hS).map c ≫ e.hom = e'.hom ≫ Spec.map (CommRingCat.ofHom
      ((algebraMap A (AdicCompletion (maximalIdeal A) A)).comp
        ((algebraMap (AdicCompletion (maximalIdeal R) R) A).comp
          (algebraMap R (AdicCompletion (maximalIdeal R) R))))))
    (hf : IsProperHom f) (h : IsStructureUnitIso f) :
    IsNoetherianSpace (Space.yonedaSpace B S hS T') ∧
      IsNoetherianSpace (pullback f (representedSpaceMap B S hS c)) ∧
      IsProperHom (pullback.snd f (representedSpaceMap B S hS c)) ∧
      IsStructureUnitIso (pullback.snd f (representedSpaceMap B S hS c)) ∧
      (IsRegularSpace Y → IsRegularSpace (pullback f (representedSpaceMap B S hS c))) := by
  let Rc := AdicCompletion (maximalIdeal R) R
  have : IsNoetherianRing A := isNoetherianRing_of_isHenselization (A := Rc) K
  obtain ⟨-, hR, hm₁, -⟩ := AdicCompletion.isNoetherianRing_and_flat_and_map_maximalIdeal_eq R
  obtain ⟨hA, hm₂⟩ := flat_and_map_maximalIdeal_eq (R := Rc) (A := A) K
  let ψ := (algebraMap A (AdicCompletion (maximalIdeal A) A)).comp
    ((algebraMap Rc A).comp (algebraMap R Rc))
  have hψ₀ : ψ = ((algebraMap A (AdicCompletion (maximalIdeal A) A)).comp (algebraMap Rc A)).comp
      (algebraMap R Rc) := (RingHom.comp_assoc _ _ _).symm
  have hm : (maximalIdeal R).map ψ = maximalIdeal (AdicCompletion (maximalIdeal A) A) := by
    rw [hψ₀, ← Ideal.map_map, hm₁]
    exact hm₂
  have hψ : ψ.Flat := hψ₀ ▸ (RingHom.flat_algebraMap_iff.2 hR).comp hA
  have hN := isNoetherianSpace_of_iso_spec e'
  have hp : IsProperHom (pullback.snd f (representedSpaceMap B S hS c)) :=
    BaseChange.isProperHom_snd hf
  have : IsLocalHom ψ := ((local_hom_TFAE ψ).out 1 3).2 hm.le
  exact ⟨hN, BaseChange.isNoetherianSpace_of_isProperHom _ hN hp, hp,
    h.pullback_snd hf (isFlatHom_representedSpaceMap_of_flat hψ hc),
    isRegularSpace_pullback hψ hm (isSeparable_residueField_adicCompletion K rfl) hc hf⟩

omit [IsSepClosure (ResidueField (AdicCompletion (maximalIdeal R) R)) K] in
include K in
/-- The morphism from the spectrum of the completion of a strict henselization `A` of the completion
`Rc` of `R` to the spectrum of `Rc` is flat. -/
private theorem isFlatHom_representedSpaceMap_of_isHenselization
    {V : BigFppfOver B S hS} {d : T' ⟶ V}
    {ε : (toScheme B S hS).obj V ≅ Spec (.of (AdicCompletion (maximalIdeal R) R))}
    (hd : (toScheme B S hS).map d ≫ ε.hom = e'.hom ≫ Spec.map (CommRingCat.ofHom
      ((algebraMap A (AdicCompletion (maximalIdeal A) A)).comp
        (algebraMap (AdicCompletion (maximalIdeal R) R) A)))) :
    IsFlatHom (representedSpaceMap B S hS d) :=
  have : IsNoetherianRing A :=
    isNoetherianRing_of_isHenselization (A := AdicCompletion (maximalIdeal R) R) K
  isFlatHom_representedSpaceMap_of_flat (flat_and_map_maximalIdeal_eq K).1 hd

include K in
/-- **Theorem 5.6 (2)** (`thm:residue-ff`): let `R` be a Noetherian local ring, `R''` the completion
of the strict henselization of the completion of `R`, and `f : Y ⟶ Spec R` a proper morphism with `𝒪
≅ Rf_*𝒪_Y`.  If `Φ` is fully faithful for the base change of `f` to `R''` over the closed point,
then it is so for `f`.  Here `T` and `T'` are the schemes `Spec R` and `Spec R''` over the base `S`,
and `A` is a strict henselization of the completion of `R`.

Source statement: [in the setting quoted at (1)] "If $\Phi^{\{x^{\prime\prime}\}}_p$ is fully
faithful, then so is $\Phi^{\{x\}}_f$." -/
@[paper Lan26m "thm:residue-ff"]
theorem full_and_faithful_quotientPush_of_completion_strictHenselization
    (hc : (toScheme B S hS).map c ≫ e.hom = e'.hom ≫ Spec.map (CommRingCat.ofHom
      ((algebraMap A (AdicCompletion (maximalIdeal A) A)).comp
        ((algebraMap (AdicCompletion (maximalIdeal R) R) A).comp
          (algebraMap R (AdicCompletion (maximalIdeal R) R))))))
    (hf : IsProperHom f) (h : IsStructureUnitIso f)
    (hT : IsNoetherianSpace (Space.yonedaSpace B S hS T))
    (hT' : IsNoetherianSpace (Space.yonedaSpace B S hS T'))
    (hp : IsProperHom (pullback.snd f (representedSpaceMap B S hS c)))
    (hx : IsClosedPt x) (hx' : IsClosedPt x')
    (H : (quotientPush _ hT' hp hx').Full ∧ (quotientPush _ hT' hp hx').Faithful) :
    (quotientPush f hT hf hx).Full ∧ (quotientPush f hT hf hx).Faithful := by
  have : HenselianLocalRing (AdicCompletion (maximalIdeal R) R) :=
    henselianLocalRing_of_isAdicComplete_maximalIdeal _
  have hR : B.Contains (Spec (.of R)) := (Scheme.size_congr e).symm.trans_lt T.left.property
  have hRc := B.contains_spec_adicCompletion hR (maximalIdeal R)
  obtain ⟨d, h₁, hd⟩ := exists_comp_specAlgHom_eq e hRc e'
    ((algebraMap A (AdicCompletion (maximalIdeal A) A)).comp
      (algebraMap (AdicCompletion (maximalIdeal R) R) A)) hc
  have hc₁ := toScheme_map_specAlgHom e hRc
  obtain ⟨x₁, hx₁⟩ := exists_isClosedPt (specAlgIso e hRc)
  have hp₁ : IsProperHom (pullback.snd f (representedSpaceMap B S hS (specAlgHom e hRc))) :=
    BaseChange.isProperHom_snd hf
  have hT₁ := isNoetherianSpace_of_iso_spec (specAlgIso e hRc)
  have H₁ := full_and_faithful_quotientPush_snd_snd h₁ hf h (isFlatHom_representedSpaceMap hc₁)
    (isFlatHom_representedSpaceMap_of_isHenselization K hd) hT' hp (BaseChange.isProperHom_snd hp₁)
    hx' H
  exact (full_and_faithful_quotientPush_iff_adicCompletion h hc₁ hf hT hT₁ hp₁ hx hx₁).2.2
    (full_and_faithful_quotientPush_of_henselianLocalRing K hd hp₁ (h.pullback_snd_of_flat hc₁ hf)
      hT₁ hT' _ hx₁ hx' H₁)

end

end DCAG.DirectImageLocalization
