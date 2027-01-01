/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.Defs
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.LocalReduction.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.ClosedPointLocalRing
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Noetherian
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.Regular
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.RegularBaseChange
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.Isomorphism
import Preliminaries.CommutativeAlgebra.AdicCompletion.ResidueField
import Preliminaries.Tags.Attribute
import SchemeTheory.PropertiesOfSchemes.Noetherian
import SchemeTheory.TopologiesOnSchemes.FppfAdicCompletion
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.AlgebraSpectra
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.CompletedHenselization
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.HenselianBase
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.IndexTests

/-!
# The index of the closed fibre over a local ring with property (EQ)

Let `A` be a Noetherian local ring whose completion has property (EQ), and let `g : Y ⟶ Spec A` be a
proper morphism from a regular algebraic space with `𝒪 ≅ Rg_*𝒪_Y`.  Then the closed fibre of `g` has
index `1`.

## Main results

In the namespace `DCAG.DirectImageLocalization`:

* `eulerIndex_pullback_eq_one_of_essSurj_quotientPush`: the index is `1` if the functor `Φ` over the
  closed point is essentially surjective.
* `HasEquivalenceDirectImages.hasFibreIndexOne`: the closed fibre of a regular space over a
  Noetherian local ring whose completion has property (EQ) has index `1`, if `𝒪 ≅ Rg_*𝒪_Y` (Lemma
  11.4).

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 11.4.

## Tags

Euler characteristic, index, closed fibre, completion, local ring
-/

public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry (yonedaSpace)
open AlgebraicGeometry AlgebraicGeometry.Space IsLocalRing AlgebraicGeometry.BigFppfOver

universe u

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {Y : AlgebraicSpaces B S hS}

section Affine

variable {U : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U)]
  [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)] {g : Y ⟶ Affine.space U} {x : Pts (Affine.space U)}

/-- Let `(R, 𝔪, k)` be a Noetherian local ring with closed point `x` and `g : Y ⟶ Spec R` a proper
morphism of algebraic spaces.  If the functor `Φ` over `x` is essentially surjective, then the fibre
of `g` over `x` has index `1`: the residue field is the direct image of an object supported on the
fibre, and this makes the index `1` (`hasFibreIndexOne_of_iso_residueField`).  The fibre is taken
over any monomorphism that represents `x`. -/
theorem eulerIndex_pullback_eq_one_of_essSurj_quotientPush
    (hU : IsNoetherianSpace (Affine.space U)) (hg : IsProperHom g) (hx : IsClosedPt x)
    (h : (quotientPush g hU hg hx).EssSurj)
    {r : Representative (Affine.space U)} (hr : r.Represents x) (hm : Mono r.hom.hom) :
    eulerIndex (hk := r.contained) (σ := r.toBase) (pullback.snd g r.hom) = 1 := by
  refine eulerIndex_pullback_eq_one_of_forall_exists_iso_push g hU hg hx (fun M hM ↦ ?_) hr hm
  let N : (DbCohSupported (Affine.space U) {x}).FullSubcategory := ⟨M, hM⟩
  let Q := (quotientPush g hU hg hx).objPreimage N
  let E := (toSupportedQuotient g {x}).objPreimage Q
  let e := (quotientPushIso g hU hg hx).symm.app E ≪≫ (quotientPush g hU hg hx).mapIso
    ((toSupportedQuotient g {x}).objObjPreimageIso Q) ≪≫
      (quotientPush g hU hg hx).objObjPreimageIso N
  exact ⟨E.obj, E.property, ⟨((DbCohSupported (Affine.space U) {x}).ι.mapIso e).symm⟩⟩

end Affine

section Completion

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {T : BigFppfOver B S hS}
  {g : Y ⟶ yonedaSpace B S hS T}
  {s : Pts (yonedaSpace B S hS T)}

/-- A homomorphism from a local ring `A` to a field with kernel the maximal ideal factors through
the completion of `A`. -/
private theorem exists_comp_algebraMap_adicCompletion_eq {k : Type u} [Field k] (φ : A →+* k)
    (hφ : maximalIdeal A ≤ RingHom.ker φ) :
    ∃ ψ : AdicCompletion (maximalIdeal A) A →+* k,
      ψ.comp (algebraMap A (AdicCompletion (maximalIdeal A) A)) = φ := by
  let ρ := RingEquiv.ofBijective _ (AdicCompletion.residueField_map_bijective A)
  refine ⟨((Ideal.Quotient.lift (maximalIdeal A) φ hφ).comp ρ.symm.toRingHom).comp (residue _),
    RingHom.ext fun a ↦ ?_⟩
  exact congrArg (Ideal.Quotient.lift (maximalIdeal A) φ hφ) (ρ.symm_apply_apply (residue A a))

/-- The morphism of a representative of a point of a represented space is the morphism of the site
given by its value. -/
private theorem representative_hom_eq (r : Representative (yonedaSpace B S hS T)) :
    representedSpaceMap B S hS (T' := r.siteObject B S hS _) (T := T) r.value = r.hom :=
  ObjectProperty.hom_ext _ (yonedaEquiv.eq_symm_apply.2 (yonedaEquiv_yoneda_map _))

/-- A morphism `Spec k ⟶ Spec A` with image the closed point factors through the spectrum of the
completion of `A`. -/
private theorem exists_comp_specAlgHom_adicCompletion_eq
    (e : (toScheme B S hS).obj T ≅ Spec (.of A))
    (hC : B.Contains (Spec (.of (AdicCompletion (maximalIdeal A) A)))) (hs : IsClosedPt s)
    {r : Representative (yonedaSpace B S hS T)} (hr : r.Represents s) :
    ∃ d : r.siteObject B S hS _ ⟶ specAlg e (AdicCompletion (maximalIdeal A) A) hC,
      d ≫ specAlgHom e hC = r.value := by
  let φ : CommRingCat.of A ⟶ .of r.carrier := Spec.preimage ((toScheme B S hS).map r.value ≫ e.hom)
  have hφ : Spec.map φ = (toScheme B S hS).map r.value ≫ e.hom := Spec.map_preimage _
  have h : Spec.map φ (closedPoint r.carrier) = closedPoint A := by
    rw [hφ, ← pointsToScheme_eq_closedPoint_of_isClosedPt e hs]
    exact congrArg (fun x ↦ e.hom (pointsToScheme B S hS T x)) hr
  obtain ⟨ψ, hψ⟩ := exists_comp_algebraMap_adicCompletion_eq φ.hom fun a ha ↦ by
    have ha' : a ∈ (Spec.map φ (closedPoint r.carrier)).asIdeal := h ▸ ha
    have : φ.hom a ∈ maximalIdeal r.carrier := ha'
    rwa [maximalIdeal_eq_bot] at this
  obtain ⟨d, hd, -⟩ := exists_comp_specAlgHom_eq e hC (c := r.value) (Iso.refl _) ψ
    (hφ.symm.trans (by rw [hψ]; exact (Category.id_comp _).symm))
  exact ⟨d, hd⟩

/-- The index of the fibre of a proper morphism `g : Y ⟶ Spec A` over the closed point is `1` if the
fibre of `Y ×_A Spec A^ ⟶ Spec A^` over every monomorphism that represents the closed point has
index `1`, as `A` and its completion `A^` have the same residue field (transitivity of fibre
products). -/
private theorem hasFibreIndexOne_of_adicCompletion (e : (toScheme B S hS).obj T ≅ Spec (.of A))
    (hC : B.Contains (Spec (.of (AdicCompletion (maximalIdeal A) A)))) (hg : IsProperHom g)
    (hs : IsClosedPt s)
    {s' : Pts (yonedaSpace B S hS (specAlg e (AdicCompletion (maximalIdeal A) A) hC))}
    (hs' : IsClosedPt s')
    (h : ∀ r : Representative (yonedaSpace B S hS (specAlg e _ hC)), r.Represents s' →
      Mono r.hom.hom → eulerIndex (hk := r.contained) (σ := r.toBase)
        (pullback.snd (pullback.snd g (representedSpaceMap B S hS (specAlgHom e hC))) r.hom) = 1) :
    HasFibreIndexOne g s := by
  let c := representedSpaceMap B S hS (specAlgHom e hC)
  have : IsNoetherian ((toScheme B S hS).obj T) := .of_iso e
  obtain ⟨(r : Representative _), hr, hr', -⟩ := isDecentSpace_of_isNoetherianSpace
    (isNoetherian_yoneda_of_isNoetherian T) s
  obtain ⟨d, hd⟩ := exists_comp_specAlgHom_adicCompletion_eq e hC hs hr
  let r' : Representative (yonedaSpace B S hS (specAlg e _ hC)) := { r with value := d }
  have hrd : r.hom = r'.hom ≫ c := by
    rw [← representative_hom_eq r, ← representative_hom_eq r', ← hd]
    exact (schemeSpaceFunctor B S hS).map_comp d _
  have hm : Mono r'.hom.hom :=
    have : Mono (r'.hom.hom ≫ c.hom) := by
      rwa [← ObjectProperty.FullSubcategory.comp_hom, ← hrd]
    mono_of_mono _ c.hom
  have hrs : r'.Represents s' := (ptsMap_representedSpaceMap_eq_iff (toScheme_map_specAlgHom e hC)
    (AdicCompletion.isNoetherianRing_and_flat_and_map_maximalIdeal_eq A).2.2.1 hs hs' _).1 <| by
      rw [← hr]
      exact congrArg (fun v ↦ (show Representative (yonedaSpace B S hS T) from
        { r with value := v }).point) hd
  have h' (q : _ ⟶ yonedaSpace B S hS T) (hq : q = r'.hom ≫ c) :
      eulerIndex (hk := r.contained) (σ := r.toBase) (pullback.snd g q) = 1 := by
    subst hq
    exact (eulerIndex_pullback_snd_pullback_snd hg _ _).symm.trans (h r' hrs hm)
  exact ⟨r, hr, hr', h' _ hrd⟩

/-- **Lemma 11.4** (`lem:index-eq`): let `A` be a Noetherian local ring whose completion has
property (EQ), and let `g : Y ⟶ Spec A` be a proper morphism from a regular algebraic space with
`𝒪 ≅ Rg_*𝒪_Y`.  Then the fibre of `g` over the closed point `s` has index `1`.

Source statement: "Let $(A,\mathfrak{m},k)$ be a Noetherian local ring such that $\widehat{A}$ has
property $(\textrm{EQ})$. Consider a proper morphism $g\colon Y \to \operatorname{Spec}(A)$ such
that $Y$ is a regular Noetherian algebraic space and $g$ satisfies
$\mathcal{O}_{\operatorname{Spec}(A)} \cong \mathbf{R}g_\ast\mathcal{O}_Y$. Then
$d(Y \times_{\operatorname{Spec}(A)} \operatorname{Spec}(k)) = 1$."

The scheme `Spec A` is given as an object `T` of the site with an isomorphism `T ≅ Spec A`.  The
space `Y` is Noetherian because it is proper over `Spec A`.  If the site contains `Spec A`, it
contains the spectrum of the completion
(`AlgebraicGeometry.BigFppfSite.contains_spec_adicCompletion`), so the hypothesis is
not empty of content. -/
@[paper Lan26m "lem:index-eq"]
theorem HasEquivalenceDirectImages.hasFibreIndexOne
    (H : HasEquivalenceDirectImages B S hS (AdicCompletion (maximalIdeal A) A))
    (e : (toScheme B S hS).obj T ≅ Spec (.of A)) (hg : IsProperHom g) (hY : IsRegularSpace Y)
    (h : IsStructureUnitIso g) (hs : IsClosedPt s) : HasFibreIndexOne g s := by
  let Ac := AdicCompletion (maximalIdeal A) A
  obtain ⟨_, _, hm, -⟩ := AdicCompletion.isNoetherianRing_and_flat_and_map_maximalIdeal_eq A
  have hC : B.Contains (Spec (.of Ac)) := B.contains_spec_adicCompletion
    ((Scheme.size_congr e).symm.trans_lt T.left.property) (maximalIdeal A)
  have hc := toScheme_map_specAlgHom e hC
  let e' := specAlgIso e hC
  have : IsNoetherian ((toScheme B S hS).obj (specAlg e Ac hC)) := .of_iso e'
  have hT := isNoetherian_yoneda_of_isNoetherian (specAlg e Ac hC)
  obtain ⟨s', hs'⟩ := exists_isClosedPt e'
  have hp := BaseChange.isProperHom_snd (f₂ := representedSpaceMap B S hS (specAlgHom e hC)) hg
  have hY' := (isRegularSpace_and_isNoetherianSpace_of_isPullback hm e e' _ hc
    (IsPullback.of_hasPullback g _) hg hY).1
  have : IsAffine ((toScheme B S hS).obj (specAlg e Ac hC)) := .of_isIso e'.hom
  have : IsNoetherianRing Γ((toScheme B S hS).obj (specAlg e Ac hC), ⊤) :=
    isNoetherianRing_of_ringEquiv _ (functionsEquiv e')
  have : IsLocalRing Γ((toScheme B S hS).obj (specAlg e Ac hC), ⊤) :=
    (functionsEquiv e').isLocalRing
  exact hasFibreIndexOne_of_adicCompletion e hC hg hs hs' fun r hr hr' ↦
    eulerIndex_pullback_eq_one_of_essSurj_quotientPush hT hp hs'
      (H e' _ hT hp hs' hY' (h.pullback_snd_of_flat hc hg)).essSurj hr hr'

end Completion

end DCAG.DirectImageLocalization
