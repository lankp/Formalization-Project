/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.IntegralNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Localization.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Points.Residual
import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.Chow.ProperPushforwardDimensionDrop
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Points.OpenImmersion
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineOpenSubspaceOfRepr
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiLocallyQuasiSeparatedCodimensionZero

/-!
# Affine neighbourhoods of the generic point of an integral algebraic space

Let `W` be an integral Noetherian algebraic space with generic point `η`. The point `η` has
arbitrarily small open neighbourhoods which are affine schemes `Spec A`. The ring `A` is a
Noetherian domain, its fraction field is the residue field `κ(η)`, and `Spec κ(η) ⟶ W` is flat.

## Main results

* `DCAG.AlgebraicSpace.exists_isAffine_isOpenImmersion_mem_range`: the affine
  neighbourhoods.
* `DCAG.AlgebraicSpace.isNoetherianRing_and_isDomain_of_isOpenImmersion`: their rings.
* `DCAG.AlgebraicSpace.exists_isFractionRing_of_isOpenImmersion`: the residue field at the
  generic point is the fraction field.
* `DCAG.AlgebraicSpace.isFlatHom_of_isGenericPoint`: flatness of `Spec κ(η) ⟶ W`.

## Implementation notes

The residue field `κ(η)` of the source is the field `κ` of a monomorphism `Spec κ ⟶ W` representing
`η`. The statements are about every such monomorphism.

## References

* [Lan26m] P. Lank, Lemma 3.6.
* [Stacks] The Stacks Project, Tags 03E1 and 0ADC.

## Tags

integral, generic point, residue field, fraction field, algebraic space
-/

public section

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry (yonedaSpace)
open AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {W : AlgebraicSpaces B S hS}
  {η : Pts W} {T : BigFppfOver B S hS} {j : yonedaSpace B S hS T ⟶ W}

/-- A generic point of the whole space is the generic point of an irreducible component. -/
private theorem _root_.IsGenericPoint.mem_genericPoints {X : Type*} [TopologicalSpace X] {x : X}
    (hx : IsGenericPoint x Set.univ) : x ∈ genericPoints X := by
  have : IrreducibleSpace X := (irreducibleSpace_def _).2
    (show IsIrreducible Set.univ from hx.def ▸ isIrreducible_singleton.closure)
  change closure {x} ∈ irreducibleComponents X
  rw [hx.def, irreducibleComponents_eq_singleton]
  exact Set.mem_singleton _

/-- **Lemma 3.6 (1)** (`lem:triangulated-integral-affine`), the affine neighbourhoods: every open
set `U` of points of an integral Noetherian algebraic space `W` which contains the generic point `η`
contains the points of an open subspace of `W` which is an affine scheme and contains `η`.

Source statement: "An open subspace of $W$ containing $\eta$ always contains an open subspace
$W_0 = \operatorname{Spec}(A)$ of $W$ which is an affine scheme and contains $\eta$." -/
@[paper Lan26m "lem:triangulated-integral-affine" "(neighbourhood)"]
theorem exists_isAffine_isOpenImmersion_mem_range (hW : IsNoetherianSpace W)
    (hη : IsGenericPoint η Set.univ) {U : Set (Pts W)} (hU : IsOpen U) (hηU : η ∈ U) :
    ∃ (T : BigFppfOver B S hS) (j : yonedaSpace B S hS T ⟶ W),
      IsAffine ((BigFppfOver.toScheme B S hS).obj T) ∧ IsOpenImmersion B S hS j.hom ∧
        η ∈ Set.range (ptsMap j) ∧ Set.range (ptsMap j) ⊆ U := by
  obtain ⟨G, hG, _, ⟨y, hy⟩⟩ := exists_isRepresentable_isOpenSubspace_mem_range_of_mem_genericPoints
    B S hS W.1 W.2 hW.2.1 η hη.mem_genericPoints
  let e := G.toFunctor.reprW
  have hβ : IsOpenImmersion B S hS (e.hom ≫ G.ι) :=
    isOpenImmersion_comp B S hS _ _ (isOpenImmersion_of_isIso B S hS e.hom) hG.2
  let k := pointsMap B S hS _ (e.hom ≫ G.ι) ∘ (pointsEquivScheme B S hS G.toFunctor.reprX).symm
  have hk : Topology.IsOpenEmbedding k :=
    isOpenEmbedding_pointsMap_pointsEquivScheme_symm B S hS W.2 (e.hom ≫ G.ι) hβ
  obtain ⟨z, hz⟩ : ∃ z, k z = η := by
    refine ⟨pointsEquivScheme B S hS _ (pointsMap B S hS _ e.inv y), ?_⟩
    simp only [k, Function.comp_apply, Equiv.symm_apply_apply, ← hy, ← pointsMap_comp_apply,
      Iso.inv_hom_id_assoc]
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, hVU⟩ := (Scheme.isBasis_affineOpens _).exists_subset_of_mem_open
    (show z ∈ k ⁻¹' U from Set.mem_preimage.2 (hz ▸ hηU)) (hU.preimage hk.continuous)
  let i := openSiteObjectHom B S hS G.toFunctor.reprX V
  have hi (p) : pointsMap B S hS _ (yoneda.map i ≫ e.hom ≫ G.ι) p =
      k (Scheme.Opens.ι V (pointsEquivScheme B S hS _ p)) := by
    rw [pointsMap_comp_apply]
    exact congrArg (pointsMap B S hS _ (e.hom ≫ G.ι)) ((Equiv.eq_symm_apply _).2
      (pointsToScheme_pointsMap_yoneda B S hS i p))
  refine ⟨openSiteObject B S hS G.toFunctor.reprX V, ObjectProperty.homMk
    (yoneda.map i ≫ e.hom ≫ G.ι), hV, isOpenImmersion_comp B S hS _ _
      (isOpenImmersion_yoneda_map B S hS i
        (inferInstanceAs (AlgebraicGeometry.IsOpenImmersion (Scheme.Opens.ι V))))
      hβ, ⟨(pointsEquivScheme B S hS _).symm ⟨z, hzV⟩, ?_⟩, ?_⟩
  · rw [← hz]
    exact (hi _).trans (congrArg (fun p ↦ k (Scheme.Opens.ι V p)) (Equiv.apply_symm_apply _ _))
  · rintro _ ⟨p, rfl⟩
    exact Set.mem_of_eq_of_mem (hi p) (hVU (pointsEquivScheme B S hS _ p).2)

/-- A point of a scheme lies, as a point of any chart, above its image. -/
theorem chartPoint_pointsMap_symm {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (U : BigFppfOver B S hS)
    (a : yoneda.obj U ⟶ F) (z : (BigFppfOver.toScheme B S hS).obj U) :
    ChartPoint B S hS U a z
      (pointsMap B S hS (yoneda.obj U) a ((pointsEquivScheme B S hS U).symm z)) := by
  have h := chartPoint_pointsToScheme B S hS U a ((pointsEquivScheme B S hS U).symm z)
  rwa [show pointsToScheme B S hS U ((pointsEquivScheme B S hS U).symm z) = z from
    (pointsEquivScheme B S hS U).apply_symm_apply z] at h

section Chart

variable (hW : IsNoetherianSpace W) (hWi : IsIntegralSpace B S hS W.1)
  (hη : IsGenericPoint η Set.univ) (hj : IsOpenImmersion B S hS j.hom)
  (hηj : η ∈ Set.range (ptsMap j))

include hWi hj hηj in
/-- The scheme of an open subspace of an integral algebraic space through the generic point is
integral. -/
theorem isIntegral_of_isOpenImmersion_of_mem_range :
    IsIntegral ((BigFppfOver.toScheme B S hS).obj T) := by
  obtain ⟨p, _⟩ := hηj
  have : Nonempty ((BigFppfOver.toScheme B S hS).obj T) := ⟨pointsEquivScheme B S hS T p⟩
  exact isIntegral_toScheme_obj_of_isOpenImmersion B S hS W.2 j.hom hj hWi

include hW hWi hj hηj in
/-- **Lemma 3.6 (1)** (`lem:triangulated-integral-affine`), the rings: the ring of an open subspace
of an integral Noetherian algebraic space `W` which is an affine scheme and contains the generic
point of `W` is a Noetherian domain.

Source statement: "For every such $W_0$, the ring $A$ is a Noetherian domain with fraction field
$\kappa(\eta)$." -/
@[paper Lan26m "lem:triangulated-integral-affine" "(ring)"]
theorem isNoetherianRing_and_isDomain_of_isOpenImmersion
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)] :
    IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) ∧
      IsDomain Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) := by
  have := isIntegral_of_isOpenImmersion_of_mem_range hWi hj hηj
  have := isLocallyNoetherian_toScheme_obj_of_isOpenImmersion B S hS W.2 j.hom hj hW.2.2
  exact ⟨IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩, inferInstance⟩

include hW hWi hη hj in
/-- The generic point of the scheme of an open subspace lies above the generic point. -/
theorem chartPoint_genericPoint [IsIntegral ((BigFppfOver.toScheme B S hS).obj T)] :
    ChartPoint B S hS T j.hom (genericPoint ((BigFppfOver.toScheme B S hS).obj T)) η := by
  have := (isSoberSpace_iff_t0Space_and_quasiSober.1 (stacksSober_pts hW)).1
  rw [hη.eq (isGenericPoint_genericPoint B S hS W.2 hWi),
    ← pointsMap_pointsEquivScheme_symm_genericPoint B S hS W.2 j.hom hj hWi]
  exact chartPoint_pointsMap_symm T j.hom _

/-- The morphism of presheaves of $\operatorname{Spec}(\mathcal{O}_{T,t}) \to T \to W$. -/
private theorem fromSpecStalkHom_hom (j : yonedaSpace B S hS T ⟶ W)
    (t : (BigFppfOver.toScheme B S hS).obj T) :
    (fromSpecStalkHom j t).hom = yoneda.map (BigFppfOver.specStalkTo B S hS T t) ≫ j.hom :=
  rfl

include hW hWi hη hj in
/-- A monomorphism `Spec κ ⟶ W` representing the generic point `η` is isomorphic over `W` to
`Spec K ⟶ T ⟶ W`, where `K` is the function field of the scheme `T`. -/
theorem exists_iso_specStalk_genericPoint [IsIntegral ((BigFppfOver.toScheme B S hS).obj T)]
    {x : Representative W} (hx : x.Represents η) [Mono x.hom.hom] :
    ∃ e : x.siteObject B S hS W.1 ≅
        BigFppfOver.specStalk B S hS T (genericPoint ((BigFppfOver.toScheme B S hS).obj T)),
      yoneda.map e.hom ≫ (fromSpecStalkHom j (genericPoint _)).hom = x.hom.hom := by
  let X := (BigFppfOver.toScheme B S hS).obj T
  let t : fieldSpace hS (k := X.functionField) (BigFppfOver.contains_spec_stalk B S hS T _)
      (BigFppfOver.specStalk B S hS T (genericPoint X)).hom.hom ⟶ W :=
    fromSpecStalkHom j (genericPoint X)
  have h₁ : Mono (BigFppfOver.specStalkTo B S hS T (genericPoint X)) := by
    have : Mono ((BigFppfOver.toScheme B S hS).map
        (BigFppfOver.specStalkTo B S hS T (genericPoint X))) := by
      rw [BigFppfOver.toScheme_map_specStalkTo]
      exact inferInstanceAs (Mono (X.fromSpecStalk _))
    exact (BigFppfOver.toScheme B S hS).mono_of_mono_map this
  have h₂ : Mono j.hom := mono_of_isOpenImmersion B S hS j.hom hj
  have h₃ : Mono (yonedaEquiv.symm (ofHom t).value) := by
    change Mono (yonedaEquiv.symm (yonedaEquiv t.hom))
    rw [Equiv.symm_apply_apply]
    exact mono_comp (yoneda.map (BigFppfOver.specStalkTo B S hS T (genericPoint X))) j.hom
  have h₄ : Mono (yonedaEquiv.symm x.value) := ‹Mono x.hom.hom›
  have h₅ : (ofHom t).point = η := ofHom_represents_of_mem_range t
    ⟨_, ptsMap_fromSpecStalkHom_closedPoint (chartPoint_genericPoint hW hWi hη hj)⟩
  obtain ⟨e, he⟩ := iso_of_mono_of_point_eq B S hS W.1 W.2 x (ofHom t) (hx.trans h₅.symm)
  refine ⟨e, yonedaEquiv.injective ?_⟩
  rw [Representative.hom_hom, Equiv.apply_symm_apply, ← he]
  exact (yonedaEquiv_naturality t.hom e.hom).symm

/-- An isomorphism of `Spec K` with the spectrum of the function field of an integral affine scheme
makes the field `K` the fraction field of the ring of the scheme. -/
private theorem exists_isFractionRing_of_iso_functionField {X : Scheme.{u}} [IsIntegral X]
    [IsAffine X] {K : Type u} [Field K] (e : Spec (.of K) ≅ Spec X.functionField) :
    ∃ φ : Γ(X, ⊤) →+* K,
      (e.hom ≫ X.fromSpecStalk (genericPoint X)) ≫ X.isoSpec.hom = Spec.map (CommRingCat.ofHom φ) ∧
        @IsFractionRing Γ(X, ⊤) _ K _ φ.toAlgebra := by
  obtain ⟨ψ₀, hψ₀⟩ := Spec.map_surjective e.hom
  have : IsIso (Spec.map ψ₀) := hψ₀ ▸ inferInstance
  have : IsIso ψ₀ := (ConcreteCategory.isIso_iff_bijective ψ₀).2 (isIso_SpecMap_iff.1 this)
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  let φ := (X.germToFunctionField ⊤ ≫ ψ₀).hom
  refine ⟨φ, ?_, ?_⟩
  · change (e.hom ≫ X.fromSpecStalk _) ≫ X.toSpecΓ = Spec.map (_ ≫ ψ₀)
    rw [Category.assoc, Scheme.fromSpecStalk_toSpecΓ, Spec.map_comp, hψ₀]
  · have := functionField_isFractionRing_of_isAffineOpen X ⊤ (isAffineOpen_top X)
    let := φ.toAlgebra
    let ε : X.functionField ≃ₐ[Γ(X, ⊤)] K :=
      .ofRingEquiv (f := (asIso ψ₀).commRingCatIsoToRingEquiv) fun _ ↦ rfl
    exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors _) ε

include hW hWi hη hj hηj in
/-- **Lemma 3.6 (1)** (`lem:triangulated-integral-affine`), the fraction field: let `W` be an
integral Noetherian algebraic space, `T` an affine scheme and an open subspace of `W` which contains
the generic point `η`, and `Spec κ ⟶ W` a monomorphism representing `η`. Then `Spec κ ⟶ W` factors
through `T`, and `κ` is by this factorization the fraction field of the ring of `T`.

Source statement: "For every such $W_0$, the ring $A$ is a Noetherian domain with fraction field
$\kappa(\eta)$." -/
@[paper Lan26m "lem:triangulated-integral-affine" "(fraction field)"]
theorem exists_isFractionRing_of_isOpenImmersion [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    {x : Representative W} (hx : x.Represents η) [Mono x.hom.hom] :
    ∃ (g : x.siteObject B S hS W.1 ⟶ T)
      (φ : Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) →+* x.carrier),
      yoneda.map g ≫ j.hom = x.hom.hom ∧
      (BigFppfOver.toScheme B S hS).map g ≫ ((BigFppfOver.toScheme B S hS).obj T).isoSpec.hom =
        Spec.map (CommRingCat.ofHom φ) ∧
      @IsFractionRing Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) _ x.carrier _ φ.toAlgebra := by
  have := isIntegral_of_isOpenImmersion_of_mem_range hWi hj hηj
  obtain ⟨e, he⟩ := exists_iso_specStalk_genericPoint hW hWi hη hj hx
  obtain ⟨φ, hφ, h⟩ := exists_isFractionRing_of_iso_functionField
    ((BigFppfOver.toScheme B S hS).mapIso e : Spec (.of x.carrier) ≅ _)
  refine ⟨e.hom ≫ BigFppfOver.specStalkTo B S hS T _, φ, ?_, ?_, h⟩
  · rw [← he, Functor.map_comp, Category.assoc, fromSpecStalkHom_hom]
  · rw [Functor.map_comp, BigFppfOver.toScheme_map_specStalkTo]
    exact hφ

include hW hWi hη in
/-- **Lemma 3.6 (1)** (`lem:triangulated-integral-affine`), flatness: a monomorphism `Spec κ ⟶ W`
representing the generic point of an integral Noetherian algebraic space `W` is flat.

Source statement: "Moreover, the morphism $\operatorname{Spec}(\kappa(\eta)) \to W$ is flat." -/
@[paper Lan26m "lem:triangulated-integral-affine" "(flat)"]
theorem isFlatHom_of_isGenericPoint {x : Representative W} (hx : x.Represents η)
    [Mono x.hom.hom] : IsFlatHom x.hom := by
  obtain ⟨T, j, _, hj, hηj, -⟩ :=
    exists_isAffine_isOpenImmersion_mem_range hW hη isOpen_univ (Set.mem_univ η)
  have := isIntegral_of_isOpenImmersion_of_mem_range hWi hj hηj
  obtain ⟨e, he⟩ := exists_iso_specStalk_genericPoint hW hWi hη hj hx
  change Space.IsFlat B S hS x.hom.hom
  rw [← he]
  exact isFlat_comp B S hS (yonedaSpace B S hS _).2 (yonedaSpace B S hS _).2 W.2 _ _
    (isFlat_yoneda_map B S hS _ inferInstance)
    (isFlatHom_fromSpecStalkHom (isEtale_of_isOpenImmersion B S hS hj))

end Chart

end DCAG.AlgebraicSpace
