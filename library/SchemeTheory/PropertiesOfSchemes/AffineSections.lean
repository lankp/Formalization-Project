/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/AffineSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import SchemeTheory.PropertiesOfSchemes.TildePullbackBaseChange
public import SchemeTheory.Schemes.PullbackSections.Affine

/-!
# Global sections of quasi-coherent modules on an affine scheme

Let `T` be an affine scheme with ring of functions `A = Γ(T, ⊤)`. Properties of a morphism `φ` of
quasi-coherent modules on `T` pass to the map of `A`-modules `Γ(φ, ⊤)`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.pushforwardEquivOfIso`,
  `AlgebraicGeometry.Scheme.Modules.pullbackIsoPushforward`: the direct image along an isomorphism
  of schemes is an equivalence, and is the inverse image along the inverse.
* `AlgebraicGeometry.specΓSectionsEquiv`: the global sections of `M` and of its direct image on
  `Spec A`.
* `AlgebraicGeometry.sectionsCokernelEquiv`: the global sections of the cokernel of `φ` are the
  cokernel of `Γ(φ, ⊤)`.

## Main results

* `AlgebraicGeometry.bijective_baseChange_sectionsLinearMap_of_isIso_pullback`: if `φ` is an
  isomorphism over the residue field of a point, then the base change of `Γ(φ, ⊤)` to this field is
  bijective.
* `AlgebraicGeometry.surjective_sectionsLinearMap_of_epi`: if `φ` is an epimorphism, then `Γ(φ, ⊤)`
  is surjective.

## References

* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

universe u

namespace LinearMap

/-- If the base change of `ψ` is bijective, then so is that of `v ∘ ψ ∘ u` for linear equivalences
`u` and `v`. -/
theorem bijective_baseChange_comp {R : Type u} [CommRing R] (κ : Type u) [CommRing κ]
    [Algebra R κ] {M₁ M₂ M₁' M₂' : Type u} [AddCommGroup M₁] [AddCommGroup M₂]
    [AddCommGroup M₁'] [AddCommGroup M₂'] [Module R M₁] [Module R M₂] [Module R M₁']
    [Module R M₂'] (ψ : M₁ →ₗ[R] M₂) (ψ' : M₁' →ₗ[R] M₂') (u : M₁' ≃ₗ[R] M₁)
    (v : M₂ ≃ₗ[R] M₂')
    (hψ' : ψ' = (v : M₂ →ₗ[R] M₂') ∘ₗ (ψ ∘ₗ (u : M₁' →ₗ[R] M₁)))
    (h : Function.Bijective (ψ.baseChange κ)) : Function.Bijective (ψ'.baseChange κ) := by
  have hu : Function.Bijective ((u : M₁' →ₗ[R] M₁).baseChange κ) :=
    (LinearEquiv.baseChange R κ M₁' M₁ u).bijective
  have hv : Function.Bijective ((v : M₂ →ₗ[R] M₂').baseChange κ) :=
    (LinearEquiv.baseChange R κ M₂ M₂' v).bijective
  rw [hψ', LinearMap.baseChange_comp, LinearMap.baseChange_comp]
  exact hv.comp (h.comp hu)

end LinearMap

namespace AlgebraicGeometry

namespace Scheme.Modules

/-- The direct image of modules along an isomorphism of schemes is an equivalence. -/
def pushforwardEquivOfIso {X Y : Scheme.{u}} (e : X ≅ Y) : X.Modules ≌ Y.Modules :=
  CategoryTheory.Equivalence.mk (pushforward e.hom) (pushforward e.inv)
    ((pushforwardComp e.hom e.inv) ≪≫ pushforwardCongr e.hom_inv_id ≪≫ pushforwardId X).symm
    ((pushforwardComp e.inv e.hom) ≪≫ pushforwardCongr e.inv_hom_id ≪≫ pushforwardId Y)

/-- The inverse image along the inverse of an isomorphism of schemes is the direct image along it.
-/
def pullbackIsoPushforward {X Y : Scheme.{u}} (e : X ≅ Y) :
    pullback e.inv ≅ pushforward e.hom :=
  (pullbackPushforwardAdjunction e.inv).leftAdjointUniq (pushforwardEquivOfIso e).toAdjunction

/-- The inverse image along an isomorphism of schemes reflects isomorphisms. -/
theorem isIso_of_isIso_pullback_map {X Y : Scheme.{u}} (ρ : X ⟶ Y) [IsIso ρ]
    {M N : Y.Modules} (ψ : M ⟶ N) (h : IsIso ((pullback ρ).map ψ)) : IsIso ψ := by
  have h2 : IsIso ((pushforward (asIso ρ).inv).map ψ) :=
    (NatIso.isIso_map_iff (pullbackIsoPushforward (asIso ρ).symm) ψ).mp h
  have := (pushforward (asIso ρ).inv).Full
  have := (pushforward (asIso ρ).inv).Faithful
  have : (pushforward (asIso ρ).inv).ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_full_and_faithful _
  exact let := h2; isIso_of_reflects_iso ψ (pushforward (asIso ρ).inv)

end Scheme.Modules

/-- The global sections of the direct image of `M` on `Spec Γ(T, ⊤)` are those of `M`, for an affine
scheme `T`. -/
def specΓSectionsEquiv (T : Scheme.{u}) [IsAffine T] (M : T.Modules) :
    ↥(moduleSpecΓFunctor.obj ((Scheme.Modules.pushforward T.isoSpec.hom).obj M)) ≃ₗ[Γ(T, ⊤)]
      Γ(M, (⊤ : T.Opens)) where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' a x := by
    change (T.isoSpec.hom.appTop ((Scheme.ΓSpecIso Γ(T, (⊤ : T.Opens))).inv a)) •
      (show Γ(M, (⊤ : T.Opens)) from x) = a • _
    rw [Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop]
    simp
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl

/-- The equivalence `specΓSectionsEquiv` is natural in the module. -/
theorem specΓSectionsEquiv_naturality {T : Scheme.{u}} [IsAffine T] {M N : T.Modules}
    (φ : M ⟶ N) :
    Scheme.Modules.sectionsLinearMap φ ⊤ =
      ((specΓSectionsEquiv T N) : _ →ₗ[Γ(T, ⊤)] Γ(N, (⊤ : T.Opens))) ∘ₗ
        ((moduleSpecΓFunctor.map ((Scheme.Modules.pushforward T.isoSpec.hom).map φ)).hom ∘ₗ
          ((specΓSectionsEquiv T M).symm : Γ(M, (⊤ : T.Opens)) →ₗ[Γ(T, ⊤)] _)) := by
  ext x
  rfl

/-- The direct image of a quasi-coherent module along `T.isoSpec.hom` is quasi-coherent. -/
private theorem isQuasicoherent_pushforward_isoSpec (T : Scheme.{u}) [IsAffine T] (M : T.Modules)
    [M.IsQuasicoherent] :
    ((Scheme.Modules.pushforward T.isoSpec.hom).obj M).IsQuasicoherent :=
  DCAG.AlgebraicGeometry.AffinePushforward.isQuasicoherent_pushforward_of_isIso T.isoSpec M

/-- The counit `Γ(M)^~ ⟶ M` is an isomorphism for a quasi-coherent module `M`. -/
private theorem isIso_fromTildeΓNatTrans_app {R : CommRingCat.{u}} (M : (Spec R).Modules)
    [M.IsQuasicoherent] : IsIso (Scheme.Modules.fromTildeΓNatTrans.app M) :=
  (inferInstance : IsIso (Scheme.Modules.fromTildeΓ M))

/-- For a point `t` of an affine scheme `T`, the morphism `Spec κ(t) ⟶ T` is the composition of
`Spec κ(t) ≅ Spec κ(p)`, `Spec κ(p) ⟶ Spec Γ(T, ⊤)` and `Spec Γ(T, ⊤) ≅ T`, for the prime `p` of
`t`. -/
theorem fromSpecResidueField_eq_comp {T : Scheme.{u}} [IsAffine T] (t : T)
    [h : (T.isoSpec.hom t).asIdeal.IsPrime] :
    T.fromSpecResidueField t =
      Spec.map ((Scheme.Spec.residueFieldIso Γ(T, (⊤ : T.Opens)) (T.isoSpec.hom t)).inv ≫
          T.isoSpec.hom.residueFieldMap t) ≫
        (Spec.map (CommRingCat.ofHom
            (algebraMap Γ(T, (⊤ : T.Opens)) (T.isoSpec.hom t).asIdeal.ResidueField)) ≫
          T.isoSpec.inv) := by
  rw [Spec.map_comp, Category.assoc,
    Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField_assoc,
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField_assoc]
  simp

/-- Let `ψ` be a morphism of quasi-coherent modules on `Spec A` whose pullback to the spectrum of an
`A`-algebra `K` is an isomorphism. Then the base change of `Γ(ψ, ⊤)` to `K` is bijective. -/
private theorem bijective_baseChange_moduleSpecΓFunctor_map {A : CommRingCat.{u}} {K : Type u}
    [CommRing K] [Algebra A K] {M N : (Spec A).Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (ψ : M ⟶ N) (h : IsIso ((Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap A K)))).map ψ)) :
    Function.Bijective ((moduleSpecΓFunctor.map ψ).hom.baseChange K) := by
  let Q := Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A K)))
  have := isIso_fromTildeΓNatTrans_app M
  have := isIso_fromTildeΓNatTrans_app N
  have hQ : IsIso (Q.map ((moduleSpecΓFunctor ⋙ tilde.functor A).map ψ) ≫
      Q.map (Scheme.Modules.fromTildeΓNatTrans.app N)) := by
    rw [← Q.map_comp, Scheme.Modules.fromTildeΓNatTrans.naturality ψ, Q.map_comp]
    exact IsIso.comp_isIso' inferInstance h
  have hQ' : IsIso (Q.map ((tilde.functor A).map (moduleSpecΓFunctor.map ψ))) :=
    let := hQ
    IsIso.of_isIso_comp_right (Q.map ((moduleSpecΓFunctor ⋙ tilde.functor A).map ψ))
      (Q.map (Scheme.Modules.fromTildeΓNatTrans.app N))
  have hψ := bijective_rTensor_of_isIso_pullback_map_tilde A K (algebraMap A K) _ _
    (moduleSpecΓFunctor.map ψ) hQ'
  rw [show @Algebra.toModule A K _ _ (algebraMap A K).toAlgebra = Algebra.toModule from
    Module.ext' _ _ fun b x ↦ (Algebra.smul_def b x).symm] at hψ
  rw [LinearMap.baseChange_eq_lTensor]
  exact (LinearMap.lTensor_bij_iff_rTensor_bij K (moduleSpecΓFunctor.map ψ).hom).2 hψ

/-- Let `φ` be a morphism of quasi-coherent modules on an affine scheme that is an isomorphism over
the residue field of a point `t`. Then the base change of `Γ(φ, ⊤)` to the residue field of the
prime of `t` is bijective. -/
theorem bijective_baseChange_sectionsLinearMap_of_isIso_pullback {T : Scheme.{u}}
    [IsAffine T] {M N : T.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N) (t : T)
    (p : Ideal Γ(T, (⊤ : T.Opens))) [p.IsPrime] (hp : (T.isoSpec.hom t).asIdeal = p)
    (h : IsIso ((Scheme.Modules.pullback (T.fromSpecResidueField t)).map φ)) :
    Function.Bijective
      ((Scheme.Modules.sectionsLinearMap φ (⊤ : T.Opens)).baseChange p.ResidueField) := by
  subst hp
  let A := Γ(T, (⊤ : T.Opens))
  let q := T.isoSpec.hom t
  let c : Spec (CommRingCat.of q.asIdeal.ResidueField) ⟶ Spec A :=
    Spec.map (CommRingCat.ofHom (algebraMap A q.asIdeal.ResidueField))
  let ρ : Spec (T.residueField t) ⟶ Spec (CommRingCat.of q.asIdeal.ResidueField) :=
    Spec.map ((Scheme.Spec.residueFieldIso A q).inv ≫ T.isoSpec.hom.residueFieldMap t)
  rw [fromSpecResidueField_eq_comp t] at h
  have h1 : IsIso ((Scheme.Modules.pullback (c ≫ T.isoSpec.inv)).map φ) :=
    Scheme.Modules.isIso_of_isIso_pullback_map ρ _
      ((NatIso.isIso_map_iff (Scheme.Modules.pullbackComp ρ (c ≫ T.isoSpec.inv)) φ).mpr h)
  have h2 : IsIso ((Scheme.Modules.pullback c).map
      ((Scheme.Modules.pullback T.isoSpec.inv).map φ)) :=
    (NatIso.isIso_map_iff (Scheme.Modules.pullbackComp c T.isoSpec.inv) φ).mpr h1
  have h3 : IsIso ((Scheme.Modules.pullback c).map
      ((Scheme.Modules.pushforward T.isoSpec.hom).map φ)) :=
    (NatIso.isIso_map_iff (Functor.isoWhiskerRight
      (Scheme.Modules.pullbackIsoPushforward T.isoSpec) (Scheme.Modules.pullback c)) φ).mp h2
  have := isQuasicoherent_pushforward_isoSpec T M
  have := isQuasicoherent_pushforward_isoSpec T N
  exact LinearMap.bijective_baseChange_comp _ _ _ (specΓSectionsEquiv T M).symm
    (specΓSectionsEquiv T N) (specΓSectionsEquiv_naturality φ)
    (bijective_baseChange_moduleSpecΓFunctor_map _ h3)

/-- The functor of global sections preserves epimorphisms of quasi-coherent modules on `Spec R`. -/
theorem epi_moduleSpecΓFunctor_map {R : CommRingCat.{u}} {M N : (Spec R).Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (ψ : M ⟶ N) [Epi ψ] :
    Epi (moduleSpecΓFunctor.map ψ) := by
  have := isIso_fromTildeΓNatTrans_app M
  have := isIso_fromTildeΓNatTrans_app N
  have hlhs : Epi ((moduleSpecΓFunctor ⋙ tilde.functor R).map ψ ≫
      Scheme.Modules.fromTildeΓNatTrans.app N) := by
    rw [Scheme.Modules.fromTildeΓNatTrans.naturality ψ]
    exact epi_comp _ _
  exact (tilde.functor R).epi_of_epi_map
    ((epi_comp_iff_of_isIso _ (Scheme.Modules.fromTildeΓNatTrans.app N)).mp hlhs)

/-- An epimorphism of quasi-coherent modules on an affine scheme is surjective on global sections.
-/
theorem surjective_sectionsLinearMap_of_epi {T : Scheme.{u}} [IsAffine T]
    {M N : T.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N) [Epi φ] :
    Function.Surjective (Scheme.Modules.sectionsLinearMap φ (⊤ : T.Opens)) := by
  have hpe : (Scheme.Modules.pushforward T.isoSpec.hom).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction
      (Scheme.Modules.pushforwardEquivOfIso T.isoSpec).toAdjunction
  have hepi : Epi ((Scheme.Modules.pushforward T.isoSpec.hom).map φ) := hpe.preserves φ
  have := isQuasicoherent_pushforward_isoSpec T M
  have := isQuasicoherent_pushforward_isoSpec T N
  have h3 := epi_moduleSpecΓFunctor_map ((Scheme.Modules.pushforward T.isoSpec.hom).map φ)
  have h4 : Function.Surjective
      (moduleSpecΓFunctor.map ((Scheme.Modules.pushforward T.isoSpec.hom).map φ)).hom :=
    LinearMap.range_eq_top.1 (let := h3; ModuleCat.range_eq_top_of_epi _)
  intro y
  obtain ⟨x, hx⟩ := h4 ((specΓSectionsEquiv T N).symm y)
  refine ⟨specΓSectionsEquiv T M x, ?_⟩
  have hnat : (Scheme.Modules.sectionsLinearMap φ (⊤ : T.Opens)) ((specΓSectionsEquiv T M) x) =
      specΓSectionsEquiv T N ((moduleSpecΓFunctor.map
        ((Scheme.Modules.pushforward T.isoSpec.hom).map φ)).hom x) :=
    DFunLike.congr_fun (specΓSectionsEquiv_naturality φ) x
  rw [hnat, hx]
  exact (specΓSectionsEquiv T N).apply_symm_apply y

/-- The global sections of the cokernel of a morphism of quasi-coherent modules on `Spec R` are the
cokernel of the map of global sections. -/
def cokernelSpecΓIso {R : CommRingCat.{u}} {M N : (Spec R).Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (ψ : M ⟶ N) :
    cokernel (moduleSpecΓFunctor.map ψ) ≅ moduleSpecΓFunctor.obj (cokernel ψ) :=
  let iM := asIso (Scheme.Modules.fromTildeΓ M)
  let iN := asIso (Scheme.Modules.fromTildeΓ N)
  tilde.toTildeΓNatIso.app (cokernel (moduleSpecΓFunctor.map ψ)) ≪≫
    moduleSpecΓFunctor.mapIso (PreservesCokernel.iso (tilde.functor R) _ ≪≫
      cokernel.mapIso _ ψ iM iN (Scheme.Modules.fromTildeΓNatTrans.naturality ψ))

/-- The global sections of the cokernel of a morphism of quasi-coherent modules on an affine scheme
are the cokernel of the map of global sections. -/
def sectionsCokernelEquiv {T : Scheme.{u}} [IsAffine T] {M N : T.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N) :
    (Γ(N, (⊤ : T.Opens)) ⧸ LinearMap.range (Scheme.Modules.sectionsLinearMap φ (⊤ : T.Opens)))
      ≃ₗ[Γ(T, ⊤)] Γ(cokernel φ, (⊤ : T.Opens)) :=
  letI : (Scheme.Modules.pushforward T.isoSpec.hom).IsLeftAdjoint :=
    (Scheme.Modules.pushforwardEquivOfIso T.isoSpec).toAdjunction.isLeftAdjoint
  have : ((Scheme.Modules.pushforward T.isoSpec.hom).obj M).IsQuasicoherent :=
    DCAG.AlgebraicGeometry.AffinePushforward.isQuasicoherent_pushforward_of_isIso T.isoSpec M
  have : ((Scheme.Modules.pushforward T.isoSpec.hom).obj N).IsQuasicoherent :=
    DCAG.AlgebraicGeometry.AffinePushforward.isQuasicoherent_pushforward_of_isIso T.isoSpec N
  have hrange : Submodule.map (specΓSectionsEquiv T N).toLinearMap
      (LinearMap.range (moduleSpecΓFunctor.map
        ((Scheme.Modules.pushforward T.isoSpec.hom).map φ)).hom) =
      LinearMap.range (Scheme.Modules.sectionsLinearMap φ (⊤ : T.Opens)) := by
    rw [specΓSectionsEquiv_naturality φ, LinearMap.range_comp, LinearMap.range_comp]
    simp
  (Submodule.Quotient.equiv _ _ (specΓSectionsEquiv T N) hrange).symm.trans
    (((ModuleCat.cokernelIsoRangeQuotient
          (moduleSpecΓFunctor.map ((Scheme.Modules.pushforward T.isoSpec.hom).map φ))).symm ≪≫
        cokernelSpecΓIso ((Scheme.Modules.pushforward T.isoSpec.hom).map φ) ≪≫
        moduleSpecΓFunctor.mapIso
          (PreservesCokernel.iso (Scheme.Modules.pushforward T.isoSpec.hom) φ).symm)
      |>.toLinearEquiv.trans (specΓSectionsEquiv T (cokernel φ)))

end AlgebraicGeometry
