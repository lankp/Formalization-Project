/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/QuasicoherentBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.RingTheory.LocalProperties.Exactness

/-!
# Sections of a quasi-coherent module on nested affine opens

Let `M` be a quasi-coherent module on a scheme `X` and let `U ≤ U'` be affine opens.  Then
`Γ(M, U) = Γ(M, U') ⊗_{Γ(X, U')} Γ(X, U)`.

## Main definitions

* `algebraOfLE`, `moduleOfLE`: the ring `Γ(X, U)` and the group `Γ(M, U)` over `Γ(X, V)`, for
  `U ≤ V`.  They are no instances, since `U ≤ V` cannot be read off from the types.
* `restrictₗ`: the restriction map `Γ(M, V) → Γ(M, U)` as a linear map over `Γ(X, V)`.

## Main results

* `isLocalizedModule_restrictₗ`: for an affine open `U` and `a : Γ(X, U)`, the sections of `M` over
  `X.basicOpen a` are the localization of `Γ(M, U)` away from `a`.
* `isBaseChange_of_span`: being a base change is local on the base.
* `isBaseChange_restrictₗ`: the statement above.

## References

* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks Project, Tag 01IA](https://stacks.math.columbia.edu/tag/01IA)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry

/-- Restriction of the sections of a module over `U` to the basic open of `r : Γ(X, U)`, as a linear
map over `Γ(X, U)`. -/
noncomputable def basicOpenSectionMap {X : Scheme.{u}} (M : X.Modules)
    {U : X.Opens} (r : Γ(X, U)) :
    letI : Algebra Γ(X, U) Γ(X, X.basicOpen r) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom.toAlgebra
    letI : Module Γ(X, U) Γ(M, X.basicOpen r) :=
      Module.compHom _ (algebraMap Γ(X, U) Γ(X, X.basicOpen r))
    Γ(M, U) →ₗ[Γ(X, U)] Γ(M, X.basicOpen r) := by
  letI : Algebra Γ(X, U) Γ(X, X.basicOpen r) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom.toAlgebra
  letI : Module Γ(X, U) Γ(M, X.basicOpen r) :=
    Module.compHom _ (algebraMap Γ(X, U) Γ(X, X.basicOpen r))
  refine { (M.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom with
    map_smul' := ?_ }
  intro a m
  change (M.presheaf.map (homOfLE (X.basicOpen_le r)).op) (a • m) =
    X.presheaf.map (homOfLE (X.basicOpen_le r)).op a •
      (M.presheaf.map (homOfLE (X.basicOpen_le r)).op) m
  exact M.map_smul (homOfLE (X.basicOpen_le r)) a m

end AlgebraicGeometry

namespace DCAG.AlgebraicGeometry.QuasicoherentBaseChange

variable {X : Scheme.{u}}

/-- The `Γ(X, V)`-algebra structure on `Γ(X, U)` for `U ≤ V`. -/
@[instance_reducible]
noncomputable def algebraOfLE (X : Scheme.{u}) {U V : X.Opens} (h : U ≤ V) :
    Algebra Γ(X, V) Γ(X, U) :=
  (X.presheaf.map (homOfLE h).op).hom.toAlgebra

/-- The `Γ(X, V)`-module structure on `Γ(M, U)` for `U ≤ V`. -/
@[instance_reducible]
noncomputable def moduleOfLE (M : X.Modules) {U V : X.Opens} (h : U ≤ V) :
    Module Γ(X, V) Γ(M, U) :=
  Module.compHom _ (X.presheaf.map (homOfLE h).op).hom

/-- Restriction of sections, as a `Γ(X, V)`-linear map. -/
noncomputable def restrictₗ (M : X.Modules) {U V : X.Opens} (h : U ≤ V) :
    letI := moduleOfLE M h
    Γ(M, V) →ₗ[Γ(X, V)] Γ(M, U) :=
  letI := moduleOfLE M h
  { toFun := M.presheaf.map (homOfLE h).op
    map_add' := map_add _
    map_smul' := fun r x ↦ M.map_smul (homOfLE h) r x }

/-- Restriction of sections of a module on `Spec R`, as an `R`-linear map. -/
noncomputable def specRestrictₗ {R : CommRingCat.{u}} (M : (Spec R).Modules)
    {U V : (Spec R).Opens} (h : U ≤ V) : Γ(M, V) →ₗ[R] Γ(M, U) where
  toFun := M.presheaf.map (homOfLE h).op
  map_add' := map_add _
  map_smul' r x := M.map_smul_Spec (homOfLE h).op r x

/-- On `Spec R`, the sections of a quasi-coherent module over a basic open are the localization
of its global sections. -/
theorem specIsLocalizedModule {R : CommRingCat.{u}} (M : (Spec R).Modules) [M.IsQuasicoherent]
    (a : R) {W : (Spec R).Opens} (hW : W = PrimeSpectrum.basicOpen a) :
    IsLocalizedModule.Away a (specRestrictₗ M (le_top (a := W))) := by
  subst hW
  exact (isIso_fromTildeΓ_iff_isLocalizing M).mp inferInstance a

/-- The composite of two restriction maps is a restriction map. -/
private theorem map_map_apply (M : X.Modules) {U V W : X.Opens} (f : op V ⟶ op U)
    (g : op W ⟶ op V) (k : op W ⟶ op U) (x : Γ(M, W)) :
    M.presheaf.map f (M.presheaf.map g x) = M.presheaf.map k x := by
  exact (M.presheaf.map_comp_apply _ _ x).symm

/-- A map of a presheaf from its value on an open to itself is the identity. -/
private theorem map_map_self {C : Type*} [Category* C] {FC : C → C → Type*} {CC : C → Type*}
    [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory C FC] (F : X.Opensᵒᵖ ⥤ C)
    {U V : X.Opens} (f : op V ⟶ op U) (g : op U ⟶ op V) (x : ToType (F.obj (op U))) :
    F.map f (F.map g x) = x := by
  rw [← F.map_comp_apply, Subsingleton.elim (g ≫ f) (𝟙 _), F.map_id, ConcreteCategory.id_apply]

/-- The image of an open of `Spec Γ(X, U)` in `X` lies in `U`. -/
theorem fromSpec_image_le {U : X.Opens} (hU : IsAffineOpen U) (W : (Spec Γ(X, U)).Opens) :
    hU.fromSpec ''ᵁ W ≤ U :=
  (hU.fromSpec.image_le_opensRange W).trans hU.opensRange_fromSpec.le

/-- A section `r` of `𝒪_X` over `U` acts on the sections over `W` of the restriction of `M` to `Spec
Γ(X, U)` as its restriction to the image of `W` acts. -/
theorem smul_restrict (M : X.Modules) {U : X.Opens} (hU : IsAffineOpen U)
    (W : (Spec Γ(X, U)).Opens) (r : Γ(X, U)) (x : Γ((M.restrict hU.fromSpec), W)) :
    (Scheme.Modules.restrictAppIso hU.fromSpec M W).hom (r • x) =
      (X.presheaf.map (homOfLE (fromSpec_image_le hU W)).op r) •
        ((Scheme.Modules.restrictAppIso hU.fromSpec M W).hom x) := by
  rw [Scheme.Modules.smul_Spec_def, Scheme.Modules.smul_restrictAppIso_hom_apply]
  congr 1
  have h : X.presheaf.map (homOfLE (fromSpec_image_le hU W)).op ≫ (hU.fromSpec.appIso W).hom =
      (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (Spec Γ(X, U)).presheaf.map W.leTop.op := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE, Scheme.Hom.appLE, hU.fromSpec_app_self,
      Category.assoc, ← Functor.map_comp]
    exact congrArg (_ ≫ (Spec Γ(X, U)).presheaf.map ·) (Subsingleton.elim _ _)
  rw [← Iso.eq_comp_inv] at h
  exact congr($(h.symm).hom r)

/-- Sections of the restriction of `M` to `Spec Γ(X, U)` are the sections of `M` on the image. -/
noncomputable def restrictSectionsEquiv (M : X.Modules) {U : X.Opens} (hU : IsAffineOpen U)
    (W : (Spec Γ(X, U)).Opens) :
    letI := moduleOfLE M (fromSpec_image_le hU W)
    Γ((M.restrict hU.fromSpec), W) ≃ₗ[Γ(X, U)] Γ(M, hU.fromSpec ''ᵁ W) :=
  letI := moduleOfLE M (fromSpec_image_le hU W)
  { toFun := (Scheme.Modules.restrictAppIso hU.fromSpec M W).hom
    invFun := (Scheme.Modules.restrictAppIso hU.fromSpec M W).inv
    map_add' := map_add _
    map_smul' := smul_restrict M hU W
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

/-- Sections over equal opens `V = V'` agree, as modules over `Γ(X, U)`. -/
noncomputable def sectionsCongr (M : X.Modules) {U V V' : X.Opens} (hVV' : V = V')
    (hV : V ≤ U) (hV' : V' ≤ U) :
    letI := moduleOfLE M hV
    letI := moduleOfLE M hV'
    Γ(M, V) ≃ₗ[Γ(X, U)] Γ(M, V') :=
  letI := moduleOfLE M hV
  letI := moduleOfLE M hV'
  { toFun := M.presheaf.map (eqToHom hVV'.symm).op
    invFun := M.presheaf.map (eqToHom hVV').op
    map_add' := map_add _
    map_smul' := fun r x ↦ by
      refine (M.map_smul (eqToHom hVV'.symm) (X.presheaf.map (homOfLE hV).op r) x).trans ?_
      exact congrArg (· • M.presheaf.map (eqToHom hVV'.symm).op x)
        (X.presheaf.map_comp_apply _ _ r).symm
    left_inv _ := by exact map_map_self M.presheaf _ _ _
    right_inv _ := by exact map_map_self M.presheaf _ _ _ }

/-- Sections over an open `V` that is equal to `U` are the sections over `U`, as modules over `Γ(X,
U)`. -/
noncomputable def sectionsCongrSelf (M : X.Modules) {U V : X.Opens} (hVU' : V = U)
    (hVU : V ≤ U) :
    letI := moduleOfLE M hVU
    Γ(M, V) ≃ₗ[Γ(X, U)] Γ(M, U) :=
  letI := moduleOfLE M hVU
  { toFun := M.presheaf.map (eqToHom hVU'.symm).op
    invFun := M.presheaf.map (eqToHom hVU').op
    map_add' := map_add _
    map_smul' := fun r x ↦ by
      refine (M.map_smul (eqToHom hVU'.symm) (X.presheaf.map (homOfLE hVU).op r) x).trans ?_
      exact congrArg (· • M.presheaf.map (eqToHom hVU'.symm).op x)
        (map_map_self X.presheaf _ _ r)
    left_inv _ := by exact map_map_self M.presheaf _ _ _
    right_inv _ := by exact map_map_self M.presheaf _ _ _ }

/-- Sections of a quasi-coherent module over a basic open of an affine open are the localization
of its sections over that affine open. -/
theorem isLocalizedModule_restrictₗ (M : X.Modules) [M.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) (a : Γ(X, U)) {V : X.Opens} (hV : V = X.basicOpen a) (hVU : V ≤ U) :
    letI := moduleOfLE M hVU
    IsLocalizedModule.Away a (restrictₗ M hVU) := by
  let := moduleOfLE M hVU
  let W := hU.fromSpec ⁻¹ᵁ X.basicOpen a
  have hW : W = PrimeSpectrum.basicOpen a := hU.fromSpec_preimage_basicOpen a
  have hWV : hU.fromSpec ''ᵁ W = V := by rw [hW, hU.fromSpec_image_basicOpen, hV]
  have hTop : hU.fromSpec ''ᵁ (⊤ : (Spec Γ(X, U)).Opens) = U :=
    (Scheme.Hom.image_top_eq_opensRange _).trans hU.opensRange_fromSpec
  let e := (restrictSectionsEquiv M hU ⊤).trans
    (sectionsCongrSelf M hTop (fromSpec_image_le hU ⊤))
  let e' := (restrictSectionsEquiv M hU W).trans
    (sectionsCongr M hWV (fromSpec_image_le hU _) hVU)
  let r := specRestrictₗ (M.restrict hU.fromSpec) (le_top (a := W))
  have : IsLocalizedModule.Away a r := specIsLocalizedModule _ a hW
  have h : IsLocalizedModule.Away a (e'.toLinearMap ∘ₗ r) :=
    IsLocalizedModule.of_linearEquiv (Submonoid.powers a) _ e'
  have he : e'.toLinearMap ∘ₗ r = restrictₗ M hVU ∘ₗ e.toLinearMap := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨y, rfl⟩ : ∃ y : Γ(M, hU.fromSpec ''ᵁ (⊤ : (Spec Γ(X, U)).Opens)), y = x := ⟨x, rfl⟩
    exact (map_map_apply M _ _ (homOfLE (hVU.trans hTop.ge)).op y).trans
      (map_map_apply M _ _ _ y).symm
  rw [he] at h
  exact (IsLocalizedModule.comp_iff_of_bijective_right (Submonoid.powers a)
    e.toLinearMap e.bijective).mp h

/-- Let `res : N → P` be a linear map over `A` from an `A`-module to a module over the `A`-algebra
`B`, and let `s` be a subset of `B` that generates the unit ideal. If `res` becomes a base change
after localizing at each `r ∈ s`, then `P` is the base change of `N` along `res`. -/
theorem isBaseChange_of_span
    {A B N P : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P] [Module B P]
    [IsScalarTower A B P] (res : N →ₗ[A] P)
    (s : Set B) (hs : Ideal.span s = ⊤)
    (T : s → Type u) [∀ r : s, CommRing (T r)] [∀ r : s, Algebra A (T r)]
    [∀ r : s, Algebra B (T r)] [∀ r : s, IsScalarTower A B (T r)]
    [∀ r : s, IsLocalization.Away r.1 (T r)]
    (Q : s → Type u) [∀ r : s, AddCommGroup (Q r)] [∀ r : s, Module A (Q r)]
    [∀ r : s, Module B (Q r)] [∀ r : s, Module (T r) (Q r)]
    [∀ r : s, IsScalarTower A (T r) (Q r)] [∀ r : s, IsScalarTower B (T r) (Q r)]
    (n : ∀ r : s, N →ₗ[A] Q r) (p : ∀ r : s, P →ₗ[B] Q r)
    (hn : ∀ r : s, IsBaseChange (T r) (n r))
    [∀ r : s, IsLocalizedModule.Away r.1 (p r)]
    (hcomp : ∀ (r : s) (x : N), p r (res x) = n r x) :
    IsBaseChange B res := by
  refine IsBaseChange.of_equiv (LinearEquiv.ofBijective (res.liftBaseChange B) ?_) (fun x ↦ ?_)
  · refine bijective_of_isLocalized_span s hs (fun r ↦ TensorProduct A (T r) N)
      (fun r ↦ TensorProduct.AlgebraTensorModule.rTensor A N (Algebra.linearMap B (T r))) Q p
      (res.liftBaseChange B) (fun r ↦ ?_)
    have key : IsLocalizedModule.map (Submonoid.powers r.1)
        (TensorProduct.AlgebraTensorModule.rTensor A N (Algebra.linearMap B (T r))) (p r)
        (res.liftBaseChange B)
        = LinearMap.restrictScalars B (hn r).equiv.toLinearMap := by
      refine IsLocalizedModule.linearMap_ext (Submonoid.powers r.1)
        (TensorProduct.AlgebraTensorModule.rTensor A N (Algebra.linearMap B (T r))) (p r) ?_
      rw [IsLocalizedModule.map_comp]
      refine LinearMap.ext fun z ↦ ?_
      induction z using TensorProduct.inductionOn with
      | tmul b x => simp [hcomp, IsBaseChange.equiv_tmul, algebraMap_smul]
      | add z w h1 h2 => simp only [map_add, h1, h2]
    rw [key]
    exact (hn r).equiv.bijective
  · simp

/-- The scalar tower `Γ(X, V) → Γ(X, U) → Γ(M, U)` for `U ≤ V`. -/
theorem isScalarTowerOfLE (M : X.Modules) {U V : X.Opens} (h : U ≤ V) :
    letI := algebraOfLE X h
    letI := moduleOfLE M h
    IsScalarTower Γ(X, V) Γ(X, U) Γ(M, U) :=
  let := algebraOfLE X h
  let := moduleOfLE M h
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Let `U ≤ U'` be opens, `U` affine, and let `s` generate the unit ideal of `Γ(X, U)`. If for
`r ∈ s` the sections of `M` over `X.basicOpen r` are the base change of `Γ(M, U')`, then so are
those over `U`. -/
private theorem isBaseChange_restrictₗ_of_span (M : X.Modules) [M.IsQuasicoherent] {U U' : X.Opens}
    (hU : IsAffineOpen U) (h : U ≤ U') (s : Set Γ(X, U)) (hs : Ideal.span s = ⊤)
    (hle : ∀ r : s, X.basicOpen r.1 ≤ U')
    (hbc : ∀ r : s, letI := algebraOfLE X (hle r)
      letI := moduleOfLE M (hle r)
      letI := isScalarTowerOfLE M (hle r)
      IsBaseChange Γ(X, X.basicOpen r.1) (restrictₗ M (hle r))) :
    letI := algebraOfLE X h
    letI := moduleOfLE M h
    letI := isScalarTowerOfLE M h
    IsBaseChange Γ(X, U) (restrictₗ M h) := by
  let := algebraOfLE X h
  let := moduleOfLE M h
  let := isScalarTowerOfLE M h
  let (r : s) := algebraOfLE X (hle r)
  let (r : s) := moduleOfLE M (hle r)
  let (r : s) := moduleOfLE M (X.basicOpen_le r.1)
  let (r : s) := isScalarTowerOfLE M (hle r)
  let (r : s) := isScalarTowerOfLE M (X.basicOpen_le r.1)
  let (r : s) : IsLocalization.Away r.1 Γ(X, X.basicOpen r.1) := hU.isLocalization_basicOpen _
  let (r : s) : IsScalarTower Γ(X, U') Γ(X, U) Γ(X, X.basicOpen r.1) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ X.presheaf.map_comp_apply (homOfLE h).op
      (homOfLE (X.basicOpen_le r.1)).op c
  let (r : s) : IsLocalizedModule.Away r.1 (restrictₗ M (X.basicOpen_le r.1)) :=
    isLocalizedModule_restrictₗ M hU _ rfl _
  exact isBaseChange_of_span (restrictₗ M h) s hs (fun r ↦ Γ(X, X.basicOpen r.1))
    (fun r ↦ Γ(M, X.basicOpen r.1)) (fun r ↦ restrictₗ M (hle r))
    (fun r ↦ restrictₗ M (X.basicOpen_le _)) hbc fun r x ↦ map_map_apply ..

/-- Let `U ≤ U'` be affine opens. Then `Γ(M, U)` is the base change of `Γ(M, U')` along `Γ(X, U') →
Γ(X, U)`, for a quasi-coherent module `M`. -/
theorem isBaseChange_restrictₗ (M : X.Modules) [M.IsQuasicoherent] {U U' : X.Opens}
    (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (h : U ≤ U') :
    letI := algebraOfLE X h
    letI := moduleOfLE M h
    letI := isScalarTowerOfLE M h
    IsBaseChange Γ(X, U) (restrictₗ M h) := by
  let s : Set Γ(X, U) :=
    {r | ∃ a : Γ(X, U'), X.basicOpen a ≤ U ∧ r = X.presheaf.map (homOfLE h).op a}
  have hle (r : s) : X.basicOpen r.1 ≤ U' := (X.basicOpen_le _).trans h
  refine isBaseChange_restrictₗ_of_span M hU h s ?_ hle fun r ↦ ?_
  · rw [← hU.self_le_iSup_basicOpen_iff]
    intro x hx
    obtain ⟨f, hf, hxf⟩ := hU'.exists_basicOpen_le (⟨x, hx⟩ : U) (h hx)
    refine Opens.mem_iSup.mpr ⟨⟨X.presheaf.map (homOfLE h).op f, f, hf, rfl⟩, ?_⟩
    rw [Scheme.basicOpen_res]
    exact ⟨hx, hxf⟩
  · obtain ⟨a, ha, hr⟩ := r.2
    have hra : X.basicOpen r.1 = X.basicOpen a := by
      rw [hr, Scheme.basicOpen_res, inf_eq_right.mpr ha]
    let := algebraOfLE X (hle r)
    let := moduleOfLE M (hle r)
    let := isScalarTowerOfLE M (hle r)
    have : IsLocalization.Away a Γ(X, X.basicOpen r.1) :=
      hU'.isLocalization_of_eq_basicOpen a (homOfLE (hle r)) hra
    have := isLocalizedModule_restrictₗ M hU' a hra (hle r)
    exact IsLocalizedModule.isBaseChange (Submonoid.powers a) _ (restrictₗ M (hle r))

end DCAG.AlgebraicGeometry.QuasicoherentBaseChange
