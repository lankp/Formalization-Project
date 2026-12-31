/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Presheaf/ChangeOfRingsAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf

/-!
# Change of rings for presheaves of modules

Let `θ : O₁ ⟶ O₂` be a morphism of presheaves of commutative rings on a category.

## Main definitions

* `DCAG.PresheafOfModules.ChangeOfRings.changeOfRings`: the functor that sends a presheaf of
  `O₁`-modules `G` to the presheaf `X ↦ O₂(X) ⊗ G(X)`, the tensor product over `O₁(X)`.
* `DCAG.PresheafOfModules.ChangeOfRings.changeOfRingsAdjunction`: this functor is left adjoint to
  restriction of scalars.

## References

* [Stacks Project, Tag 03CU](https://stacks.math.columbia.edu/tag/03CU)
-/

@[expose] public section

open CategoryTheory TensorProduct

namespace DCAG.PresheafOfModules.ChangeOfRings

variable {C : Type*} [Category C]

export DCAG.PresheafOfRings (ringPresheaf)

/-- A presheaf of modules over a presheaf of commutative rings `O`. -/
abbrev PMod (O : Cᵒᵖ ⥤ CommRingCat) : Type _ := PresheafOfModules (ringPresheaf O)

variable {O₁ O₂ : Cᵒᵖ ⥤ CommRingCat}

/-- Restriction of scalars along `θ : O₁ ⟶ O₂`, as a functor from presheaves of `O₂`-modules to
presheaves of `O₁`-modules. -/
noncomputable def restrictScalars (θ : O₁ ⟶ O₂) : PMod O₂ ⥤ PMod O₁ :=
  PresheafOfModules.restrictScalars (Functor.whiskerRight θ (forget₂ CommRingCat RingCat))

/-- The additive map `a ⊗ x ↦ q a ⊗ φ x` of a map `φ` that is semilinear along `p`, for a
commutative square of ring homomorphisms. -/
noncomputable def tmulMap (R₁ R₂ R₁' R₂' : Type*)
    [CommRing R₁] [CommRing R₂] [CommRing R₁'] [CommRing R₂']
    [Algebra R₁ R₂] [Algebra R₁' R₂']
    (p : R₁ →+* R₁') (q : R₂ →+* R₂')
    (hsq : q.comp (algebraMap R₁ R₂) = (algebraMap R₁' R₂').comp p)
    (M : Type*) [AddCommGroup M] [Module R₁ M]
    (M' : Type*) [AddCommGroup M'] [Module R₁' M']
    (φ : M →+ M') (hφ : ∀ (r : R₁) (x : M), φ (r • x) = p r • φ x) :
    (TensorProduct R₁ R₂ M) →+ (TensorProduct R₁' R₂' M') := by
  refine TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun x => (q a) ⊗ₜ[R₁'] (φ x)) ?_) ?_) ?_
  · intro x y; simp [TensorProduct.tmul_add]
  · intro a b; ext x; simp [map_add, TensorProduct.add_tmul]
  · intro r a x
    simp only [AddMonoidHom.mk'_apply]
    rw [hφ]
    have hra : (r • a) = (algebraMap R₁ R₂) r * a := Algebra.smul_def r a
    rw [hra, map_mul]
    rw [show q ((algebraMap R₁ R₂) r) = (algebraMap R₁' R₂') (p r) from
      RingHom.congr_fun hsq r]
    rw [show ((algebraMap R₁' R₂') (p r) * q a) = (p r) • (q a) from
      (Algebra.smul_def (p r) (q a)).symm]
    rw [TensorProduct.smul_tmul]

/-- The map `tmulMap` sends `a ⊗ x` to `q a ⊗ φ x`. -/
@[simp] theorem tmulMap_tmul (R₁ R₂ R₁' R₂' : Type*)
    [CommRing R₁] [CommRing R₂] [CommRing R₁'] [CommRing R₂']
    [Algebra R₁ R₂] [Algebra R₁' R₂']
    (p : R₁ →+* R₁') (q : R₂ →+* R₂')
    (hsq : q.comp (algebraMap R₁ R₂) = (algebraMap R₁' R₂').comp p)
    (M : Type*) [AddCommGroup M] [Module R₁ M]
    (M' : Type*) [AddCommGroup M'] [Module R₁' M']
    (φ : M →+ M') (hφ : ∀ (r : R₁) (x : M), φ (r • x) = p r • φ x)
    (a : R₂) (x : M) :
    tmulMap R₁ R₂ R₁' R₂' p q hsq M M' φ hφ (a ⊗ₜ[R₁] x) = (q a) ⊗ₜ[R₁'] (φ x) := by
  simp only [tmulMap, TensorProduct.liftAddHom_tmul, AddMonoidHom.mk'_apply]

/-- The map `tmulMap` is semilinear along `q`. -/
theorem tmulMap_smul (R₁ R₂ R₁' R₂' : Type*)
    [CommRing R₁] [CommRing R₂] [CommRing R₁'] [CommRing R₂']
    [Algebra R₁ R₂] [Algebra R₁' R₂']
    (p : R₁ →+* R₁') (q : R₂ →+* R₂')
    (hsq : q.comp (algebraMap R₁ R₂) = (algebraMap R₁' R₂').comp p)
    (M : Type*) [AddCommGroup M] [Module R₁ M]
    (M' : Type*) [AddCommGroup M'] [Module R₁' M']
    (φ : M →+ M') (hφ : ∀ (r : R₁) (x : M), φ (r • x) = p r • φ x)
    (s : R₂) (t : TensorProduct R₁ R₂ M) :
    tmulMap R₁ R₂ R₁' R₂' p q hsq M M' φ hφ (s • t) =
      q s • tmulMap R₁ R₂ R₁' R₂' p q hsq M M' φ hφ t := by
  induction t with
  | add a b ha hb => simp [ha, hb, smul_add]
  | tmul a x =>
    simp only [smul_tmul', smul_eq_mul]
    rw [tmulMap_tmul, tmulMap_tmul, map_mul, TensorProduct.smul_tmul', smul_eq_mul]

/-- In `R₂ ⊗ M`, scalars of `R₁` move from the second factor to the tensor. -/
private theorem one_tmul_smul (R₁ R₂ : Type*) [CommRing R₁] [CommRing R₂] [Algebra R₁ R₂]
    (M : Type*) [AddCommGroup M] [Module R₁ M] (r : R₁) (x : M) :
    (1 : R₂) ⊗ₜ[R₁] (r • x) = algebraMap R₁ R₂ r • ((1 : R₂) ⊗ₜ[R₁] x) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul,
    Algebra.smul_def, mul_one]

/-- The `O₂(X)`-module `O₂(X) ⊗ G(X)`, the tensor product over `O₁(X)`. -/
noncomputable def cofObj (θ : O₁ ⟶ O₂) (G : PMod O₁) (X : Cᵒᵖ) : ModuleCat ((ringPresheaf O₂).obj
    X) :=
  letI := (θ.app X).hom.toAlgebra
  ModuleCat.of (O₂.obj X) (TensorProduct (O₁.obj X) (O₂.obj X) (G.obj X))

/-- The morphism `θ` is compatible with the restriction maps, as an equality of ring homomorphisms.
-/
theorem nat_sq (θ : O₁ ⟶ O₂) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    letI := (θ.app X).hom.toAlgebra
    letI := (θ.app Y).hom.toAlgebra
    ((O₂.map f).hom).comp (algebraMap (O₁.obj X) (O₂.obj X)) =
      (algebraMap (O₁.obj Y) (O₂.obj Y)).comp ((O₁.map f).hom) := by
  change ((O₂.map f).hom).comp ((θ.app X).hom) = ((θ.app Y).hom).comp ((O₁.map f).hom)
  have := θ.naturality f
  ext z
  have h2 := congrArg (fun (m : O₁.obj X ⟶ O₂.obj Y) => m.hom z) this
  simp only [CommRingCat.comp_apply] at h2
  exact h2.symm

/-- The `O(Y)`-module structure on the restriction of scalars of an `O(Y)`-module along `O(f)`. -/
noncomputable local instance moduleRestrictScalarsObj (O : Cᵒᵖ ⥤ CommRingCat) {X Y : Cᵒᵖ}
    (f : X ⟶ Y) (M : ModuleCat ((ringPresheaf O).obj Y)) :
    Module (O.obj Y) ((ModuleCat.restrictScalars ((ringPresheaf O).map f).hom).obj M) :=
  inferInstanceAs (Module ((ringPresheaf O).obj Y) M)

/-- The restriction maps of a presheaf of modules are semilinear. -/
theorem G_semilin (G : PMod O₁) {X Y : Cᵒᵖ} (f : X ⟶ Y) (r : O₁.obj X) (x : G.obj X) :
    (G.map f).hom (r • x) = (O₁.map f).hom r • (G.map f).hom x :=
  (G.map f).hom.map_smul r x

/-- The restriction map `a ⊗ x ↦ O₂(f)(a) ⊗ G(f)(x)`. -/
noncomputable def cofMap (θ : O₁ ⟶ O₂) (G : PMod O₁) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    cofObj θ G X ⟶ (ModuleCat.restrictScalars ((ringPresheaf O₂).map f).hom).obj (cofObj θ G
        Y) := by
  letI := (θ.app X).hom.toAlgebra
  letI := (θ.app Y).hom.toAlgebra
  refine ModuleCat.ofHom (R := O₂.obj X) (X := cofObj θ G X)
    (Y := (ModuleCat.restrictScalars ((ringPresheaf O₂).map f).hom).obj (cofObj θ G Y))
    { toFun := tmulMap (O₁.obj X) (O₂.obj X) (O₁.obj Y) (O₂.obj Y)
        (O₁.map f).hom (O₂.map f).hom (nat_sq θ f)
        (G.obj X) (G.obj Y) (G.map f).hom.toAddMonoidHom (G_semilin G f)
      map_add' := map_add _
      map_smul' := ?_ }
  intro s t
  exact tmulMap_smul (O₁.obj X) (O₂.obj X) (O₁.obj Y) (O₂.obj Y)
    (O₁.map f).hom (O₂.map f).hom (nat_sq θ f)
    (G.obj X) (G.obj Y) (G.map f).hom.toAddMonoidHom (G_semilin G f) s t

/-- The restriction map sends `a ⊗ x` to `O₂(f)(a) ⊗ G(f)(x)`. -/
theorem cofMap_tmul (θ : O₁ ⟶ O₂) (G : PMod O₁) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (a : O₂.obj X) (x : G.obj X) :
    letI := (θ.app X).hom.toAlgebra
    letI := (θ.app Y).hom.toAlgebra
    (cofMap θ G f).hom (a ⊗ₜ[O₁.obj X] x) = ((O₂.map f).hom a) ⊗ₜ[O₁.obj Y] ((G.map f).hom x) := by
  let := (θ.app X).hom.toAlgebra
  let := (θ.app Y).hom.toAlgebra
  change (tmulMap (O₁.obj X) (O₂.obj X) (O₁.obj Y) (O₂.obj Y)
        (O₁.map f).hom (O₂.map f).hom (nat_sq θ f)
        (G.obj X) (G.obj Y) (G.map f).hom.toAddMonoidHom (G_semilin G f)) (a ⊗ₜ[O₁.obj X] x) = _
  exact (tmulMap_tmul ..)

/-- Two morphisms out of `cofObj θ G X` agree if they agree on pure tensors. -/
private theorem cofObj_hom_ext (θ : O₁ ⟶ O₂) (G : PMod O₁) (X : Cᵒᵖ)
    {M : ModuleCat (O₂.obj X)} (f g : cofObj θ G X ⟶ M)
    (h : letI := (θ.app X).hom.toAlgebra
      ∀ (a : O₂.obj X) (x : G.obj X), f.hom (a ⊗ₜ[O₁.obj X] x) = g.hom (a ⊗ₜ[O₁.obj X] x)) :
    f = g := by
  let := (θ.app X).hom.toAlgebra
  refine ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
  induction t using TensorProduct.inductionOn with
  | add a b ha hb =>
    exact (map_add f.hom a b).trans
      ((congrArg₂ (· + ·) ha hb).trans (map_add g.hom a b).symm)
  | tmul a x => exact h a x

/-- The restriction map along an identity is the identity. -/
theorem cof_map_id (θ : O₁ ⟶ O₂) (G : PMod O₁) (X : Cᵒᵖ) :
    cofMap θ G (𝟙 X) =
      (ModuleCat.restrictScalarsId' ((ringPresheaf O₂).map (𝟙 X)).hom (by simp)).inv.app
        (cofObj θ G X) := by
  let := (θ.app X).hom.toAlgebra
  refine cofObj_hom_ext θ _ _ _ _ fun a x => ?_
  exact (cofMap_tmul ..).trans (congrArg₂
    (fun (b : O₂.obj X) (y : G.obj X) ↦ b ⊗ₜ[O₁.obj X] y)
    (ConcreteCategory.congr_hom (O₂.map_id X) a) (ConcreteCategory.congr_hom (G.map_id X) x))

/-- The restriction maps `cofMap` are compatible with composition. -/
theorem cof_map_comp (θ : O₁ ⟶ O₂) (G : PMod O₁) {X Y Z : Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    cofMap θ G (f ≫ g) =
      cofMap θ G f ≫
        (ModuleCat.restrictScalars ((ringPresheaf O₂).map f).hom).map (cofMap θ G g) ≫
          (ModuleCat.restrictScalarsComp' ((ringPresheaf O₂).map f).hom
              ((ringPresheaf O₂).map g).hom ((ringPresheaf O₂).map (f ≫ g)).hom
              (congrArg RingCat.Hom.hom ((ringPresheaf O₂).map_comp f g))).inv.app
                (cofObj θ G Z) := by
  let := (θ.app X).hom.toAlgebra
  let := (θ.app Y).hom.toAlgebra
  let := (θ.app Z).hom.toAlgebra
  refine cofObj_hom_ext θ _ _ _ _ fun a x => ?_
  change (cofMap θ G (f ≫ g)).hom (a ⊗ₜ[O₁.obj X] x) =
    (cofMap θ G g).hom ((cofMap θ G f).hom (a ⊗ₜ[O₁.obj X] x))
  refine (cofMap_tmul θ G (f ≫ g) a x).trans (Eq.trans ?_ ((congrArg (cofMap θ G g).hom
    (cofMap_tmul θ G f a x)).trans (cofMap_tmul θ G g _ _)).symm)
  exact congrArg₂ (fun (b : O₂.obj Z) (y : G.obj Z) ↦ b ⊗ₜ[O₁.obj Z] y)
    (ConcreteCategory.congr_hom (O₂.map_comp f g) a) (G.map_comp_apply f g x)

/-- The presheaf of `O₂`-modules `X ↦ O₂(X) ⊗ G(X)`, the tensor product over `O₁(X)`. -/
noncomputable def changeOfRingsObj (θ : O₁ ⟶ O₂) (G : PMod O₁) : PMod O₂ where
  obj X := cofObj θ G X
  map f := cofMap θ G f
  map_id X := cof_map_id θ G X
  map_comp f g := cof_map_comp θ G f g

/-- The component at `X` of the morphism `changeOfRingsObj θ G ⟶ changeOfRingsObj θ H`
induced by `φ : G ⟶ H`, namely `id ⊗ φ_X : O₂(X) ⊗ G(X) → O₂(X) ⊗ H(X)`. -/
noncomputable def cofHomApp (θ : O₁ ⟶ O₂) {G H : PMod O₁} (φ : G ⟶ H) (X : Cᵒᵖ) :
    cofObj θ G X ⟶ cofObj θ H X := by
  letI := (θ.app X).hom.toAlgebra
  refine ModuleCat.ofHom (R := O₂.obj X) (X := cofObj θ G X) (Y := cofObj θ H X)
    (LinearMap.baseChange (O₂.obj X) ?_)
  exact (φ.app X).hom

/-- The map `cofHomApp θ φ X` sends `a ⊗ x` to `a ⊗ φ_X(x)`. -/
theorem cofHomApp_tmul (θ : O₁ ⟶ O₂) {G H : PMod O₁} (φ : G ⟶ H) (X : Cᵒᵖ)
    (a : O₂.obj X) (x : G.obj X) :
    letI := (θ.app X).hom.toAlgebra
    (cofHomApp θ φ X).hom (a ⊗ₜ[O₁.obj X] x) = a ⊗ₜ[O₁.obj X] ((φ.app X).hom x) := by
  let := (θ.app X).hom.toAlgebra
  rfl

/-- The morphism `changeOfRingsObj θ G ⟶ changeOfRingsObj θ H` induced by `φ : G ⟶ H`. -/
noncomputable def cofHom (θ : O₁ ⟶ O₂) {G H : PMod O₁} (φ : G ⟶ H) :
    changeOfRingsObj θ G ⟶ changeOfRingsObj θ H :=
  PresheafOfModules.Hom.mk (fun X => cofHomApp θ φ X) (by
    intro X Y f
    let := (θ.app X).hom.toAlgebra
    let := (θ.app Y).hom.toAlgebra
    refine cofObj_hom_ext θ _ _ _ _ fun a x => ?_
    change (cofHomApp θ φ Y).hom ((cofMap θ G f).hom (a ⊗ₜ[O₁.obj X] x)) =
      (cofMap θ H f).hom ((cofHomApp θ φ X).hom (a ⊗ₜ[O₁.obj X] x))
    refine ((congrArg (cofHomApp θ φ Y).hom (cofMap_tmul θ G f a x)).trans
      (cofHomApp_tmul θ φ Y _ _)).trans (Eq.symm ((congrArg (cofMap θ H f).hom
        (cofHomApp_tmul θ φ X a x)).trans ((cofMap_tmul θ H f _ _).trans ?_)))
    exact congrArg (fun y : H.obj Y ↦ (O₂.map f).hom a ⊗ₜ[O₁.obj Y] y)
      (PresheafOfModules.naturality_apply φ f x).symm)

/-- The morphism `cofHom θ φ` sends `a ⊗ x` to `a ⊗ φ_X(x)`. -/
theorem cofHom_app_tmul (θ : O₁ ⟶ O₂) {G H : PMod O₁} (φ : G ⟶ H) (X : Cᵒᵖ)
    (a : O₂.obj X) (x : G.obj X) :
    letI := (θ.app X).hom.toAlgebra
    ((cofHom θ φ).app X).hom (a ⊗ₜ[O₁.obj X] x) = a ⊗ₜ[O₁.obj X] ((φ.app X).hom x) := by
  let := (θ.app X).hom.toAlgebra
  change (cofHomApp θ φ X).hom (a ⊗ₜ[O₁.obj X] x) = _
  rw [cofHomApp_tmul]

/-- The construction `cofHom` preserves identities. -/
theorem cofHom_id (θ : O₁ ⟶ O₂) (G : PMod O₁) : cofHom θ (𝟙 G) = 𝟙 (changeOfRingsObj θ G) := by
  refine PresheafOfModules.hom_ext fun X => ?_
  refine cofObj_hom_ext θ _ _ _ _ fun a x => ?_
  exact cofHom_app_tmul θ (𝟙 G) X a x

/-- The construction `cofHom` preserves compositions. -/
theorem cofHom_comp (θ : O₁ ⟶ O₂) {G H K : PMod O₁} (φ : G ⟶ H) (ψ : H ⟶ K) :
    cofHom θ (φ ≫ ψ) = cofHom θ φ ≫ cofHom θ ψ := by
  refine PresheafOfModules.hom_ext fun X => ?_
  refine cofObj_hom_ext θ _ _ _ _ fun a x => ?_
  exact (cofHom_app_tmul θ (φ ≫ ψ) X a x).trans
    ((congrArg _ (cofHom_app_tmul θ φ X a x)).trans (cofHom_app_tmul θ ψ X a _)).symm

/-- The functor that sends a presheaf of `O₁`-modules `G` to the presheaf `X ↦ O₂(X) ⊗ G(X)`. -/
noncomputable def changeOfRings (θ : O₁ ⟶ O₂) : PMod O₁ ⥤ PMod O₂ where
  obj G := changeOfRingsObj θ G
  map φ := cofHom θ φ
  map_id G := cofHom_id θ G
  map_comp φ ψ := cofHom_comp θ φ ψ

/-- The map `a ⊗ x ↦ a • φ_X(x)` of a morphism `φ` from `G` to the restriction of scalars of `F`. -/
noncomputable def counitApp (θ : O₁ ⟶ O₂) {G : PMod O₁} {F : PMod O₂}
    (φ : G ⟶ (restrictScalars θ).obj F) (X : Cᵒᵖ) :
    cofObj θ G X ⟶ F.obj X := by
  letI := (θ.app X).hom.toAlgebra
  let g : G.obj X →+ F.obj X := (φ.app X).hom.toAddMonoidHom
  have hg (r : O₁.obj X) (x : G.obj X) :
      g (r • x) = algebraMap (O₁.obj X) (O₂.obj X) r • g x :=
    (φ.app X).hom.map_smul r x
  let A : TensorProduct (O₁.obj X) (O₂.obj X) (G.obj X) →+ F.obj X :=
    TensorProduct.liftAddHom
      (AddMonoidHom.mk'
        (fun a => AddMonoidHom.mk' (fun x => a • g x) (fun x y => by rw [map_add, smul_add]))
        (fun a b => AddMonoidHom.ext fun x => add_smul a b (g x)))
      (fun r a x => by
        change (r • a) • g x = a • g (r • x)
        rw [hg, Algebra.smul_def, smul_smul, mul_comm])
  have hAsmul : ∀ (s : O₂.obj X) (t : TensorProduct (O₁.obj X) (O₂.obj X) (G.obj X)),
      A (s • t) = s • A t := by
    intro s t
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [smul_add, map_add, ha, hb]
    | tmul a x =>
      simp only [A, smul_tmul', smul_eq_mul, TensorProduct.liftAddHom_tmul,
        AddMonoidHom.mk'_apply, smul_smul]
  exact ModuleCat.ofHom (R := O₂.obj X) (X := cofObj θ G X) (Y := F.obj X)
    { toFun := A
      map_add' := map_add A
      map_smul' := hAsmul }

/-- `counitApp` on pure tensors: `a ⊗ x ↦ a • φ_X(x)`. -/
theorem counitApp_tmul (θ : O₁ ⟶ O₂) {G : PMod O₁} {F : PMod O₂}
    (φ : G ⟶ (restrictScalars θ).obj F) (X : Cᵒᵖ)
    (a : O₂.obj X) (x : G.obj X) :
    letI := (θ.app X).hom.toAlgebra
    (counitApp θ φ X).hom (a ⊗ₜ[O₁.obj X] x) = a • (show F.obj X from (φ.app X).hom x) := by
  let := (θ.app X).hom.toAlgebra
  rfl

/-- The morphism of presheaves of `O₂`-modules with the components `a ⊗ x ↦ a • φ_X(x)`. -/
noncomputable def counitHom (θ : O₁ ⟶ O₂) {G : PMod O₁} {F : PMod O₂}
    (φ : G ⟶ (restrictScalars θ).obj F) :
    (changeOfRings θ).obj G ⟶ F :=
  PresheafOfModules.Hom.mk (fun X => counitApp θ φ X) (by
    intro X Y f
    let := (θ.app X).hom.toAlgebra
    let := (θ.app Y).hom.toAlgebra
    refine cofObj_hom_ext θ _ _ _ _ fun a x => ?_
    change (counitApp θ φ Y).hom ((cofMap θ G f).hom (a ⊗ₜ[O₁.obj X] x)) =
      (F.map f).hom ((counitApp θ φ X).hom (a ⊗ₜ[O₁.obj X] x))
    refine ((congrArg (counitApp θ φ Y).hom (cofMap_tmul θ G f a x)).trans
      (counitApp_tmul θ φ Y _ _)).trans (Eq.symm ((congrArg (F.map f).hom
        (counitApp_tmul θ φ X a x)).trans (((F.map f).hom.map_smul a _).trans ?_)))
    exact congrArg (fun y : F.obj Y ↦ (O₂.map f).hom a • y)
      (PresheafOfModules.naturality_apply φ f x).symm)

/-- The map `x ↦ ψ_X(1 ⊗ x)` of a morphism `ψ` from the change of rings of `G` to `F`. -/
noncomputable def unitApp (θ : O₁ ⟶ O₂) {G : PMod O₁} {F : PMod O₂}
    (ψ : (changeOfRings θ).obj G ⟶ F) (X : Cᵒᵖ) :
    G.obj X ⟶ ((restrictScalars θ).obj F).obj X := by
  letI := (θ.app X).hom.toAlgebra
  refine ModuleCat.ofHom (R := O₁.obj X) (X := G.obj X)
    (Y := ((restrictScalars θ).obj F).obj X)
    { toFun := fun x => (ψ.app X).hom ((1 : O₂.obj X) ⊗ₜ[O₁.obj X] x)
      map_add' := fun x y =>
        (congrArg (ψ.app X).hom (TensorProduct.tmul_add (1 : O₂.obj X) x y)).trans
          (map_add (ψ.app X).hom _ _)
      map_smul' := fun r x => by
        exact (congrArg (ψ.app X).hom (one_tmul_smul (O₁.obj X) (O₂.obj X) (G.obj X) r x)).trans
          ((ψ.app X).hom.map_smul _ _) }

/-- `unitApp` formula: `x ↦ ψ_X(1 ⊗ x)`. -/
theorem unitApp_apply (θ : O₁ ⟶ O₂) {G : PMod O₁} {F : PMod O₂}
    (ψ : (changeOfRings θ).obj G ⟶ F) (X : Cᵒᵖ) (x : G.obj X) :
    letI := (θ.app X).hom.toAlgebra
    (unitApp θ ψ X).hom x = (ψ.app X).hom ((1 : O₂.obj X) ⊗ₜ[O₁.obj X] x) := by
  let := (θ.app X).hom.toAlgebra
  rfl

/-- The morphism of presheaves of `O₁`-modules with the components `x ↦ ψ_X(1 ⊗ x)`. -/
noncomputable def unitHom (θ : O₁ ⟶ O₂) {G : PMod O₁} {F : PMod O₂}
    (ψ : (changeOfRings θ).obj G ⟶ F) :
    G ⟶ (restrictScalars θ).obj F :=
  PresheafOfModules.Hom.mk (fun X => unitApp θ ψ X) (by
    intro X Y f
    let := (θ.app X).hom.toAlgebra
    let := (θ.app Y).hom.toAlgebra
    refine ModuleCat.hom_ext ?_
    refine LinearMap.ext (fun x => ?_)
    refine Eq.trans (congrArg (ψ.app Y).hom ?_)
      (PresheafOfModules.naturality_apply ψ f ((1 : O₂.obj X) ⊗ₜ[O₁.obj X] x))
    exact ((cofMap_tmul θ G f 1 x).trans (congrArg
      (fun b : O₂.obj Y ↦ b ⊗ₜ[O₁.obj Y] (show G.obj Y from (G.map f).hom x))
        (map_one (O₂.map f).hom))).symm)

/-- The bijection between the morphisms from the change of rings of `G` to `F` and the morphisms
from `G` to the restriction of scalars of `F`. It sends `ψ` to `x ↦ ψ_X(1 ⊗ x)`. -/
@[stacks 03CU "the canonical bijection of Hom-sets"]
noncomputable def homEquivCore (θ : O₁ ⟶ O₂) (G : PMod O₁) (F : PMod O₂) :
    ((changeOfRings θ).obj G ⟶ F) ≃ (G ⟶ (restrictScalars θ).obj F) where
  toFun ψ := unitHom θ ψ
  invFun φ := counitHom θ φ
  left_inv ψ := by
    refine PresheafOfModules.hom_ext fun X => ?_
    let := (θ.app X).hom.toAlgebra
    refine cofObj_hom_ext θ _ _ _ _ fun a x => ?_
    refine (counitApp_tmul θ (unitHom θ ψ) X a x).trans (((ψ.app X).hom.map_smul a _).symm.trans ?_)
    exact congrArg (ψ.app X).hom ((TensorProduct.smul_tmul' a (1 : O₂.obj X) x).trans
      (congrArg (· ⊗ₜ[O₁.obj X] x) (mul_one a)))
  right_inv φ := by
    refine PresheafOfModules.hom_ext fun X => ?_
    let := (θ.app X).hom.toAlgebra
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact (counitApp_tmul θ φ X 1 x).trans (one_smul (O₂.obj X) (show F.obj X from _))

/-- The construction `counitHom` is natural in the presheaf of `O₁`-modules. -/
private theorem counitHom_comp (θ : O₁ ⟶ O₂) {G' G : PMod O₁} {F : PMod O₂} (h : G' ⟶ G)
    (g : G ⟶ (restrictScalars θ).obj F) :
    counitHom θ (h ≫ g) = cofHom θ h ≫ counitHom θ g := by
  refine PresheafOfModules.hom_ext fun X ↦ ?_
  let := (θ.app X).hom.toAlgebra
  refine cofObj_hom_ext θ _ _ _ _ fun a x ↦ ?_
  exact (counitApp_tmul θ (h ≫ g) X a x).trans ((congrArg (counitApp θ g X).hom
    (cofHomApp_tmul θ h X a x)).trans (counitApp_tmul θ g X a _)).symm

/-- The construction `unitHom` is natural in the presheaf of `O₂`-modules. -/
private theorem unitHom_comp (θ : O₁ ⟶ O₂) {G : PMod O₁} {F F' : PMod O₂}
    (f : changeOfRingsObj θ G ⟶ F) (g : F ⟶ F') :
    unitHom θ (f ≫ g) = unitHom θ f ≫ (restrictScalars θ).map g := by
  refine PresheafOfModules.hom_ext fun X ↦ ?_
  let := (θ.app X).hom.toAlgebra
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  exact (unitApp_apply θ (f ≫ g) X x).trans
    (congrArg (g.app X).hom (unitApp_apply θ f X x)).symm

/-- Change of rings along `θ` is left adjoint to restriction of scalars along `θ`. -/
@[stacks 03CU "the adjunction: restriction and change of rings are adjoint"]
noncomputable def changeOfRingsAdjunction (θ : O₁ ⟶ O₂) :
    changeOfRings θ ⊣ restrictScalars θ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun G F => homEquivCore θ G F
      homEquiv_naturality_left_symm := by exact fun h g ↦ counitHom_comp θ h g
      homEquiv_naturality_right := by exact fun f g ↦ unitHom_comp θ f g }

/-- The unit of the adjunction sends `x` to `1 ⊗ x`. -/
@[simp]
theorem changeOfRingsAdjunction_unit_app_apply (θ : O₁ ⟶ O₂) (G : PMod O₁) (X : Cᵒᵖ)
    (x : G.obj X) :
    letI := (θ.app X).hom.toAlgebra
    (((changeOfRingsAdjunction θ).unit.app G).app X).hom x
      = (1 : O₂.obj X) ⊗ₜ[O₁.obj X] x := by
  let := (θ.app X).hom.toAlgebra
  exact unitApp_apply θ (𝟙 ((changeOfRings θ).obj G)) X x

end DCAG.PresheafOfModules.ChangeOfRings
