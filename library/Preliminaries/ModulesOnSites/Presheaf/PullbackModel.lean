/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Presheaf/PullbackModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Extension of scalars for presheaves of modules

Let `α : R ⟶ R'` be a morphism of presheaves of commutative rings on a category.

## Main definitions

* `DCAG.PullbackModel.extendScalars`: the functor that sends a presheaf of `R`-modules `M` to the
  presheaf `V ↦ R'(V) ⊗ M(V)`, the tensor product over `R(V)`.
* `DCAG.PullbackModel.extendScalarsAdjunction`: this functor is left adjoint to restriction of
  scalars.

## Main results


## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 0GMW](https://stacks.math.columbia.edu/tag/0GMW)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct ChangeOfRings

universe u u₁ v₁

namespace DCAG.PullbackModel

section Algebra

variable {A B A' B' : Type u} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
  {αV : A →+* B} {αW : A' →+* B'} {ρ : A →+* A'} {σ : B →+* B'}
  [Module A B] [SMulCommClass A B B] [Module A' B'] [SMulCommClass A' B' B']
  (hB : ∀ (r : A) (b : B), r • b = αV r * b)
  (hB' : ∀ (r : A') (b : B'), r • b = αW r * b)
  (hα : ∀ r, σ (αV r) = αW (ρ r))
  {M M' : Type u} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A' M']
  (φ : M →ₛₗ[ρ] M')

/-- Base change of a semilinear map along a commuting square of ring homomorphisms, as an
additive map: `b ⊗ m ↦ σ b ⊗ φ m`. -/
noncomputable def baseChangeAddHom : (B ⊗[A] M) →+ (B' ⊗[A'] M') :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk'
      (fun b => AddMonoidHom.mk' (fun m => σ b ⊗ₜ[A'] φ m)
        (by intro x y; simp [TensorProduct.tmul_add]))
      (by intro x y; ext m; simp [TensorProduct.add_tmul]))
    (by
      intro r b m
      change σ (r • b) ⊗ₜ[A'] φ m = σ b ⊗ₜ[A'] φ (r • m)
      rw [hB, map_mul, hα, ← hB', TensorProduct.smul_tmul, φ.map_smulₛₗ])

omit [SMulCommClass A B B] [SMulCommClass A' B' B'] in
/-- `baseChangeAddHom` sends the pure tensor `b ⊗ m` to `σ b ⊗ φ m`. -/
lemma baseChangeAddHom_tmul (b : B) (m : M) :
    baseChangeAddHom hB hB' hα φ (b ⊗ₜ[A] m) = σ b ⊗ₜ[A'] φ m := rfl

/-- Base change of a semilinear map along a commuting square of ring homomorphisms, as a
`σ`-semilinear map. -/
noncomputable def baseChange : (B ⊗[A] M) →ₛₗ[σ] (B' ⊗[A'] M') where
  toFun := baseChangeAddHom hB hB' hα φ
  map_add' := map_add _
  map_smul' s x := by
    induction x using TensorProduct.inductionOn with
    | tmul b m =>
        rw [TensorProduct.smul_tmul', smul_eq_mul, baseChangeAddHom_tmul, baseChangeAddHom_tmul,
          map_mul, TensorProduct.smul_tmul', smul_eq_mul]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

end Algebra

section ModuleCat

variable {A B A' B' : Type u} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']

/-- The pure tensor `b ⊗ m` of `b : B` and `m : M`, as an element of the base change
`(ModuleCat.extendScalars f).obj M` of an `A`-module `M` along `f : A →+* B`. -/
noncomputable def tmul (f : A →+* B) {M : ModuleCat.{u} A} (b : B) (m : M) :
    (ModuleCat.extendScalars f).obj M :=
  b ⊗ₜ[A, f] m

/-- Scalar multiplication on a pure tensor: `b • (b' ⊗ m) = (b * b') ⊗ m`. -/
lemma smul_tmul (f : A →+* B) {M : ModuleCat.{u} A} (b b' : B) (m : M) :
    b • tmul f b' m = tmul f (b * b') m := rfl

/-- Two morphisms out of a base change are equal if they agree on the tensors `1 ⊗ m`. -/
lemma extendScalars_hom_ext (f : A →+* B) {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    {x y : (ModuleCat.extendScalars f).obj M ⟶ N}
    (h : ∀ m : M, x (tmul f 1 m) = y (tmul f 1 m)) : x = y :=
  ModuleCat.ExtendScalars.hom_ext h

/-- Base change of a semilinear map along a commuting square of ring homomorphisms, read as a
morphism between the base changes as `ModuleCat` objects. -/
noncomputable def baseChangeMap (αV : A →+* B) (αW : A' →+* B') {ρ : A →+* A'} {σ : B →+* B'}
    (hα : ∀ r, σ (αV r) = αW (ρ r)) {M : ModuleCat.{u} A} {M' : ModuleCat.{u} A'}
    (φ : ↑M →ₛₗ[ρ] ↑M') :
    (ModuleCat.extendScalars αV).obj M ⟶
      (ModuleCat.restrictScalars σ).obj ((ModuleCat.extendScalars αW).obj M') := by
  letI : Module A B := Module.compHom B αV
  letI : Module A' B' := Module.compHom B' αW
  letI : SMulCommClass A B B := ⟨fun a b b' => by
    change αV a * (b * b') = b * (αV a * b'); ring⟩
  letI : SMulCommClass A' B' B' := ⟨fun a b b' => by
    change αW a * (b * b') = b * (αW a * b'); ring⟩
  exact ModuleCat.semilinearMapAddEquiv σ _ _
    (baseChange (αV := αV) (αW := αW) (fun _ _ => rfl) (fun _ _ => rfl) hα φ)

/-- The adjunct along `ModuleCat.extendRestrictScalarsAdj f` of a morphism `x` out of the base
change sends `m` to `x (1 ⊗ m)`. -/
lemma homEquiv_apply_tmul (f : A →+* B) {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    (x : (ModuleCat.extendScalars f).obj M ⟶ N) (m : M) :
    (ModuleCat.extendRestrictScalarsAdj f).homEquiv M N x m = x (tmul f 1 m) := rfl

/-- The inverse adjunct along `ModuleCat.extendRestrictScalarsAdj f` of a morphism `ψ` sends the
pure tensor `1 ⊗ m` to `ψ m`. -/
lemma homEquiv_symm_apply_tmul (f : A →+* B) {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    (ψ : M ⟶ (ModuleCat.restrictScalars f).obj N) (m : M) :
    ((ModuleCat.extendRestrictScalarsAdj f).homEquiv M N).symm ψ (tmul f 1 m) = ψ m := by
  rw [← homEquiv_apply_tmul, Equiv.apply_symm_apply]

end ModuleCat

section Presheaf

open PresheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {R R' : Cᵒᵖ ⥤ CommRingCat.{u}} (α : R ⟶ R')

/-- The sections of `O ⋙ forget₂ CommRingCat RingCat` form a commutative ring. -/
noncomputable local instance commRingObjForget₂ (O : Cᵒᵖ ⥤ CommRingCat.{u}) (X : Cᵒᵖ) :
    CommRing ((O ⋙ forget₂ CommRingCat RingCat).obj X) :=
  inferInstanceAs (CommRing (O.obj X))

/-- A morphism of presheaves of commutative rings, read as a morphism of presheaves of
not necessarily commutative rings. -/
abbrev toRingCat : (R ⋙ forget₂ CommRingCat RingCat) ⟶ (R' ⋙ forget₂ CommRingCat RingCat) :=
  Functor.whiskerRight α (forget₂ CommRingCat RingCat)

/-- Naturality of `α` on elements: `R'(g) (α_V r) = α_W (R(g) r)`. -/
lemma app_naturality_apply {V W : Cᵒᵖ} (g : V ⟶ W) (r : R.obj V) :
    (R'.map g).hom ((α.app V).hom r) = (α.app W).hom ((R.map g).hom r) :=
  (RingHom.congr_fun (congrArg CommRingCat.Hom.hom (α.naturality g)) r).symm

/-- Objectwise extension of scalars of a presheaf of modules along a morphism `α : R ⟶ R'` of
presheaves of commutative rings: the presheaf of `R'`-modules `V ↦ R'(V) ⊗_{R(V)} M(V)`. -/
noncomputable def extendScalarsObj (M : PresheafOfModules.{u} (R ⋙ forget₂ _ _)) :
    PresheafOfModules.{u} (R' ⋙ forget₂ _ _) where
  obj V := (ModuleCat.extendScalars (α.app V).hom).obj (M.obj V)
  map {V W} g :=
    baseChangeMap (α.app V).hom (α.app W).hom (app_naturality_apply α g) (M.restrictₛₗ g)
  map_id V := by
    let iV : Module ↑(R.obj V) ↑(R'.obj V) :=
      ((ModuleCat.restrictScalars (α.app V).hom).obj (ModuleCat.of _ ↑(R'.obj V))).isModule
    ext m
    change ((R'.map (𝟙 V)).hom 1) ⊗ₜ[↑(R.obj V)] ((M.restrictₛₗ (𝟙 V)) m) = _
    rw [map_one, restrictₛₗ_apply]
    exact congrArg _ (ConcreteCategory.congr_hom (M.map_id V) m)
  map_comp {V W Z} g h := by
    let iZ : Module ↑(R.obj Z) ↑(R'.obj Z) :=
      ((ModuleCat.restrictScalars (α.app Z).hom).obj (ModuleCat.of _ ↑(R'.obj Z))).isModule
    ext m
    change ((R'.map (g ≫ h)).hom 1) ⊗ₜ[↑(R.obj Z)] (M.map (g ≫ h) m) = _
    rw [map_one, M.map_comp_apply]
    exact congrArg (· ⊗ₜ[↑(R.obj Z)] _)
      ((congrArg (R'.map h).hom (map_one (R'.map g).hom)).trans (map_one (R'.map h).hom)).symm

/-- The restriction maps of the objectwise extension of scalars, on pure tensors. -/
lemma extendScalarsObj_map_tmul (M : PresheafOfModules.{u} (R ⋙ forget₂ _ _)) {V W : Cᵒᵖ}
    (g : V ⟶ W) (b : R'.obj V) (m : M.obj V) :
    (extendScalarsObj α M).map g (tmul (α.app V).hom b m) =
      tmul (α.app W).hom ((R'.map g).hom b) (M.map g m) := rfl

/-- The restriction maps of the objectwise extension of scalars send `1 ⊗ m` to `1 ⊗ M(g) m`. -/
lemma extendScalarsObj_map_one_tmul (M : PresheafOfModules.{u} (R ⋙ forget₂ _ _)) {V W : Cᵒᵖ}
    (g : V ⟶ W) (m : M.obj V) :
    (extendScalarsObj α M).map g (tmul (α.app V).hom 1 m) =
      tmul (α.app W).hom 1 (M.map g m) := by
  rw [extendScalarsObj_map_tmul, map_one]

/-- Objectwise extension of scalars, as a functor between categories of presheaves of
modules. -/
noncomputable def extendScalars :
    PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat) ⥤
      PresheafOfModules.{u} (R' ⋙ forget₂ CommRingCat RingCat) where
  obj M := extendScalarsObj α M
  map {M N} ψ :=
    { app V := (ModuleCat.extendScalars (α.app V).hom).map (Hom.app ψ V)
      naturality := fun {V W} g => by
        refine extendScalars_hom_ext _ fun m => ?_
        change tmul (α.app W).hom ((R'.map g).hom 1) (Hom.app ψ W (M.map g m))
            = tmul (α.app W).hom ((R'.map g).hom 1) (N.map g (Hom.app ψ V m))
        rw [naturality_apply] }
  map_id M := by
    refine PresheafOfModules.hom_ext fun V => ?_
    exact (ModuleCat.extendScalars (α.app V).hom).map_id (M.obj V)
  map_comp {M N P} ψ χ := by
    refine PresheafOfModules.hom_ext fun V => ?_
    exact (ModuleCat.extendScalars (α.app V).hom).map_comp (Hom.app ψ V) (Hom.app χ V)

section Transpose

variable {M : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)}
  {N : PresheafOfModules.{u} (R' ⋙ forget₂ CommRingCat RingCat)}

/-- The adjoint transpose of a morphism `M ⟶ restrictScalars (toRingCat α) N`, objectwise. -/
noncomputable def transposeApp
    (h : M ⟶ (PresheafOfModules.restrictScalars.{u} (toRingCat α)).obj N) (V : Cᵒᵖ) :
    (extendScalarsObj α M).obj V ⟶ N.obj V :=
  ((ModuleCat.extendRestrictScalarsAdj (α.app V).hom).homEquiv (M.obj V) (N.obj V)).symm
    (Hom.app h V)

/-- `transposeApp α h V` sends the pure tensor `1 ⊗ m` to `h_V m`. -/
lemma transposeApp_tmul (h : M ⟶ (PresheafOfModules.restrictScalars.{u} (toRingCat α)).obj N)
    (V : Cᵒᵖ) (m : M.obj V) :
    transposeApp α h V (tmul (α.app V).hom 1 m) = Hom.app h V m :=
  homEquiv_symm_apply_tmul _ _ _

end Transpose

/-- Extension of scalars is left adjoint to restriction of scalars for presheaves of modules. -/
noncomputable def extendScalarsAdjunction :
    extendScalars α ⊣ PresheafOfModules.restrictScalars.{u} (toRingCat α) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M N =>
        { toFun := fun f =>
            { app := fun V => (ModuleCat.extendRestrictScalarsAdj (α.app V).hom).homEquiv
                (M.obj V) (N.obj V) (Hom.app f V)
              naturality := fun {V W} g => by
                ext m
                change Hom.app f W (tmul (α.app W).hom 1 (M.map g m))
                    = N.map g (Hom.app f V (tmul (α.app V).hom 1 m))
                rw [← extendScalarsObj_map_one_tmul]
                exact naturality_apply f g (tmul (α.app V).hom 1 m) }
          invFun := fun h =>
            { app := fun V => transposeApp α h V
              naturality := fun {V W} g => by
                refine extendScalars_hom_ext _ fun m => ?_
                change transposeApp α h W
                      (tmul (α.app W).hom ((R'.map g).hom 1) (M.map g m))
                    = N.map g (transposeApp α h V (tmul (α.app V).hom 1 m))
                rw [map_one, transposeApp_tmul]
                exact (transposeApp_tmul α h W (M.map g m)).trans (naturality_apply h g m) }
          left_inv := fun _ => PresheafOfModules.hom_ext fun _ => Equiv.symm_apply_apply _ _
          right_inv := fun _ => PresheafOfModules.hom_ext fun _ => Equiv.apply_symm_apply _ _ }
      homEquiv_naturality_left_symm := fun f h =>
        PresheafOfModules.hom_ext fun V =>
          (ModuleCat.extendRestrictScalarsAdj (α.app V).hom).homEquiv_naturality_left_symm
            (Hom.app f V) (Hom.app h V)
      homEquiv_naturality_right := fun f h =>
        PresheafOfModules.hom_ext fun V =>
          (ModuleCat.extendRestrictScalarsAdj (α.app V).hom).homEquiv_naturality_right
            (Hom.app f V) (Hom.app h V) }

/-- Objectwise extension of scalars is a left adjoint. -/
instance : (extendScalars α).IsLeftAdjoint := (extendScalarsAdjunction α).isLeftAdjoint

/-- Restriction of scalars of presheaves of modules is a right adjoint. -/
instance : (PresheafOfModules.restrictScalars.{u} (toRingCat α)).IsRightAdjoint :=
  (extendScalarsAdjunction α).isRightAdjoint

end Presheaf

section Filtered

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The index category of the objectwise colimit `U ↦ colim_{V, U ⊆ f⁻¹V} A(V)` computing the
left adjoint of `PresheafOfModules.pushforward₀ (Opens.map f)` is filtered. -/
instance isFiltered_costructuredArrow_opensMap (U : Opens X) :
    IsFiltered (CostructuredArrow (Opens.map f).op (op U)) :=
  inferInstance

end Filtered

end DCAG.PullbackModel
