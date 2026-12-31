/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Flat
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor

/-!
# Tensor products of presheaves of modules and local bijections

Let `O` be a presheaf of commutative rings on a site.

## Main definitions

* `DCAG.presheafTensorRight`: the functor `- ⊗ F` on presheaves of modules.
* `DCAG.tensorHomEquiv`: the morphisms out of a tensor product are the bilinear maps.

## Main results

* `DCAG.isIso_sheafification_map_tensorRight_map`: the tensor product with a presheaf of modules
  preserves the morphisms inverted by sheafification.
* `DCAG.SheafOfModules.sheafTensorRight_shortExact_of_flat_factor`: the tensor product with a flat
  sheaf of modules preserves short exact sequences.

## References

* [Stacks Project, Tag 03ER](https://stacks.math.columbia.edu/tag/03ER)
* [Stacks Project, Tag 03ET](https://stacks.math.columbia.edu/tag/03ET)
* [Stacks Project, Tag 03EX](https://stacks.math.columbia.edu/tag/03EX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.SheafOfModules.PresheafOfModules (tensorMap)
open TensorProduct

universe v u w z z₁ t

namespace DCAG

variable {C : Type u} [Category.{v} C]

variable {O : Cᵒᵖ ⥤ CommRingCat.{w}}

/-- The restriction map of the objectwise tensor product on pure tensors. -/
@[simp]
lemma tensorMap_tmul
    (G : PresheafOfModules.{z₁} (ringPresheaf O))
    (F : PresheafOfModules.{z} (ringPresheaf O))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : G.obj X) (y : F.obj X) :
    AlgebraicGeometry.SheafOfModules.PresheafOfModules.tensorMap G F f
        (x ⊗ₜ[(ringPresheaf O).obj X] y) =
      G.map f x ⊗ₜ[(ringPresheaf O).obj Y] F.map f y := rfl

/-- The objectwise tensor product of two independently sized presheaves of modules. -/
noncomputable def presheafTensorObj
    (G : PresheafOfModules.{z₁} (ringPresheaf O))
    (F : PresheafOfModules.{z} (ringPresheaf O)) :
    PresheafOfModules.{max z₁ z} (ringPresheaf O) where
  obj X := ModuleCat.of ((ringPresheaf O).obj X) (G.obj X ⊗[(ringPresheaf O).obj X] F.obj X)
  map f := ModuleCat.tensorRestrictMap ((ringPresheaf O).map f).hom
    (G.restrictₛₗ f) (F.restrictₛₗ f)
  map_id X := by
    refine ModuleCat.hom_ext (TensorProduct.ext ?_)
    ext x y
    exact (tensorMap_tmul ..).trans (congrArg₂
      (fun (a : G.obj X) (b : F.obj X) ↦ a ⊗ₜ[(ringPresheaf O).obj X] b)
      (ConcreteCategory.congr_hom (G.map_id X) x) (ConcreteCategory.congr_hom (F.map_id X) y))
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    ext x y
    change AlgebraicGeometry.SheafOfModules.PresheafOfModules.tensorMap G F (f ≫ g)
        (x ⊗ₜ[(ringPresheaf O).obj _] y) = _
    rw [tensorMap_tmul, G.map_comp_apply, F.map_comp_apply]
    change (G.map g (G.map f x) ⊗ₜ[(ringPresheaf O).obj _] F.map g (F.map f y)) =
      (G.map g (G.map f x) ⊗ₜ[(ringPresheaf O).obj _] F.map g (F.map f y))
    rfl

/-- The restriction maps of `presheafTensorObj G F` act factorwise on pure tensors. -/
@[simp]
lemma tensorObj_map_tmul
    (G : PresheafOfModules.{z₁} (ringPresheaf O))
    (F : PresheafOfModules.{z} (ringPresheaf O))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : G.obj X) (y : F.obj X) :
    (presheafTensorObj G F).map f (x ⊗ₜ[(ringPresheaf O).obj X] y) =
      G.map f x ⊗ₜ[(ringPresheaf O).obj Y] F.map f y := rfl

/-- Tensoring presheaves of modules on the right by `F`. -/
@[implicit_reducible]
noncomputable def presheafTensorRight (F : PresheafOfModules.{z} (ringPresheaf O)) :
    PresheafOfModules.{z₁} (ringPresheaf O) ⥤
      PresheafOfModules.{max z₁ z} (ringPresheaf O) where
  obj G := presheafTensorObj G F
  map {G H} φ :=
    { app := fun X ↦ ModuleCat.ofHom (TensorProduct.map (φ.app X).hom LinearMap.id)
      naturality := by
        intro X Y f
        apply ModuleCat.hom_ext
        apply TensorProduct.ext
        ext x y
        change ((AlgebraicGeometry.SheafOfModules.PresheafOfModules.tensorMap G F f ≫
          (ModuleCat.restrictScalars ((ringPresheaf O).map f).hom).map
            (ModuleCat.ofHom (TensorProduct.map (φ.app Y).hom LinearMap.id)))
              (x ⊗ₜ[(ringPresheaf O).obj X] y)) =
          ((ModuleCat.ofHom (TensorProduct.map (φ.app X).hom LinearMap.id) ≫
            AlgebraicGeometry.SheafOfModules.PresheafOfModules.tensorMap H F f)
                (x ⊗ₜ[(ringPresheaf O).obj X] y))
        change φ.app Y (G.map f x) ⊗ₜ[(ringPresheaf O).obj Y] F.map f y =
          H.map f (φ.app X x) ⊗ₜ[(ringPresheaf O).obj Y] F.map f y
        exact congrArg₂ (fun a b ↦ a ⊗ₜ[(ringPresheaf O).obj Y] b)
          (PresheafOfModules.naturality_apply φ f x) rfl }
  map_id G := by
    refine PresheafOfModules.hom_ext fun X ↦ ModuleCat.hom_ext (TensorProduct.ext ?_)
    ext x y
    rfl
  map_comp φ ψ := by
    refine PresheafOfModules.hom_ext fun X ↦ ModuleCat.hom_ext (TensorProduct.ext ?_)
    ext x y
    rfl

/-- `(presheafTensorRight F).map φ` applies `φ` to the first factor of a pure tensor. -/
@[simp]
lemma tensorRight_map_app_tmul
    (F : PresheafOfModules.{z} (ringPresheaf O))
    {G H : PresheafOfModules.{z₁} (ringPresheaf O)} (φ : G ⟶ H) (X : Cᵒᵖ)
    (x : G.obj X) (y : F.obj X) :
    ((presheafTensorRight F).map φ).app X (show (presheafTensorObj G F).obj X from
        x ⊗ₜ[(ringPresheaf O).obj X] y) =
      φ.app X x ⊗ₜ[(ringPresheaf O).obj X] y := rfl

/-- Tensoring on the left by `M`, applied to a morphism in the second variable. -/
noncomputable def tensorMapRight
    (M : PresheafOfModules.{z₁} (ringPresheaf O))
    {N N' : PresheafOfModules.{z} (ringPresheaf O)} (α : N ⟶ N') :
    presheafTensorObj M N ⟶ presheafTensorObj M N' where
  app X := ModuleCat.ofHom (TensorProduct.map LinearMap.id (α.app X).hom)
  naturality := by
    intro X Y f
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    ext x y
    change ((AlgebraicGeometry.SheafOfModules.PresheafOfModules.tensorMap M N f ≫
      (ModuleCat.restrictScalars ((ringPresheaf O).map f).hom).map
        (ModuleCat.ofHom (TensorProduct.map LinearMap.id (α.app Y).hom)))
          (x ⊗ₜ[(ringPresheaf O).obj X] y)) =
      ((ModuleCat.ofHom (TensorProduct.map LinearMap.id (α.app X).hom) ≫
        AlgebraicGeometry.SheafOfModules.PresheafOfModules.tensorMap M N' f)
            (x ⊗ₜ[(ringPresheaf O).obj X] y))
    change M.map f x ⊗ₜ[(ringPresheaf O).obj Y] α.app Y (N.map f y) =
      M.map f x ⊗ₜ[(ringPresheaf O).obj Y] N'.map f (α.app X y)
    exact congrArg₂ (fun a b ↦ a ⊗ₜ[(ringPresheaf O).obj Y] b) rfl
      (PresheafOfModules.naturality_apply α f y)

/-- `tensorMapRight M α` applies `α` to the second factor of a pure tensor. -/
@[simp]
lemma tensorMapRight_app_tmul
    (M : PresheafOfModules.{z₁} (ringPresheaf O))
    {N N' : PresheafOfModules.{z} (ringPresheaf O)} (α : N ⟶ N') (X : Cᵒᵖ)
    (x : M.obj X) (y : N.obj X) :
    (tensorMapRight M α).app X (show (presheafTensorObj M N).obj X from
        x ⊗ₜ[(ringPresheaf O).obj X] y) =
      x ⊗ₜ[(ringPresheaf O).obj X] α.app X y := rfl

section UniversalProperty

variable
  {M M' : PresheafOfModules.{z₁} (ringPresheaf O)}
  {N N' : PresheafOfModules.{z} (ringPresheaf O)}
  {P : PresheafOfModules.{max z₁ z} (ringPresheaf O)}

/-- The `(ringPresheaf O).obj X`-bilinear map on sections underlying a bilinear map of
presheaves of modules. -/
def BilinearMap.toLinearMap₂ (β : BilinearMap M N P) (X : Cᵒᵖ) :
    M.obj X →ₗ[(ringPresheaf O).obj X] N.obj X →ₗ[(ringPresheaf O).obj X] P.obj X where
  toFun x :=
    { toFun := fun y ↦ β.app X x y
      map_add' := fun y y' ↦ map_add (β.app X x) y y'
      map_smul' := fun r y ↦ β.map_smul_right X r x y }
  map_add' x x' := by ext y; exact β.map_add_left X x x' y
  map_smul' r x := by ext y; exact β.map_smul_left X r x y

/-- The morphism out of the objectwise tensor product determined by a bilinear map. -/
noncomputable def BilinearMap.toTensorHom (β : BilinearMap M N P) : presheafTensorObj M N ⟶ P where
  app X := ModuleCat.ofHom (TensorProduct.lift (β.toLinearMap₂ X))
  naturality := by
    intro X Y f
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    ext x y
    change ((AlgebraicGeometry.SheafOfModules.PresheafOfModules.tensorMap M N f ≫
      (ModuleCat.restrictScalars ((ringPresheaf O).map f).hom).map
        (ModuleCat.ofHom (TensorProduct.lift (β.toLinearMap₂ Y))))
          (x ⊗ₜ[(ringPresheaf O).obj X] y)) =
      ((ModuleCat.ofHom (TensorProduct.lift (β.toLinearMap₂ X)) ≫ P.map f)
        (x ⊗ₜ[(ringPresheaf O).obj X] y))
    change β.app Y (M.map f x) (N.map f y) = P.map f (β.app X x y)
    exact (β.naturality f x y).symm

/-- The morphism `β.toTensorHom` sends a pure tensor `x ⊗ₜ y` to `β.app X x y`. -/
@[simp]
lemma BilinearMap.toTensorHom_app_tmul (β : BilinearMap M N P) (X : Cᵒᵖ) (x : M.obj X)
    (y : N.obj X) :
    β.toTensorHom.app X (show (presheafTensorObj M N).obj X from
      x ⊗ₜ[(ringPresheaf O).obj X] y) = β.app X x y := rfl

/-- The sectionwise bilinear map underlying a morphism out of the objectwise tensor product. -/
noncomputable def tensorHomCurry (φ : presheafTensorObj M N ⟶ P) (X : Cᵒᵖ) :
    M.obj X →ₗ[(ringPresheaf O).obj X] N.obj X →ₗ[(ringPresheaf O).obj X] P.obj X :=
  TensorProduct.curry
    (show (M.obj X ⊗[(ringPresheaf O).obj X] N.obj X) →ₗ[(ringPresheaf O).obj X] P.obj X from
      ModuleCat.Hom.hom (φ.app X))

/-- `tensorHomCurry φ X x y` is `φ` applied to the pure tensor `x ⊗ₜ y`. -/
@[simp]
lemma tensorHomCurry_apply (φ : presheafTensorObj M N ⟶ P) (X : Cᵒᵖ) (x : M.obj X) (y : N.obj X) :
    tensorHomCurry φ X x y = φ.app X (x ⊗ₜ[(ringPresheaf O).obj X] y) := rfl

/-- The bilinear map determined by a morphism out of the objectwise tensor product. -/
noncomputable def BilinearMap.ofTensorHom (φ : presheafTensorObj M N ⟶ P) : BilinearMap M N P where
  app X :=
    AddMonoidHom.mk'
      (fun x ↦ AddMonoidHom.mk' (fun y ↦ tensorHomCurry φ X x y)
        (fun y y' ↦ map_add (tensorHomCurry φ X x) y y'))
      (fun x x' ↦ by
        ext y
        exact LinearMap.congr_fun (map_add (tensorHomCurry φ X) x x') y)
  map_smul_left X r x y := LinearMap.congr_fun (map_smul (tensorHomCurry φ X) r x) y
  map_smul_right X r x y := map_smul (tensorHomCurry φ X x) r y
  naturality {X Y} f x y :=
    (PresheafOfModules.naturality_apply φ f
      (show (presheafTensorObj M N).obj X from x ⊗ₜ[(ringPresheaf O).obj X] y)).symm

/-- The bilinear map `BilinearMap.ofTensorHom φ` is given on sections by `tensorHomCurry φ`. -/
@[simp]
lemma BilinearMap.ofTensorHom_app (φ : presheafTensorObj M N ⟶ P) (X : Cᵒᵖ) (x : M.obj X)
    (y : N.obj X) :
    (BilinearMap.ofTensorHom φ).app X x y = tensorHomCurry φ X x y := rfl

/-- Universal property of the objectwise tensor product of presheaves of modules. Morphisms out of
`presheafTensorObj M N` are the same thing as bilinear maps on sections. -/
@[simps]
noncomputable def tensorHomEquiv : (presheafTensorObj M N ⟶ P) ≃ BilinearMap M N P where
  toFun := BilinearMap.ofTensorHom
  invFun := BilinearMap.toTensorHom
  left_inv φ := by
    apply PresheafOfModules.hom_ext
    intro X
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    ext x y
    rfl
  right_inv β := by ext X x y; rfl

/-- Under the universal property, precomposition with `(presheafTensorRight N).map α` corresponds to
restriction of a bilinear map in the first variable. -/
lemma tensorHomEquiv_comp_tensorRight_map (α : M ⟶ M') (φ : presheafTensorObj M' N ⟶ P) :
    tensorHomEquiv ((presheafTensorRight N).map α ≫ φ) = (tensorHomEquiv φ).compLeft α := by
  ext X x y
  rfl

/-- Under the universal property, precomposition with `tensorMapRight` corresponds to
restriction of a bilinear map in the second variable. -/
lemma tensorHomEquiv_comp_tensorMapRight (α : N ⟶ N') (φ : presheafTensorObj M N' ⟶ P) :
    tensorHomEquiv (tensorMapRight M α ≫ φ) = (tensorHomEquiv φ).compRight α := by
  ext X x y
  rfl

end UniversalProperty

/-- If `f` corresponds to a bijection `g` under equivalences of source and target, it is
bijective. -/
private theorem bijective_of_equiv_comp {A B C D : Type*} (e₁ : A ≃ C) (e₂ : B ≃ D)
    (f : B → A) (g : D → C) (h : ∀ x, e₁ (f x) = g (e₂ x)) (hg : Function.Bijective g) :
    Function.Bijective f := by
  have : f = e₁.symm ∘ g ∘ e₂ := funext fun x ↦ by simp [← h]
  rw [this]
  exact e₁.symm.bijective.comp (hg.comp e₂.bijective)

/-- Sheafification inverts `u` if precomposition with `u` is bijective into the underlying
presheaf of modules of every sheaf of modules. -/
private lemma isIso_sheafification_map_of_bijective_precomp {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} (α₀ : ringPresheaf O ⟶ R.obj)
    [Presheaf.IsLocallyInjective J α₀] [Presheaf.IsLocallySurjective J α₀]
    [J.WEqualsLocallyBijective AddCommGrpCat.{t}] [HasWeakSheafify J AddCommGrpCat.{t}]
    {P Q : PresheafOfModules.{t} (ringPresheaf O)} (u : P ⟶ Q)
    (h : ∀ F : _root_.SheafOfModules.{t} R, Function.Bijective (fun
      (φ : Q ⟶ ((_root_.SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars α₀).obj F)) ↦
        u ≫ φ)) :
    IsIso ((PresheafOfModules.sheafification (R := R) α₀).map u) := by
  refine isIso_of_coyoneda_map_bijective _ fun F ↦ ?_
  exact bijective_of_equiv_comp _ _ _ _
    ((PresheafOfModules.sheafificationAdjunction (R := R) α₀).homEquiv_naturality_left u) (h F)

section Comparison

variable {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  (α₀ : ringPresheaf O ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α₀] [Presheaf.IsLocallySurjective J α₀]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max z₁ z}]
  [HasWeakSheafify J AddCommGrpCat.{max z₁ z}]

variable {M M' : PresheafOfModules.{z₁} (ringPresheaf O)}
  {N N' : PresheafOfModules.{z} (ringPresheaf O)}

omit [J.WEqualsLocallyBijective AddCommGrpCat.{max z₁ z}]
  [HasWeakSheafify J AddCommGrpCat.{max z₁ z}] in
/-- Let `α` be locally bijective. The composition with `α ⊗ N` is a bijection on the morphisms to a
presheaf of modules that is a sheaf. -/
lemma bijective_precomp_tensorRight_map (α : M ⟶ M')
    [Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf _).map α)]
    [Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf _).map α)]
    {P : PresheafOfModules.{max z₁ z} (ringPresheaf O)}
    (hP : Presheaf.IsSheaf J P.presheaf) :
    Function.Bijective
      (fun (φ : presheafTensorObj M' N ⟶ P) ↦ (presheafTensorRight N).map α ≫ φ) := by
  exact bijective_of_equiv_comp tensorHomEquiv tensorHomEquiv _ _
    (tensorHomEquiv_comp_tensorRight_map α) (BilinearMap.compLeftEquiv (N := N) hP α).bijective

omit [J.WEqualsLocallyBijective AddCommGrpCat.{max z₁ z}]
  [HasWeakSheafify J AddCommGrpCat.{max z₁ z}] in
/-- Precomposition with `tensorMapRight M α`, for `α` locally bijective, is a bijection on
morphisms from the objectwise tensor product into a presheaf of modules whose underlying
presheaf is a sheaf. -/
lemma bijective_precomp_tensorMapRight (α : N ⟶ N')
    [Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf _).map α)]
    [Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf _).map α)]
    {P : PresheafOfModules.{max z₁ z} (ringPresheaf O)}
    (hP : Presheaf.IsSheaf J P.presheaf) :
    Function.Bijective (fun (φ : presheafTensorObj M N' ⟶ P) ↦ tensorMapRight M α ≫ φ) := by
  exact bijective_of_equiv_comp tensorHomEquiv tensorHomEquiv _ _
    (tensorHomEquiv_comp_tensorMapRight α) (BilinearMap.compRightEquiv (M := M) hP α).bijective

/-! ### One universe of modules -/

omit [Presheaf.IsLocallyInjective J α₀] [Presheaf.IsLocallySurjective J α₀]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max z₁ z}]
  [HasWeakSheafify J AddCommGrpCat.{max z₁ z}] in
/-- The underlying presheaf of the value of the right adjoint of sheafification is a sheaf. -/
lemma isSheaf_forget_restrictScalars (F : _root_.SheafOfModules.{t} R) :
    Presheaf.IsSheaf J
      (((_root_.SheafOfModules.forget R ⋙
        PresheafOfModules.restrictScalars α₀).obj F).presheaf) :=
  F.isSheaf

section SingleUniverse

variable [J.WEqualsLocallyBijective AddCommGrpCat.{t}] [HasWeakSheafify J AddCommGrpCat.{t}]

omit [J.WEqualsLocallyBijective AddCommGrpCat.{max z₁ z}]
  [HasWeakSheafify J AddCommGrpCat.{max z₁ z}] in
/-- A morphism of presheaves of modules whose sheafification is an isomorphism is a
`J.W`-equivalence of the underlying presheaves of abelian groups. -/
lemma W_toPresheaf_map_of_isIso {P Q : PresheafOfModules.{t} (ringPresheaf O)}
    (u : P ⟶ Q) (h : IsIso ((PresheafOfModules.sheafification (R := R) α₀).map u)) :
    J.W ((PresheafOfModules.toPresheaf _).map u) := by
  rw [J.W_iff]
  exact inferInstanceAs
    (IsIso ((_root_.SheafOfModules.toSheaf R).map
      ((PresheafOfModules.sheafification (R := R) α₀).map u)))

end SingleUniverse

/-! ### Tensor products of presheaves of modules -/

section TensorSheafification

/-- The sheafification of `α ⊗ N` is an isomorphism for a locally bijective `α`. -/
lemma isIso_sheafification_map_tensorRight_map (α : M ⟶ M')
    [Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf _).map α)]
    [Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf _).map α)] :
    IsIso ((PresheafOfModules.sheafification (R := R) α₀).map
      ((presheafTensorRight N).map α)) := by
  exact isIso_sheafification_map_of_bijective_precomp α₀ _
    fun F ↦ bijective_precomp_tensorRight_map α (isSheaf_forget_restrictScalars α₀ F)

/-- The sheafification of `M ⊗ β` is an isomorphism for a locally bijective `β`. -/
lemma isIso_sheafification_map_tensorMapRight (α : N ⟶ N')
    [Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf _).map α)]
    [Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf _).map α)] :
    IsIso ((PresheafOfModules.sheafification (R := R) α₀).map (tensorMapRight M α)) := by
  exact isIso_sheafification_map_of_bijective_precomp α₀ _
    fun F ↦ bijective_precomp_tensorMapRight α (isSheaf_forget_restrictScalars α₀ F)

include α₀ in
variable (N) in
/-- Tensoring preserves local injectivity in the first variable: if `α` is locally bijective then so
is `(presheafTensorRight N).map α`. -/
lemma isLocallyInjective_tensorRight_map (α : M ⟶ M')
    [Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf _).map α)]
    [Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf _).map α)] :
    Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf _).map ((presheafTensorRight N).map α)) :=
  (W_toPresheaf_map_of_isIso α₀ _
    (isIso_sheafification_map_tensorRight_map α₀ α)).isLocallyInjective

end TensorSheafification

end Comparison

variable {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- The underlying sheaf of rings of a sheaf of commutative rings. -/
abbrev commRingSheafToRingSheaf (O : Sheaf J CommRingCat.{w}) : Sheaf J RingCat.{w} :=
  (sheafCompose J (forget₂ CommRingCat RingCat)).obj O

namespace SheafOfModules

section FlatFactor

variable {O : Sheaf J CommRingCat.{w}} [HasSheafify J AddCommGrpCat.{z}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{z}]

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- Tensoring a short exact sequence of sheaves of modules by a flat sheaf of modules gives a short
exact sequence. -/
theorem sheafTensorRight_shortExact_of_flat_factor
    (S : ShortComplex (_root_.SheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O)))
    (G : _root_.SheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O))
    (hS : S.ShortExact) (hflat : AlgebraicGeometry.SheafOfModules.IsFlat G) :
    ∃ h : ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, z, z} O).flip.obj G).map S.f ≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, z, z} O).flip.obj G).map S.g = 0,
      (ShortComplex.mk
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, z, z} O).flip.obj G).map S.f)
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, z, z} O).flip.obj G).map S.g)
        h).ShortExact := by
  have : PreservesFiniteLimits
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, z, z} O).flip.obj G) := hflat.1
  have : PreservesFiniteColimits
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, z, z} O).flip.obj G) := hflat.2
  let : ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, z, z} O).flip.obj G).Additive :=
    (additiveFunctor_iff _).1 (rightExactFunctor_le_additiveFunctor _ _ _
      ((rightExactFunctor_iff _).2 hflat.2))
  exact ⟨(S.map ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, z, z} O).flip.obj G)).zero,
    hS.map_of_exact ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, z, z} O).flip.obj G)⟩

end FlatFactor

end SheafOfModules

end DCAG
