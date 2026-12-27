/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.LinearAlgebra.ExteriorPower.TensorSymmetricPower
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.AlgebraBundleStalk
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorPowerPresheafModel
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SymmetricPowerPresheafModel

/-!
# Exterior powers of the twist by an invertible sheaf

Let `O` be a sheaf of commutative rings on a site, `F` a sheaf of `O`-modules and `L` an
`O`-module which is locally free of rank one. Then `⋀ⁿ(F ⊗ L) ≅ ⋀ⁿ F ⊗ Symⁿ L`. For an invertible
`L`, AxiomMath's `Stacks.SheafOfModules.symmetricPowerIsoTensorPowerOfIsInvertible` identifies
`Symⁿ L` with the `n`-th tensor power of `L`.

## Main definitions

* `PresheafOfModules.extPowTensorHom`: the morphism `⋀ⁿ(F ⊗ G) ⟶ ⋀ⁿ F ⊗ Symⁿ G` of presheaves of
  modules, given on sections by `exteriorPower.tensorToTensorSymmetricPower`.

## Main results

* `PresheafOfModules.isIso_sheafification_map_of_isLocallyInjective_of_isLocallySurjective`:
  sheafification sends locally bijective morphisms of presheaves of modules to isomorphisms.
* `SheafOfModules.nonempty_exteriorPower_sheafTensor_iso`: the isomorphism
  `⋀ⁿ(F ⊗ L) ≅ ⋀ⁿ F ⊗ Symⁿ L`.
-/

@[expose] public section

open CategoryTheory Opposite CategoryTheory.Sheaf

open scoped TensorProduct

universe v u w

noncomputable section

namespace PresheafOfModules

section Sectionwise

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  (F G : PresheafOfModules.{w} (O ⋙ forget₂ CommRingCat RingCat)) (n : ℕ)

/-- The sections of `F ⊗ G` over `X` are the tensor product of the sections. -/
def tensorObjSections (X : Cᵒᵖ) :
    (tensorObj F G).obj X ≃ₗ[(O ⋙ forget₂ _ RingCat).obj X]
      F.obj X ⊗[(O ⋙ forget₂ _ RingCat).obj X] G.obj X :=
  LinearEquiv.refl _ _

variable {F G} in
/-- An isomorphism `A ⊗ B ≅ (F ⊗ G)(X)` from isomorphisms `A ≅ F(X)` and `B ≅ G(X)`. -/
def tensorObjSectionsCongr {X : Cᵒᵖ} {A B : Type w} [AddCommGroup A]
    [Module ((O ⋙ forget₂ _ RingCat).obj X) A] [AddCommGroup B]
    [Module ((O ⋙ forget₂ _ RingCat).obj X) B]
    (a : A ≃ₗ[(O ⋙ forget₂ _ RingCat).obj X] F.obj X)
    (b : B ≃ₗ[(O ⋙ forget₂ _ RingCat).obj X] G.obj X) :
    A ⊗[(O ⋙ forget₂ _ RingCat).obj X] B ≃ₗ[(O ⋙ forget₂ _ RingCat).obj X]
      (tensorObj F G).obj X :=
  TensorProduct.congr a b ≪≫ₗ (tensorObjSections F G X).symm

/-- The identification of `⋀ⁿ(F(X)) ⊗ Symⁿ(G(X))` with the sections of `⋀ⁿ F ⊗ Symⁿ G` over
`X`. -/
def extPowTensorSymPowSections (X : Cᵒᵖ) :
    ⋀[(O ⋙ forget₂ _ RingCat).obj X]^n (F.obj X) ⊗[(O ⋙ forget₂ _ RingCat).obj X]
        SymPow.symmetricPower n ((O ⋙ forget₂ _ RingCat).obj X) (G.obj X)
      ≃ₗ[(O ⋙ forget₂ _ RingCat).obj X] (tensorObj (extPow n F) (symPow n G)).obj X :=
  tensorObjSectionsCongr (extPowSections n F X).symm (symPowSections n G X).symm

/-- `exteriorPower.tensorToTensorSymmetricPower` on the sections of `⋀ⁿ(F ⊗ G)` over `X`. -/
def extPowTensorApp (X : Cᵒᵖ) :
    (extPow n (tensorObj F G)).obj X →ₗ[(O ⋙ forget₂ _ RingCat).obj X]
      (tensorObj (extPow n F) (symPow n G)).obj X :=
  (extPowTensorSymPowSections F G n X).toLinearMap ∘ₗ
    exteriorPower.tensorToTensorSymmetricPower ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)
        (G.obj X) n ∘ₗ
      exteriorPower.map n (tensorObjSections F G X).toLinearMap ∘ₗ
        (extPowSections n (tensorObj F G) X).toLinearMap

variable {F G} in
private theorem restrictₛₗ_tensorObjSectionsCongr_tmul {X Y : Cᵒᵖ} (f : X ⟶ Y) {A B A' B' : Type w}
    [AddCommGroup A] [Module ((O ⋙ forget₂ _ RingCat).obj X) A] [AddCommGroup B]
    [Module ((O ⋙ forget₂ _ RingCat).obj X) B] [AddCommGroup A']
    [Module ((O ⋙ forget₂ _ RingCat).obj Y) A'] [AddCommGroup B']
    [Module ((O ⋙ forget₂ _ RingCat).obj Y) B']
    (a : A ≃ₗ[(O ⋙ forget₂ _ RingCat).obj X] F.obj X)
    (b : B ≃ₗ[(O ⋙ forget₂ _ RingCat).obj X] G.obj X)
    (a' : A' ≃ₗ[(O ⋙ forget₂ _ RingCat).obj Y] F.obj Y)
    (b' : B' ≃ₗ[(O ⋙ forget₂ _ RingCat).obj Y] G.obj Y) (x : A) (y : B) (x' : A') (y' : B')
    (hx : F.restrictₛₗ f (a x) = a' x') (hy : G.restrictₛₗ f (b y) = b' y') :
    (tensorObj F G).restrictₛₗ f (tensorObjSectionsCongr a b (x ⊗ₜ y)) =
      tensorObjSectionsCongr a' b' (x' ⊗ₜ y') :=
  (tensorObj_restrictₛₗ_tmul f (a x) (b y)).trans (congrArg₂ (fun s t ↦ s ⊗ₜ t) hx hy)

/-- The maps `extPowTensorApp`, from `⋀ⁿ(F ⊗ G)` to `⋀ⁿ F ⊗ Symⁿ G` over the objects of `C`, commute
with the restriction maps. -/
theorem extPowTensorApp_restrictₛₗ {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (z : (extPow n (tensorObj F G)).obj X) :
    extPowTensorApp F G n Y ((extPow n (tensorObj F G)).restrictₛₗ f z) =
      (tensorObj (extPow n F) (symPow n G)).restrictₛₗ f (extPowTensorApp F G n X z) := by
  have h := exteriorPower.map_tensorToTensorSymmetricPower_powMapₛₗ (F.restrictₛₗ f)
    (G.restrictₛₗ f) (tensorObjSections F G X) (tensorObjSections F G Y).toLinearMap
    ((tensorObj F G).restrictₛₗ f) (tensorObj_restrictₛₗ_tmul f) n
    (extPowTensorSymPowSections F G n X).toLinearMap
    (extPowTensorSymPowSections F G n Y).toLinearMap
    ((tensorObj (extPow n F) (symPow n G)).restrictₛₗ f)
    (fun x y ↦ restrictₛₗ_tensorObjSectionsCongr_tmul f _ _ _ _ x y _ _ rfl rfl)
    (extPowSections n (tensorObj F G) X z)
  exact h

/-- The morphism of presheaves of modules `⋀ⁿ(F ⊗ G) ⟶ ⋀ⁿ F ⊗ Symⁿ G` which sends
`(x₁ ⊗ y₁) ∧ ⋯ ∧ (xₙ ⊗ yₙ)` to `(x₁ ∧ ⋯ ∧ xₙ) ⊗ y₁⋯yₙ`. -/
def extPowTensorHom : extPow n (tensorObj F G) ⟶ tensorObj (extPow n F) (symPow n G) where
  app X := ModuleCat.ofHom (extPowTensorApp F G n X)
  naturality f := ModuleCat.hom_ext (LinearMap.ext fun z ↦
    extPowTensorApp_restrictₛₗ F G n f z)

/-- Over an object where the sections of `G` are free of rank one, `extPowTensorHom` is
bijective. -/
theorem bijective_extPowTensorHom_app (X : Cᵒᵖ)
    (e : (O ⋙ forget₂ _ RingCat).obj X ≃ₗ[(O ⋙ forget₂ _ RingCat).obj X] G.obj X) :
    Function.Bijective (Hom.app (extPowTensorHom F G n) X) := by
  have h : Function.Bijective (extPowTensorApp F G n X) :=
    (extPowTensorSymPowSections F G n X).bijective.comp
      ((exteriorPower.bijective_tensorToTensorSymmetricPower e n).comp
        ((exteriorPower.mapEquiv (tensorObjSections F G X) n).bijective.comp
          (extPowSections n (tensorObj F G) X).bijective))
  exact h

end Sectionwise

section Local

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {R : Cᵒᵖ ⥤ RingCat.{w}}
  {P Q : PresheafOfModules.{w} R} (f : P ⟶ Q)

/-- A morphism of presheaves of modules which is bijective on the objects of a covering of each
object is locally bijective. -/
theorem isLocallyBijective_of_bijective_app
    (h : ∀ X : C, ∃ T ∈ J X, ∀ ⦃Y : C⦄ (g : Y ⟶ X), T g → Function.Bijective (Hom.app f (op Y))) :
    PresheafOfModules.IsLocallyInjective J f ∧ PresheafOfModules.IsLocallySurjective J f := by
  refine ⟨⟨fun {X} x y hxy ↦ ?_⟩, ⟨fun {X} s ↦ ?_⟩⟩
  · obtain ⟨T, hT, h⟩ := h X.unop
    refine J.superset_covering (fun Y g hg ↦ (h g hg).1 ?_) hT
    exact (naturality_apply f g.op x).trans
      ((congrArg (Q.map g.op) hxy).trans (naturality_apply f g.op y).symm)
  · obtain ⟨T, hT, h⟩ := h X
    refine J.superset_covering (fun Y g hg ↦ (h g hg).2 _) hT

end Local

section Sheafification

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- Sheafification sends a locally bijective morphism of presheaves of modules to an
isomorphism. -/
theorem isIso_sheafification_map_of_isLocallyInjective_of_isLocallySurjective
    {P Q : PresheafOfModules.{w} R.obj} (f : P ⟶ Q) (h₁ : PresheafOfModules.IsLocallyInjective J f)
    (h₂ : PresheafOfModules.IsLocallySurjective J f) :
    IsIso ((PresheafOfModules.sheafification (𝟙 R.obj)).map f) := by
  have h : J.W ((PresheafOfModules.toPresheaf _).map f) :=
    (J.W_iff_isLocallyBijective _).2 ⟨h₁, h₂⟩
  rw [J.W_iff] at h
  have : IsIso ((SheafOfModules.toSheaf R).map
      ((PresheafOfModules.sheafification (R := R) (𝟙 R.obj)).map f)) := h
  exact isIso_of_reflects_iso _ (SheafOfModules.toSheaf R)

end Sheafification

end PresheafOfModules

namespace SheafOfModules

open PresheafOfModules Stacks.SheafOfModules.Tensor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] {O : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {F L : SheafOfModules.{w} (toRingCat J O)}

/-- `⋀ⁿ F` is the sheafification of the sectionwise powers. -/
theorem nonempty_sheafification_extPow_iso (P : PresheafOfModules.{w} (toRingCat J O).obj)
    (A : TensorExteriorSymmetricAlgebras J F) (e : F ≅ sheafifyModulePresheaf J P) (n : ℕ) :
    Nonempty ((PresheafOfModules.sheafification (𝟙 (toRingCat J O).obj)).obj (extPow n P) ≅
      A.exteriorPower n) :=
  ⟨presheafModelExteriorPowerIso J P A e n⟩

/-- `Symⁿ F` is the sheafification of the sectionwise powers. -/
theorem nonempty_sheafification_symPow_iso (P : PresheafOfModules.{w} (toRingCat J O).obj)
    (A : TensorExteriorSymmetricAlgebras J F) (e : F ≅ sheafifyModulePresheaf J P) (n : ℕ) :
    Nonempty ((PresheafOfModules.sheafification (𝟙 (toRingCat J O).obj)).obj (symPow n P) ≅
      A.symmetricPower n) :=
  ⟨presheafModelSymmetricPowerIso J P A e n⟩

/-- The sheafification of `P ⊗ Q` is `M ⊗ N` if those of `P` and `Q` are `M` and `N`. -/
theorem nonempty_sheafification_tensorObj_iso (P Q : PresheafOfModules.{w} (toRingCat J O).obj)
    {M N : SheafOfModules.{w} (toRingCat J O)}
    (e : (PresheafOfModules.sheafification (𝟙 (toRingCat J O).obj)).obj P ≅ M)
    (e' : (PresheafOfModules.sheafification (𝟙 (toRingCat J O).obj)).obj Q ≅ N) :
    Nonempty ((PresheafOfModules.sheafification (𝟙 (toRingCat J O).obj)).obj
      (tensorObj (O := O.obj) P Q) ≅ ((sheafTensor O).obj M).obj N) :=
  ⟨((sheafificationTensorIso J (𝟙 O.obj)).app (P, Q)).symm ≪≫ ((sheafTensor O).mapIso e).app _ ≪≫
    ((sheafTensor O).obj M).mapIso e'⟩

/-- **Exterior powers of a twist.** If the sections of `L` are free of rank one on a covering of
each object, then `⋀ⁿ(F ⊗ L) ≅ ⋀ⁿ F ⊗ Symⁿ L`. -/
theorem nonempty_exteriorPower_sheafTensor_iso
    (hL : ∀ X : C, ∃ T ∈ J X, ∀ ⦃Y : C⦄ (g : Y ⟶ X), T g →
      Nonempty ((toRingCat J O).obj.obj (op Y) ≃ₗ[(toRingCat J O).obj.obj (op Y)] L.val.obj (op Y)))
    (A : TensorExteriorSymmetricAlgebras J F) (B : TensorExteriorSymmetricAlgebras J L)
    (D : TensorExteriorSymmetricAlgebras J (((sheafTensor O).obj F).obj L)) (n : ℕ) :
    Nonempty (D.exteriorPower n ≅
      ((sheafTensor O).obj (A.exteriorPower n)).obj (B.symmetricPower n)) := by
  have hf := isLocallyBijective_of_bijective_app J
    (extPowTensorHom (O := O.obj) F.val L.val n) fun X ↦ by
      obtain ⟨T, hT, h⟩ := hL X
      exact ⟨T, hT, fun Y g hg ↦
        bijective_extPowTensorHom_app (O := O.obj) F.val L.val n (op Y) (h g hg).some⟩
  have := PresheafOfModules.isIso_sheafification_map_of_isLocallyInjective_of_isLocallySurjective
    (R := toRingCat J O) _ hf.1 hf.2
  have hval (M : SheafOfModules.{w} (toRingCat J O)) :
      Nonempty (M ≅ sheafifyModulePresheaf J M.val) :=
    ⟨(asIso ((PresheafOfModules.sheafificationAdjunction
      (𝟙 (toRingCat J O).obj)).counit.app M)).symm⟩
  obtain ⟨e₁⟩ := nonempty_sheafification_extPow_iso (tensorObj (O := O.obj) F.val L.val) D
    (eqToIso (sheafTensor_obj_obj O F L)) n
  obtain ⟨e₂⟩ := nonempty_sheafification_extPow_iso F.val A (hval F).some n
  obtain ⟨e₃⟩ := nonempty_sheafification_symPow_iso L.val B (hval L).some n
  obtain ⟨e₄⟩ := nonempty_sheafification_tensorObj_iso (extPow (O := O.obj) n F.val)
    (symPow (O := O.obj) n L.val) e₂ e₃
  exact ⟨e₁.symm ≪≫ asIso ((PresheafOfModules.sheafification (𝟙 (toRingCat J O).obj)).map
    (extPowTensorHom (O := O.obj) F.val L.val n)) ≪≫ e₄⟩

end SheafOfModules

end
