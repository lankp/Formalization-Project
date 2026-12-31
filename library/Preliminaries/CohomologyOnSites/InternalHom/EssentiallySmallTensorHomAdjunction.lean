/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/EssentiallySmallTensorHomAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.TotalComplexDescent
public import Preliminaries.CohomologyOnSites.InternalHom.EssentiallySmallInternalHom
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomTensorCurrying
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf
public import Preliminaries.ModulesOnSites.Presheaf.TensorHomAdjunction

/-!
# Tensor-Hom adjunction for modules on an essentially small ringed site

Let `X` be a ringed site whose structure sheaf and modules lie in the universe `w` and whose
category is essentially `w`-small. For a sheaf of `O`-modules `L` the functor `- ⊗ L` is left
adjoint to the internal Hom `internalHomSheafSmall X L -`, whose sections lie in `w`:
`Hom(Z ⊗ L, K) = Hom(Z, Hom(L, K))`.

## Main definitions

* `AlgebraicGeometry.RingedSite.internalHomSheafSmallTensorHomEquiv`: the bijection
  `Hom(Z ⊗ L, K) ≃ Hom(Z, Hom(L, K))` for the tensor product of presheaves.
* `AlgebraicGeometry.RingedSite.internalHomSheafSmallAdjunction`: the adjunction.
* `AlgebraicGeometry.RingedSite.internalHomSheafSmallBifunctor`: the internal Hom as a bifunctor.

## Main results

* `AlgebraicGeometry.RingedSite.internalHomSheafSmallAdjunction_counit_app_val_app`: the counit is
  the evaluation.
* `AlgebraicGeometry.RingedSite.internalHomSheafSmallAdjunction_homEquiv_app`: the bijection of the
  adjunction on sections.

## References

* [Stacks Project, Tag 03EO](https://stacks.math.columbia.edu/tag/03EO)
* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite MonoidalCategory
open DCAG (ringPresheaf)
open DCAG.PresheafOfModules.InternalHom
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

universe u v w

namespace DCAG.PresheafOfModules.InternalHom

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{w})

/-- The transpose of `b ≫ h` on sections is the transpose of `b` followed by `h`. -/
theorem curryGlobalMap_comp (F G H H' : _root_.PresheafOfModules.{w} (ringPresheaf O))
    (b : F ⊗ G ⟶ H) (h : H ⟶ H') (U : C) (x : F.obj (op U)) :
    curryGlobalMap O F G H' (b ≫ h) U x =
      curryGlobalMap O F G H b U x ≫ (restrFun O U).map h :=
  rfl

end DCAG.PresheafOfModules.InternalHom

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, v, w}) [EssentiallySmall.{w} X.C]

section Currying

variable (Z L K : SheafOfModules.{w} (ringSheaf X.O))

/-- The sections of `internalHomSheafSmall X L K` over `U` are the morphisms `L|_U ⟶ K|_U`. -/
def internalHomSheafSmallSectionEquiv (U : X.C) :
    (valOf X (internalHomSheafSmall X L K)).obj (op U) ≃ₗ[X.O.obj.obj (op U)]
      (internalHom X.O.obj (valOf X L) (valOf X K)).obj (op U) :=
  have : Small.{w} ((internalHom X.O.obj (valOf X L) (valOf X K)).obj (op U)) :=
    small_internalHomSheaf_obj X L K (op U)
  Shrink.linearEquiv.{w} (X.O.obj.obj (op U))
    ((internalHom X.O.obj (valOf X L) (valOf X K)).obj (op U))

/-- The bijection `internalHomSheafSmallSectionEquiv` commutes with restriction. -/
theorem internalHomSheafSmallSectionEquiv_restrict {U U' : X.C} (k : U' ⟶ U)
    (s : (valOf X (internalHomSheafSmall X L K)).obj (op U)) :
    internalHomSheafSmallSectionEquiv X L K U'
        ((valOf X (internalHomSheafSmall X L K)).restrictₛₗ k.op s) =
      homRestr X.O.obj (valOf X L) (valOf X K) k (internalHomSheafSmallSectionEquiv X L K U s) := by
  have := small_internalHomSheaf_obj X L K
  exact DCAG.shrinkPresheaf_map_apply.{w, max u v} (internalHomSheaf X L K).val.presheaf k.op s

/-- For `b : Z ⊗ L ⟶ K` and an object `U` the map that sends a section `x` of `Z` over `U` to the
morphism `y ↦ b(x ⊗ y)` from `L|_U` to `K|_U`. -/
def internalHomSheafSmallCurryApp (b : valOf X Z ⊗ valOf X L ⟶ valOf X K) (U : X.C) :
    (valOf X Z).obj (op U) →ₗ[X.O.obj.obj (op U)]
      (valOf X (internalHomSheafSmall X L K)).obj (op U) :=
  (internalHomSheafSmallSectionEquiv X L K U).symm.toLinearMap ∘ₗ
    curryGlobalMap X.O.obj (valOf X Z) (valOf X L) (valOf X K) b U

/-- The map `internalHomSheafSmallCurryApp` commutes with restriction. -/
theorem internalHomSheafSmallCurryApp_restrict (b : valOf X Z ⊗ valOf X L ⟶ valOf X K) {U U' : X.C}
    (k : U' ⟶ U) (x : (valOf X Z).obj (op U)) :
    internalHomSheafSmallCurryApp X Z L K b U' ((valOf X Z).restrictₛₗ k.op x) =
      (valOf X (internalHomSheafSmall X L K)).restrictₛₗ k.op
        (internalHomSheafSmallCurryApp X Z L K b U x) := by
  apply (internalHomSheafSmallSectionEquiv X L K U').injective
  rw [internalHomSheafSmallSectionEquiv_restrict]
  simp only [internalHomSheafSmallCurryApp, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, LinearEquiv.apply_symm_apply]
  exact curryGlobalMap_restrict X.O.obj (valOf X Z) (valOf X L) (valOf X K) b k x

/-- The morphism `Z ⟶ Hom(L, K)` that corresponds to a morphism of presheaves of modules
`Z ⊗ L ⟶ K`. -/
def internalHomSheafSmallCurry (b : valOf X Z ⊗ valOf X L ⟶ valOf X K) :
    Z ⟶ internalHomSheafSmall X L K :=
  ⟨PresheafOfModules.Hom.mk
    (fun U ↦ ofGlobalHom X.O.obj (valOf X Z) (valOf X (internalHomSheafSmall X L K)) U
      (internalHomSheafSmallCurryApp X Z L K b U.unop))
    (fun {U V} f ↦ by
      ext x
      exact internalHomSheafSmallCurryApp_restrict X Z L K b f.unop x)⟩

/-- A morphism into the internal Hom on the sections over `W`, as a linear map. -/
def internalHomSheafSmallApplyLinear (a : Z ⟶ internalHomSheafSmall X L K) (W : X.C) :
    (valOf X Z).obj (op W) →ₗ[X.O.obj.obj (op W)]
      (valOf X (internalHomSheafSmall X L K)).obj (op W) :=
  (a.val.app (op W)).hom

/-- For `a : Z ⟶ Hom(L, K)` and an object `W` the map `x ⊗ y ↦ a(x)(y)` on the sections over `W`. -/
def internalHomSheafSmallUncurryApp (a : Z ⟶ internalHomSheafSmall X L K) (W : X.C) :
    TensorProduct (X.O.obj.obj (op W)) ((valOf X Z).obj (op W)) ((valOf X L).obj (op W))
      →ₗ[X.O.obj.obj (op W)] (valOf X K).obj (op W) :=
  TensorProduct.lift ((evalAtIdLinear X.O.obj (valOf X L) (valOf X K) W).comp
    ((internalHomSheafSmallSectionEquiv X L K W).toLinearMap.comp
      (internalHomSheafSmallApplyLinear X Z L K a W)))

/-- The value of `internalHomSheafSmallUncurryApp` at `x ⊗ y`. -/
theorem internalHomSheafSmallUncurryApp_tmul (a : Z ⟶ internalHomSheafSmall X L K) (W : X.C)
    (x : (valOf X Z).obj (op W)) (y : (valOf X L).obj (op W)) :
    internalHomSheafSmallUncurryApp X Z L K a W (x ⊗ₜ y) =
      sectionOfRestr X.O.obj (valOf X K) W (𝟙 W)
        (((internalHomSheafSmallSectionEquiv X L K W
          (internalHomSheafSmallApplyLinear X Z L K a W x)).app (op (Over.mk (𝟙 W)))).hom
          (restrSection X.O.obj (valOf X L) W (𝟙 W) y)) := rfl

/-- The map `internalHomSheafSmallApplyLinear` commutes with restriction. -/
theorem internalHomSheafSmallApplyLinear_restrict (a : Z ⟶ internalHomSheafSmall X L K)
    {S S' : X.C} (k : S' ⟶ S) (x : (valOf X Z).obj (op S)) :
    internalHomSheafSmallSectionEquiv X L K S'
        (internalHomSheafSmallApplyLinear X Z L K a S' ((valOf X Z).restrictₛₗ k.op x)) =
      homRestr X.O.obj (valOf X L) (valOf X K) k
        (internalHomSheafSmallSectionEquiv X L K S
          (internalHomSheafSmallApplyLinear X Z L K a S x)) :=
  (congrArg (internalHomSheafSmallSectionEquiv X L K S')
    (PresheafOfModules.naturality_apply a.val k.op x)).trans
    (internalHomSheafSmallSectionEquiv_restrict X L K k _)

/-- The value of `internalHomSheafSmallUncurryApp` at `x|_{S'} ⊗ y`, in terms of the morphism
`a(x) : L|_S ⟶ K|_S`. -/
private theorem internalHomSheafSmallUncurryApp_restrict_tmul (a : Z ⟶ internalHomSheafSmall X L K)
    {S S' : X.C} (k : S' ⟶ S) (x : (valOf X Z).obj (op S)) (y : (valOf X L).obj (op S')) :
    internalHomSheafSmallUncurryApp X Z L K a S' ((valOf X Z).restrictₛₗ k.op x ⊗ₜ y) =
      sectionOfRestr X.O.obj (valOf X K) S k
        (((internalHomSheafSmallSectionEquiv X L K S
          (internalHomSheafSmallApplyLinear X Z L K a S x)).app (op (Over.mk k))).hom
            (restrSection X.O.obj (valOf X L) S k y)) := by
  have hb := internalHomSheafSmallApplyLinear_restrict X Z L K a k x
  have hr := homRestr_section X.O.obj (valOf X L) (valOf X K) k
    (internalHomSheafSmallSectionEquiv X L K S (internalHomSheafSmallApplyLinear X Z L K a S x))
    (𝟙 S') y
  rw [Category.id_comp] at hr
  rw [internalHomSheafSmallUncurryApp_tmul, hb]
  exact hr

/-- The map `internalHomSheafSmallUncurryApp` commutes with restriction. -/
theorem internalHomSheafSmallUncurryApp_restrict (a : Z ⟶ internalHomSheafSmall X L K) {S S' : X.C}
    (k : S' ⟶ S) (x : (valOf X Z).obj (op S)) (y : (valOf X L).obj (op S)) :
    internalHomSheafSmallUncurryApp X Z L K a S'
        ((valOf X Z).restrictₛₗ k.op x ⊗ₜ (valOf X L).restrictₛₗ k.op y) =
      (valOf X K).restrictₛₗ k.op (internalHomSheafSmallUncurryApp X Z L K a S (x ⊗ₜ y)) := by
  have hα := restrMorphism_nat X.O.obj (valOf X L) (valOf X K)
    (internalHomSheafSmallSectionEquiv X L K S (internalHomSheafSmallApplyLinear X Z L K a S x))
    (𝟙 S) k y
  rw [Category.comp_id] at hα
  rw [internalHomSheafSmallUncurryApp_restrict_tmul, internalHomSheafSmallUncurryApp_tmul]
  exact hα

/-- The morphism of presheaves of modules `Z ⊗ L ⟶ K` that corresponds to a morphism
`Z ⟶ Hom(L, K)`. -/
def internalHomSheafSmallUncurry (a : Z ⟶ internalHomSheafSmall X L K) :
    valOf X Z ⊗ valOf X L ⟶ valOf X K :=
  PresheafOfModules.Hom.mk
    (fun W ↦ ofGlobalTensorHom X.O.obj (valOf X Z) (valOf X L) (valOf X K) W
      (internalHomSheafSmallUncurryApp X Z L K a W.unop))
    (fun {W W'} f ↦ by
      refine globalTensor_hom_ext X.O.obj (valOf X Z) (valOf X L) ?_
      intro x y
      exact internalHomSheafSmallUncurryApp_restrict X Z L K a f.unop x y)

/-- The morphism `internalHomSheafSmallCurry` on sections. -/
theorem internalHomSheafSmallSectionEquiv_curry
    (b : valOf X Z ⊗ valOf X L ⟶ valOf X K) (U : X.C) (x : (valOf X Z).obj (op U)) :
    internalHomSheafSmallSectionEquiv X L K U
        (internalHomSheafSmallApplyLinear X Z L K (internalHomSheafSmallCurry X Z L K b) U x) =
      curryGlobalMap X.O.obj (valOf X Z) (valOf X L) (valOf X K) b U x :=
  (internalHomSheafSmallSectionEquiv X L K U).apply_symm_apply _

/-- The construction `internalHomSheafSmallUncurry` is a left inverse of
`internalHomSheafSmallCurry`. -/
theorem internalHomSheafSmallUncurry_curry (b : valOf X Z ⊗ valOf X L ⟶ valOf X K) :
    internalHomSheafSmallUncurry X Z L K (internalHomSheafSmallCurry X Z L K b) = b := by
  apply PresheafOfModules.hom_ext
  intro W
  refine globalTensor_hom_ext X.O.obj (valOf X Z) (valOf X L) ?_
  intro x y
  change internalHomSheafSmallUncurryApp X Z L K (internalHomSheafSmallCurry X Z L K b) W.unop
      (x ⊗ₜ y) =
    globalTensorHom X.O.obj (valOf X Z) (valOf X L) (valOf X K) b W.unop (x ⊗ₜ y)
  rw [internalHomSheafSmallUncurryApp_tmul, internalHomSheafSmallSectionEquiv_curry,
    curryGlobalMap_apply, op_id, restrictₛₗ_id]

/-- On sections the construction `internalHomSheafSmallUncurry` is a right inverse of
`internalHomSheafSmallCurry`. -/
theorem internalHomSheafSmallCurry_uncurry_app (a : Z ⟶ internalHomSheafSmall X L K) (S : X.C)
    (x : (valOf X Z).obj (op S)) {T : X.C} (q : T ⟶ S) (y : (valOf X L).obj (op T)) :
    sectionOfRestr X.O.obj (valOf X K) S q
        (((internalHomSheafSmallSectionEquiv X L K S (internalHomSheafSmallApplyLinear X Z L K
          (internalHomSheafSmallCurry X Z L K (internalHomSheafSmallUncurry X Z L K a)) S x)).app
            (op (Over.mk q))).hom
            (restrSection X.O.obj (valOf X L) S q y)) =
      sectionOfRestr X.O.obj (valOf X K) S q
        (((internalHomSheafSmallSectionEquiv X L K S
          (internalHomSheafSmallApplyLinear X Z L K a S x)).app (op (Over.mk q))).hom
            (restrSection X.O.obj (valOf X L) S q y)) := by
  rw [internalHomSheafSmallSectionEquiv_curry, curryGlobalMap_apply]
  exact internalHomSheafSmallUncurryApp_restrict_tmul X Z L K a q x y

/-- The construction `internalHomSheafSmallUncurry` is a right inverse of
`internalHomSheafSmallCurry`. -/
theorem internalHomSheafSmallCurry_uncurry (a : Z ⟶ internalHomSheafSmall X L K) :
    internalHomSheafSmallCurry X Z L K (internalHomSheafSmallUncurry X Z L K a) = a := by
  ext U x
  apply (internalHomSheafSmallSectionEquiv X L K U.unop).injective
  refine PresheafOfModules.hom_ext fun W ↦ ?_
  ext y
  exact internalHomSheafSmallCurry_uncurry_app X Z L K a U.unop x W.unop.hom y

/-- The bijection `Hom(Z ⊗ L, K) ≃ Hom(Z, Hom(L, K))`, where `Z ⊗ L` is the tensor product of
presheaves. -/
def internalHomSheafSmallTensorHomEquiv :
    (valOf X Z ⊗ valOf X L ⟶ valOf X K) ≃ (Z ⟶ internalHomSheafSmall X L K) where
  toFun := internalHomSheafSmallCurry X Z L K
  invFun := internalHomSheafSmallUncurry X Z L K
  left_inv := internalHomSheafSmallUncurry_curry X Z L K
  right_inv := internalHomSheafSmallCurry_uncurry X Z L K

/-- The morphism `Hom(L, K) ⟶ Hom(L, K')` that `h : K ⟶ K'` induces is the composition with `h`. -/
theorem internalHomSheafSmallSectionEquiv_map
    {K' : SheafOfModules.{w} (ringSheaf X.O)} (h : K ⟶ K') (U : X.C)
    (s : (valOf X (internalHomSheafSmall X L K)).obj (op U)) :
    internalHomSheafSmallSectionEquiv X L K' U
        ((((internalHomSheafSmallFunctor X L).map h).val.app (op U)).hom s) =
      internalHomSheafSmallSectionEquiv X L K U s ≫ (restrFun X.O.obj U).map (homOf X h) := by
  apply (internalHomSheafSmallSectionEquiv X L K' U).symm.injective
  refine (LinearEquiv.symm_apply_apply _ _).trans ?_
  exact congrArg ULift.down (congrArg (fun φ ↦ (φ.val.app (op U)).hom (ULift.up s))
    (moduleULift_map_internalHomSheafSmallFunctor_map X L h))

/-- The construction `internalHomSheafSmallCurry` is natural in the target. -/
theorem internalHomSheafSmallCurry_comp (b : valOf X Z ⊗ valOf X L ⟶ valOf X K)
    {K' : SheafOfModules.{w} (ringSheaf X.O)} (h : K ⟶ K') :
    internalHomSheafSmallCurry X Z L K' (b ≫ homOf X h) =
      internalHomSheafSmallCurry X Z L K b ≫ (internalHomSheafSmallFunctor X L).map h := by
  ext U x
  apply (internalHomSheafSmallSectionEquiv X L K' U.unop).injective
  refine (internalHomSheafSmallSectionEquiv_curry X Z L K' (b ≫ homOf X h) U.unop x).trans ?_
  refine Eq.trans ?_ (internalHomSheafSmallSectionEquiv_map X L K h U.unop _).symm
  refine (curryGlobalMap_comp X.O.obj (valOf X Z) (valOf X L) (valOf X K) (valOf X K') b
    (homOf X h) U.unop x).trans ?_
  exact congrArg (· ≫ (restrFun X.O.obj U.unop).map (homOf X h))
    (internalHomSheafSmallSectionEquiv_curry X Z L K b U.unop x).symm

/-- The construction `internalHomSheafSmallUncurry` is natural in the first factor. -/
theorem internalHomSheafSmallUncurry_comp
    {Z' : SheafOfModules.{w} (ringSheaf X.O)} (f : Z' ⟶ Z)
    (a : Z ⟶ internalHomSheafSmall X L K) :
    internalHomSheafSmallUncurry X Z' L K (f ≫ a) =
      (homOf X f ▷ valOf X L) ≫ internalHomSheafSmallUncurry X Z L K a := by
  apply PresheafOfModules.hom_ext
  intro W
  refine globalTensor_hom_ext X.O.obj (valOf X Z') (valOf X L) ?_
  intro x y
  rfl

end Currying

section Adjunction

variable [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- On an essentially small ringed site the functor `- ⊗ L` is left adjoint to the internal Hom
`internalHomSheafSmallFunctor X L`. -/
def internalHomSheafSmallAdjunction
    (L : SheafOfModules.{w} (ringSheaf X.O)) :
    (sheafTensor X.O).flip.obj L ⊣ internalHomSheafSmallFunctor X L :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Z K ↦
        ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction X.O).homEquiv
          ((valOf X Z ⊗ valOf X L : PresheafOfModules (ringPresheaf X.O.obj))) K).trans
          (internalHomSheafSmallTensorHomEquiv X Z L K)
      homEquiv_naturality_left_symm := by
        intro Z₁ Z₂ K f g
        exact (congrArg ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction X.O).homEquiv
            ((valOf X Z₁ ⊗ valOf X L : PresheafOfModules (ringPresheaf X.O.obj))) K).symm
            (internalHomSheafSmallUncurry_comp X Z₂ L K f g)).trans
          ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction X.O).homEquiv_naturality_left_symm
            (homOf X f ▷ valOf X L) (internalHomSheafSmallUncurry X Z₂ L K g))
      homEquiv_naturality_right := by
        intro Z K K' b h
        exact (congrArg (internalHomSheafSmallCurry X Z L K')
            ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction X.O).homEquiv_naturality_right
              b h)).trans (internalHomSheafSmallCurry_comp X Z L K _ h) }

/-- The counit `Hom(L, K) ⊗ L ⟶ K` sends the section `φ ⊗ l` to `φ(l)`. -/
theorem internalHomSheafSmallAdjunction_counit_app_val_app
    (L K : SheafOfModules.{w} (ringSheaf X.O)) (U : X.C)
    (φ : (valOf X (internalHomSheafSmall X L K)).obj (op U)) (l : (valOf X L).obj (op U)) :
    (((internalHomSheafSmallAdjunction X L).counit.app K).val.app (op U)).hom
        ((((DCAG.SheafOfModules.Tensor.sheafificationAdjunction X.O).unit.app
          ((valOf X (internalHomSheafSmall X L K) ⊗ valOf X L :
            PresheafOfModules (ringPresheaf X.O.obj)))).app (op U)).hom (φ ⊗ₜ l)) =
      sectionOfRestr X.O.obj (valOf X K) U (𝟙 U)
        (((internalHomSheafSmallSectionEquiv X L K U φ).app (op (Over.mk (𝟙 U)))).hom
          (restrSection X.O.obj (valOf X L) U (𝟙 U) l)) := by
  have h := ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction X.O).homEquiv_unit
    (f := ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction X.O).homEquiv
      ((valOf X (internalHomSheafSmall X L K) ⊗ valOf X L : PresheafOfModules
          (ringPresheaf X.O.obj)))
        K).symm
          (internalHomSheafSmallUncurry X (internalHomSheafSmall X L K) L K (𝟙 _)))).symm.trans
    (Equiv.apply_symm_apply _ _)
  exact congrArg (fun c ↦ (c.app (op U)).hom (φ ⊗ₜ l)) h

/-- The adjunction sends `g : Z ⊗ L ⟶ K` to the morphism `z ↦ (y ↦ g(z ⊗ y))`. -/
theorem internalHomSheafSmallAdjunction_homEquiv_app
    (Z L K : SheafOfModules.{w} (ringSheaf X.O))
    (g : ((sheafTensor X.O).flip.obj L).obj Z ⟶ K)
    (U : X.C) (z : (valOf X Z).obj (op U)) {T : X.C} (q : T ⟶ U) (y : (valOf X L).obj (op T)) :
    sectionOfRestr X.O.obj (valOf X K) U q
        (((internalHomSheafSmallSectionEquiv X L K U (internalHomSheafSmallApplyLinear X Z L K
          ((internalHomSheafSmallAdjunction X L).homEquiv Z K g) U z)).app (op (Over.mk q))).hom
            (restrSection X.O.obj (valOf X L) U q y)) =
      (g.val.app (op T)).hom
        ((((DCAG.SheafOfModules.Tensor.sheafificationAdjunction X.O).unit.app
          ((valOf X Z ⊗ valOf X L : PresheafOfModules (ringPresheaf X.O.obj)))).app (op T)).hom
            ((valOf X Z).restrictₛₗ q.op z ⊗ₜ y)) := by
  have h0 : (internalHomSheafSmallAdjunction X L).homEquiv Z K g =
      internalHomSheafSmallCurry X Z L K
      ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction X.O).homEquiv
        ((valOf X Z ⊗ valOf X L : PresheafOfModules (ringPresheaf X.O.obj))) K g) := by
    rw [internalHomSheafSmallAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
    exact Equiv.trans_apply _ _ _
  have h1 := (DCAG.SheafOfModules.Tensor.sheafificationAdjunction X.O).homEquiv_unit
    (X := (valOf X Z ⊗ valOf X L : PresheafOfModules (ringPresheaf X.O.obj))) (Y := K) (f := g)
  refine (congrArg (fun α ↦ sectionOfRestr X.O.obj (valOf X K) U q
    (((internalHomSheafSmallSectionEquiv X L K U
      (internalHomSheafSmallApplyLinear X Z L K α U z)).app
      (op (Over.mk q))).hom (restrSection X.O.obj (valOf X L) U q y))) h0).trans ?_
  refine (congrArg (fun α ↦ sectionOfRestr X.O.obj (valOf X K) U q
    ((α.app (op (Over.mk q))).hom (restrSection X.O.obj (valOf X L) U q y)))
      (internalHomSheafSmallSectionEquiv_curry X Z L K
        ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction X.O).homEquiv
          ((valOf X Z ⊗ valOf X L : PresheafOfModules (ringPresheaf X.O.obj))) K g) U z)).trans ?_
  refine (curryGlobalMap_apply X.O.obj (valOf X Z) (valOf X L) (valOf X K) _ U z q
    y).trans ?_
  exact congrArg (fun c ↦ (c.app (op T)).hom ((valOf X Z).restrictₛₗ q.op z ⊗ₜ y)) h1

/-- The internal Hom on an essentially small ringed site as a bifunctor, contravariant in the first
variable. -/
def internalHomSheafSmallBifunctor :
    (SheafOfModules.{w} (ringSheaf X.O))ᵒᵖ ⥤
      SheafOfModules.{w} (ringSheaf X.O) ⥤
        SheafOfModules.{w} (ringSheaf X.O) where
  obj L := internalHomSheafSmallFunctor X L.unop
  map {L L'} f := conjugateEquiv (internalHomSheafSmallAdjunction X L.unop)
    (internalHomSheafSmallAdjunction X L'.unop)
    ((sheafTensor.{_, _, _, w, w} X.O).flip.map f.unop)
  map_id L := (congrArg (conjugateEquiv (internalHomSheafSmallAdjunction X L.unop)
      (internalHomSheafSmallAdjunction X L.unop))
      ((sheafTensor.{_, _, _, w, w} X.O).flip.map_id L.unop)).trans
    (conjugateEquiv_id _)
  map_comp f g := (congrArg (conjugateEquiv _ _)
      ((sheafTensor.{_, _, _, w, w} X.O).flip.map_comp
        g.unop f.unop)).trans
    (conjugateEquiv_comp _ _ _ _ _).symm

end Adjunction

end AlgebraicGeometry.RingedSite

end
