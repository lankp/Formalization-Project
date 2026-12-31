/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/Flat/PullbackTensorExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Preliminaries.Categories.Functor.Bifunctor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso
public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.SheavesOfModules.RingedSpace.Flat

/-!
# The functor `G ↦ f^* G ⊗ F` for `F` flat over the target

## Main definitions

* `DCAG.SheafOfModules.pullbackTensorFunctor`: the functor `G ↦ f^* G ⊗ F` from modules on `Y` to
  modules on `X`.

## Main results

* `DCAG.SheafOfModules.pullbackTensorFunctor_exact`: if `F` is flat over `Y`, then the functor `G ↦
  f^* G ⊗ F` is exact.

## References

* [Stacks Project, Tag 08KT](https://stacks.math.columbia.edu/tag/08KT)
* [Stacks Project, Tag 0GMU](https://stacks.math.columbia.edu/tag/0GMU)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
open scoped TensorProduct

universe u

namespace DCAG.SheafOfModules

open DCAG.RingedSpace
open DCAG.SheafOfModules.TensorStalkRingedSpace

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  (F : SheafOfModules.{u} (structureSheafRing X))

/-- The functor `G ↦ f^* G ⊗ F` from modules on `Y` to modules on `X`. -/
noncomputable def pullbackTensorFunctor :
    SheafOfModules.{u} (structureSheafRing Y) ⥤ SheafOfModules.{u} (structureSheafRing X) :=
  modulePullback f ⋙ ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).flip.obj F)

/-- The functor `G ↦ f^* G ⊗ F` on morphisms. -/
private theorem pullbackTensorFunctor_map {G G' : SheafOfModules.{u} (structureSheafRing Y)}
    (φ : G ⟶ G') :
    (pullbackTensorFunctor f F).map φ =
      (Functor.uncurry.obj (Tensor.sheafTensor.{u, u, u, u, u}
        ⟨X.presheaf, X.IsSheaf⟩)).map
          (X := (pullbackSheaf f G, F)) (Y := (pullbackSheaf f G', F))
          ((pullbackFunctor f).map φ, 𝟙 F) := by
  refine Eq.trans ?_ (Tensor.sheafTensor_uncurry_map.{u, u, u, u, u}
    ⟨X.presheaf, X.IsSheaf⟩ ((pullbackFunctor f).map φ) (𝟙 F)).symm
  exact Tensor.sheafTensor_map_app _ _ _

/-! ### The stalk of the pullback, naturally in the module -/

/-- The homomorphism on stalks sends the germ of a section to that of its image. -/
private lemma stalkMapL_grpGerm {Z : RingedSpace.{u, u}}
    {A B : SheafOfModules.{u} (structureSheafRing Z)} (φ : A ⟶ B) (z : Z.carrier)
    (U : Opens Z.carrier) (hz : z ∈ U) (s : A.val.obj (op U)) :
    stalkMapL Z A.val B.val φ.val z (grpGerm Z A.val z U hz s) =
      grpGerm Z B.val z U hz ((φ.val.app (op U)).hom s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply' U z hz
    ((PresheafOfModules.toPresheaf (O Z)).map φ.val) s

/-- Flatness does not change along an equality of structures of module. -/
private lemma flat_compHom_of_moduleEq {R S M : Type u} [CommRing R] [CommRing S]
    [AddCommGroup M] (φ : R →+* S) {i j : Module S M} (h : i = j)
    (hf : letI := i; letI : Module R M := Module.compHom M φ; Module.Flat R M) :
    letI := j; letI : Module R M := Module.compHom M φ; Module.Flat R M := by
  cases h
  exact hf

/-- The naturality of `pullbackStalkEquiv` on the elements `1 ⊗ n`. -/
private theorem pullbackStalkEquiv_natural_one_tmul
    (G G' : SheafOfModules.{u} (structureSheafRing Y)) (φ : G ⟶ G') (x : X.carrier)
    (n : ↑(grpStalk Y G.val (f.hom.base x))) :
    letI : Algebra ↑(ringStalk Y (f.hom.base x)) ↑(ringStalk X x) :=
      (f.hom.stalkMap x).hom.toAlgebra
    pullbackStalkEquiv f G' x
        (stalkMapL X (pullbackSheaf f G).val (pullbackSheaf f G').val
          ((pullbackFunctor f).map φ).val x ((pullbackStalkEquiv f G x).symm
            ((1 : ↑(ringStalk X x)) ⊗ₜ[↑(ringStalk Y (f.hom.base x))] n))) =
      (1 : ↑(ringStalk X x)) ⊗ₜ[↑(ringStalk Y (f.hom.base x))]
        stalkMapL Y G.val G'.val φ.val (f.hom.base x) n := by
  let _ : Algebra ↑(ringStalk Y (f.hom.base x)) ↑(ringStalk X x) :=
    (f.hom.stalkMap x).hom.toAlgebra
  obtain ⟨V, hx, s, rfl⟩ := exists_grpGerm_eq Y G.val (f.hom.base x) n
  rw [pullbackStalkEquiv_symm_one_tmul f G x V hx s, stalkMapL_grpGerm φ (f.hom.base x) V hx s]
  refine (congrArg (pullbackStalkEquiv f G' x) ?_).trans (pullbackStalkEquiv_germ f G' x V hx _)
  exact (stalkMapL_grpGerm ((pullbackFunctor f).map φ) x ((opensMap f).obj V) hx _).trans
    (congrArg (grpGerm X (pullbackSheaf f G').val x ((opensMap f).obj V) hx)
      (pullbackUnit_naturality f φ (op V) s))

/-- The isomorphism of the stalk of `f^* G` with the extension of scalars is natural in `G`. -/
private theorem pullbackStalkEquiv_natural
    (G G' : SheafOfModules.{u} (structureSheafRing Y)) (φ : G ⟶ G') (x : X.carrier)
    (z : ↑(grpStalk X (pullbackSheaf f G).val x)) :
    letI : Algebra ↑(ringStalk Y (f.hom.base x)) ↑(ringStalk X x) :=
      (f.hom.stalkMap x).hom.toAlgebra
    pullbackStalkEquiv f G' x
        (stalkMapL X (pullbackSheaf f G).val (pullbackSheaf f G').val
          ((pullbackFunctor f).map φ).val x z) =
      TensorProduct.AlgebraTensorModule.map
        (LinearMap.id : ↑(ringStalk X x) →ₗ[↑(ringStalk X x)] ↑(ringStalk X x))
        (stalkMapL Y G.val G'.val φ.val (f.hom.base x))
        (pullbackStalkEquiv f G x z) := by
  let _ : Algebra ↑(ringStalk Y (f.hom.base x)) ↑(ringStalk X x) :=
    (f.hom.stalkMap x).hom.toAlgebra
  set e := pullbackStalkEquiv f G x
  set e' := pullbackStalkEquiv f G' x
  set α := stalkMapL X (pullbackSheaf f G).val (pullbackSheaf f G').val
    ((pullbackFunctor f).map φ).val x with hα
  set β := stalkMapL Y G.val G'.val φ.val (f.hom.base x) with hβ
  set t := TensorProduct.AlgebraTensorModule.map
    (LinearMap.id : ↑(ringStalk X x) →ₗ[↑(ringStalk X x)] ↑(ringStalk X x)) β with ht
  have key : e'.toLinearMap ∘ₗ α ∘ₗ e.symm.toLinearMap = t := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a n
    rw [TensorProduct.tmul_eq_smul_one_tmul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.map_smul]
    exact congrArg (a • ·) (pullbackStalkEquiv_natural_one_tmul f G G' φ x n)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply] using LinearMap.congr_fun key (e z)

/-! ### The stalk of `f^*G ⊗ F`, naturally in `G` -/

section StalkTensor

variable (G : SheafOfModules.{u} (structureSheafRing Y)) (x : X.carrier)

/-- The isomorphism `(f^* G ⊗ F)_x ≅ F_x ⊗ G_{f x}` over `𝒪_{Y, f x}`. -/
private noncomputable def pullbackTensorStalkAddEquiv :
    letI : Algebra ↑(ringStalk Y (f.hom.base x)) ↑(ringStalk X x) :=
      (f.hom.stalkMap x).hom.toAlgebra
    letI : Module ↑(ringStalk Y (f.hom.base x)) ↑(grpStalk X F.val x) :=
      Module.compHom _ (f.hom.stalkMap x).hom
    ↑(grpStalk X
        (((Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj (pullbackSheaf f G)).obj F).val x) ≃+
      TensorProduct ↑(ringStalk Y (f.hom.base x)) ↑(grpStalk X F.val x)
        ↑(grpStalk Y G.val (f.hom.base x)) := by
  let tensorProduct :=
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj
      (pullbackSheaf f G)).obj F
  letI := stalkModule X tensorProduct.val x
  letI : Algebra ↑(ringStalk Y (f.hom.base x)) ↑(ringStalk X x) :=
    (f.hom.stalkMap x).hom.toAlgebra
  letI : Module ↑(ringStalk Y (f.hom.base x)) ↑(grpStalk X F.val x) :=
    Module.compHom _ (f.hom.stalkMap x).hom
  letI : IsScalarTower ↑(ringStalk Y (f.hom.base x)) ↑(ringStalk X x)
      ↑(grpStalk X F.val x) := SMul.comp.isScalarTower (f.hom.stalkMap x).hom
  exact (tensorStalkIso X x (pullbackSheaf f G) F).toAddEquiv.trans <|
    (TensorProduct.comm ↑(ringStalk X x) ↑(grpStalk X (pullbackSheaf f G).val x)
        ↑(grpStalk X F.val x)).toAddEquiv.trans <|
      (TensorProduct.congr (LinearEquiv.refl ↑(ringStalk X x) ↑(grpStalk X F.val x))
          (pullbackStalkEquiv f G x)).toAddEquiv.trans
        (TensorProduct.AlgebraTensorModule.cancelBaseChange
          ↑(ringStalk Y (f.hom.base x)) ↑(ringStalk X x) ↑(ringStalk X x)
          ↑(grpStalk X F.val x) ↑(grpStalk Y G.val (f.hom.base x))).toAddEquiv

end StalkTensor

/-- The isomorphism of the stalk of a tensor product is natural in the first factor. -/
private theorem tensorStalkIso_natural_left {P P' : SheafOfModules.{u} (structureSheafRing X)}
    (a : P ⟶ P') (x : X.carrier)
    (z : ↑(grpStalk X (((Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj P).obj F).val x)) :
    tensorStalkIso X x P' F
        (stalkMapL X (((Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj P).obj F).val
          (((Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj P').obj F).val
          ((Functor.uncurry.obj (Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩)).map
            ((a, 𝟙 F) : (_, _) ⟶ (_, _))).val x z) =
      TensorProduct.map (stalkMapL X P.val P'.val a.val x) LinearMap.id
        (tensorStalkIso X x P F z) := by
  have hid : stalkMapL X F.val F.val (𝟙 F : F ⟶ F).val x = LinearMap.id := by
    refine LinearMap.ext fun m ↦ ?_
    obtain ⟨U, hxU, t, rfl⟩ := exists_grpGerm_eq X F.val x m
    exact stalkMapL_grpGerm (𝟙 F) x U hxU t
  have hz := DFunLike.congr_fun
    (TensorStalkRingedSpace.tensorStalkIso_natural X x P F P' F a (𝟙 F)) z
  rw [hid] at hz
  exact hz.symm

/-- Homomorphisms that commute with two isomorphisms still do so after a tensor product. -/
private theorem congr_refl_map_id {S M P P' Q Q' : Type*} [CommRing S] [AddCommGroup M]
    [Module S M] [AddCommGroup P] [Module S P] [AddCommGroup P'] [Module S P'] [AddCommGroup Q]
    [Module S Q] [AddCommGroup Q'] [Module S Q'] (e : P ≃ₗ[S] Q) (e' : P' ≃ₗ[S] Q')
    (a : P →ₗ[S] P') (b : Q →ₗ[S] Q') (h : ∀ p, e' (a p) = b (e p)) (w : TensorProduct S M P) :
    TensorProduct.congr (LinearEquiv.refl S M) e' (TensorProduct.map LinearMap.id a w) =
      TensorProduct.map LinearMap.id b (TensorProduct.congr (LinearEquiv.refl S M) e w) := by
  induction w using TensorProduct.inductionOn with
  | add a b ha hb => simp [ha, hb]
  | tmul m p => simp [h]

/-- The isomorphism `pullbackTensorStalkAddEquiv` is natural in `G`. -/
private theorem pullbackTensorStalkAddEquiv_natural
    {G G' : SheafOfModules.{u} (structureSheafRing Y)} (φ : G ⟶ G') (x : X.carrier)
    (z : ↑(grpStalk X
      (((Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj (pullbackSheaf f G)).obj F).val x)) :
    letI : Algebra ↑(ringStalk Y (f.hom.base x)) ↑(ringStalk X x) :=
      (f.hom.stalkMap x).hom.toAlgebra
    letI : Module ↑(ringStalk Y (f.hom.base x)) ↑(grpStalk X F.val x) :=
      Module.compHom _ (f.hom.stalkMap x).hom
    pullbackTensorStalkAddEquiv f F G' x
        (stalkMapL X
          (((Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj (pullbackSheaf f G)).obj F).val
          (((Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj (pullbackSheaf f G')).obj F).val
          ((Functor.uncurry.obj (Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩)).map
          (((pullbackFunctor f).map φ, 𝟙 F) : (_, _) ⟶ (_, _))).val x z) =
      LinearMap.lTensor ↑(grpStalk X F.val x)
        (stalkMapL Y G.val G'.val φ.val (f.hom.base x))
        (pullbackTensorStalkAddEquiv f F G x z) := by
  set R := ↑(ringStalk Y (f.hom.base x))
  set S := ↑(ringStalk X x)
  set M := ↑(grpStalk X F.val x)
  let _ : Algebra R S := (f.hom.stalkMap x).hom.toAlgebra
  let _ : Module R M := Module.compHom _ (f.hom.stalkMap x).hom
  let _ : IsScalarTower R S M := SMul.comp.isScalarTower (f.hom.stalkMap x).hom
  set β := stalkMapL Y G.val G'.val φ.val (f.hom.base x)
  set a := stalkMapL X (pullbackSheaf f G).val (pullbackSheaf f G').val
    ((pullbackFunctor f).map φ).val x
  refine (congrArg (fun w ↦ TensorProduct.AlgebraTensorModule.cancelBaseChange R S S M _
    (TensorProduct.congr (LinearEquiv.refl S M) (pullbackStalkEquiv f G' x) w))
      ((congrArg (TensorProduct.comm S _ M)
        (tensorStalkIso_natural_left F ((pullbackFunctor f).map φ) x z)).trans
          (TensorProduct.map_comm (LinearMap.id : M →ₗ[S] M) a _).symm)).trans ?_
  refine (congrArg (TensorProduct.AlgebraTensorModule.cancelBaseChange R S S M _)
    (congr_refl_map_id _ _ a
      (TensorProduct.AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) β)
      (pullbackStalkEquiv_natural f G G' φ x) _)).trans ?_
  exact (LinearMap.congr_fun
    (TensorProduct.AlgebraTensorModule.lTensor_comp_cancelBaseChange (M := M) R S S β) _).symm



/-! ### Exactness -/

/-- The functor `G ↦ f^* G ⊗ F` is additive. -/
noncomputable instance additive_pullbackTensorFunctor :
    (pullbackTensorFunctor f F).Additive := by
  let := Tensor.sheafTensor_additive.{u, u, u, u, u} X.sheaf
  exact show (modulePullback f ⋙
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).flip.obj F).Additive from
    @Functor.instAdditiveComp _ _ _ _ _ _ (modulePullback f) (modulePullback_additive f) _ _ _
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).flip.obj F)
      (Functor.flip_obj_additive
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf) F)

/-- Exactness does not change along isomorphisms of sequences of groups. -/
private lemma exact_of_addEquiv_ladder {A₁ A₂ A₃ B₁ B₂ B₃ : Type*}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃]
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃]
    (e₁ : A₁ ≃+ B₁) (e₂ : A₂ ≃+ B₂) (e₃ : A₃ ≃+ B₃)
    {u : A₁ → A₂} {v : A₂ → A₃} {p : B₁ → B₂} {q : B₂ → B₃}
    (hpq : Function.Exact p q) (hu : ∀ z, e₂ (u z) = p (e₁ z))
    (hv : ∀ z, e₃ (v z) = q (e₂ z)) :
    Function.Exact u v := by
  intro z
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := (hpq (e₂ z)).mp (by rw [← hv z, hz, map_zero])
    refine ⟨e₁.symm w, e₂.injective ?_⟩
    rw [hu (e₁.symm w), e₁.apply_symm_apply, hw]
  · rintro ⟨w, rfl⟩
    refine e₃.injective ?_
    rw [hv (u w), hu w, map_zero]
    exact (hpq (p (e₁ w))).mpr (Set.mem_range_self _)

/-- A stalk of a module that is flat over `Y` is flat over `𝒪_{Y, f x}`. -/
private lemma flat_stalk_of_isFlatOver (hF : AlgebraicGeometry.IsFlatOver f F) (x : X.carrier) :
    letI : Module ↑(ringStalk Y (f.hom.base x)) ↑(grpStalk X F.val x) :=
      Module.compHom _ (f.hom.stalkMap x).hom
    Module.Flat ↑(ringStalk Y (f.hom.base x)) ↑(grpStalk X F.val x) :=
  flat_compHom_of_moduleEq (f.hom.stalkMap x).hom (stalkModule_eq X F.val x).symm (hF x)

/-- An exact sequence of modules is exact on stalks. -/
private lemma exact_stalkMapL
    (S : ShortComplex (SheafOfModules.{u} (structureSheafRing Y))) (hS : S.Exact)
    (y : Y.carrier) :
    Function.Exact (stalkMapL Y S.X₁.val S.X₂.val S.f.val y)
      (stalkMapL Y S.X₂.val S.X₃.val S.g.val y) :=
  (ShortComplex.ab_exact_iff_function_exact
      (AlgebraicGeometry.SheafOfModules.stalkShortComplex (structureSheafRing Y) S y)).mp
    ((AlgebraicGeometry.SheafOfModules.exact_iff_stalkShortComplex_exact
      (structureSheafRing Y) S).mp hS y)

/-- The tensor product with `F_x` of the sequence of stalks at `f x` is exact. -/
private lemma exact_lTensor_stalkMapL (hF : AlgebraicGeometry.IsFlatOver f F)
    (S : ShortComplex (SheafOfModules.{u} (structureSheafRing Y))) (hS : S.Exact)
    (x : X.carrier) :
    letI : Module ↑(ringStalk Y (f.hom.base x)) ↑(grpStalk X F.val x) :=
      Module.compHom _ (f.hom.stalkMap x).hom
    Function.Exact
      (LinearMap.lTensor ↑(grpStalk X F.val x)
        (stalkMapL Y S.X₁.val S.X₂.val S.f.val (f.hom.base x)))
      (LinearMap.lTensor ↑(grpStalk X F.val x)
        (stalkMapL Y S.X₂.val S.X₃.val S.g.val (f.hom.base x))) := by
  let _ : Module ↑(ringStalk Y (f.hom.base x)) ↑(grpStalk X F.val x) :=
    Module.compHom _ (f.hom.stalkMap x).hom
  let _ := flat_stalk_of_isFlatOver f F hF x
  exact Module.Flat.lTensor_exact ↑(grpStalk X F.val x) (exact_stalkMapL S hS (f.hom.base x))

/-- The sequence of the `f^* G ⊗ F` is exact on stalks, as linear maps. -/
private lemma exact_stalkMapL_tensorSheafMap (hF : AlgebraicGeometry.IsFlatOver f F)
    (S : ShortComplex (SheafOfModules.{u} (structureSheafRing Y))) (hS : S.Exact)
    (x : X.carrier) :
    Function.Exact
      (stalkMapL X
        (((Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj (pullbackSheaf f S.X₁)).obj F).val
        (((Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj (pullbackSheaf f S.X₂)).obj F).val
        ((Functor.uncurry.obj (Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩)).map
          (((pullbackFunctor f).map S.f, 𝟙 F) : (_, _) ⟶ (_, _))).val x)
      (stalkMapL X
        (((Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj (pullbackSheaf f S.X₂)).obj F).val
        (((Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj (pullbackSheaf f S.X₃)).obj F).val
        ((Functor.uncurry.obj (Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩)).map
          (((pullbackFunctor f).map S.g, 𝟙 F) : (_, _) ⟶ (_, _))).val x) := by
  let _ : Algebra ↑(ringStalk Y (f.hom.base x)) ↑(ringStalk X x) :=
    (f.hom.stalkMap x).hom.toAlgebra
  let _ : Module ↑(ringStalk Y (f.hom.base x)) ↑(grpStalk X F.val x) :=
    Module.compHom _ (f.hom.stalkMap x).hom
  exact exact_of_addEquiv_ladder (pullbackTensorStalkAddEquiv f F S.X₁ x)
    (pullbackTensorStalkAddEquiv f F S.X₂ x) (pullbackTensorStalkAddEquiv f F S.X₃ x)
    (exact_lTensor_stalkMapL f F hF S hS x)
    (fun z ↦ pullbackTensorStalkAddEquiv_natural f F S.f x z)
    (fun z ↦ pullbackTensorStalkAddEquiv_natural f F S.g x z)

/-- The sequence of the `f^* G ⊗ F` is exact on stalks. -/
private lemma stalkShortComplex_map_exact (hF : AlgebraicGeometry.IsFlatOver f F)
    (S : ShortComplex (SheafOfModules.{u} (structureSheafRing Y))) (hS : S.Exact)
    (x : X.carrier) :
    (AlgebraicGeometry.SheafOfModules.stalkShortComplex (structureSheafRing X)
      (S.map (pullbackTensorFunctor f F)) x).Exact := by
  apply (ShortComplex.ab_exact_iff_function_exact _).2
  exact (congrArg₂
    (fun (first : (pullbackTensorFunctor f F).obj S.X₁ ⟶ (pullbackTensorFunctor f F).obj S.X₂)
        (second : (pullbackTensorFunctor f F).obj S.X₂ ⟶ (pullbackTensorFunctor f F).obj S.X₃) =>
      Function.Exact
        (stalkMapL X ((pullbackTensorFunctor f F).obj S.X₁).val
          ((pullbackTensorFunctor f F).obj S.X₂).val first.val x)
        (stalkMapL X ((pullbackTensorFunctor f F).obj S.X₂).val
          ((pullbackTensorFunctor f F).obj S.X₃).val second.val x))
    (pullbackTensorFunctor_map f F S.f) (pullbackTensorFunctor_map f F S.g)).mpr
      (exact_stalkMapL_tensorSheafMap f F hF S hS x)

/-- The functor `G ↦ f^* G ⊗ F` preserves exact sequences. -/
private lemma map_exact_of_exact (hF : AlgebraicGeometry.IsFlatOver f F)
    (S : ShortComplex (SheafOfModules.{u} (structureSheafRing Y))) (hS : S.Exact) :
    (S.map (pullbackTensorFunctor f F)).Exact :=
  (AlgebraicGeometry.SheafOfModules.exact_iff_stalkShortComplex_exact
      (structureSheafRing X) (S.map (pullbackTensorFunctor f F))).2
    fun x ↦ stalkShortComplex_map_exact f F hF S hS x

/-- If `F` is flat over `Y`, then the functor `G ↦ f^* G ⊗ F` is exact. -/
@[stacks 0GMU, sga "4 V 1.7" "(ii) ⇒ (i)"]
theorem pullbackTensorFunctor_exact (hF : AlgebraicGeometry.IsFlatOver f F) :
    exactFunctor (SheafOfModules.{u} (structureSheafRing Y))
      (SheafOfModules.{u} (structureSheafRing X)) (pullbackTensorFunctor f F) := by
  let _ : (pullbackTensorFunctor f F).PreservesHomology :=
    Functor.preservesHomology_of_map_exact _ fun S hS ↦ map_exact_of_exact f F hF S hS
  let _ : ∀ {A B : SheafOfModules.{u} (structureSheafRing Y)} (g : A ⟶ B),
      PreservesLimit (parallelPair g 0) (pullbackTensorFunctor f F) := fun g ↦
    Functor.PreservesHomology.preservesKernels (F := pullbackTensorFunctor f F) g
  let _ : ∀ {A B : SheafOfModules.{u} (structureSheafRing Y)} (g : A ⟶ B),
      PreservesColimit (parallelPair g 0) (pullbackTensorFunctor f F) := fun g ↦
    Functor.PreservesHomology.preservesCokernels (F := pullbackTensorFunctor f F) g
  exact (exactFunctor_iff (pullbackTensorFunctor f F)).2
    ⟨Functor.preservesFiniteLimits_of_preservesKernels _,
      Functor.preservesFiniteColimits_of_preservesCokernels _⟩

end DCAG.SheafOfModules
