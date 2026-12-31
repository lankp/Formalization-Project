/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackTensorIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Monoidal.Limits.Colimits
public import Preliminaries.ModulesOnSites.Presheaf.PullbackColimit
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparison

/-!
# The inverse image of presheaves of modules commutes with the tensor product

## Main definitions

* `DCAG.PullbackTensor.extendScalarsTensorObjIso`: the extension of scalars of presheaves of modules
  commutes with the tensor product.
* `DCAG.PullbackTensor.pullbackTensorIso`: the inverse image of presheaves of modules commutes with
  the tensor product, naturally in both.
* `DCAG.PullbackTensor.pullbackTensorSheafObjIso`: the isomorphism `f^*(A ⊗ B) ≅ f^* A ⊗ f^* B` of
  sheaves of modules.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped TensorProduct ChangeOfRings

universe w u u₁ v₁

namespace DCAG.PullbackTensor

open PresheafOfModules DCAG.PullbackModel

attribute [local instance] CategoryTheory.IsFiltered.isSifted

section Algebra

variable {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)

/-- The extension of scalars commutes with the tensor product. -/
noncomputable def extendScalarsTensorIso (M N : ModuleCat.{u} A) :
    (ModuleCat.extendScalars f).obj (ModuleCat.of A (M ⊗[A] N)) ≅
      ModuleCat.of B ((ModuleCat.extendScalars f).obj M ⊗[B]
        (ModuleCat.extendScalars f).obj N) :=
  letI : Algebra A B := f.toAlgebra
  (TensorProduct.AlgebraTensorModule.distribBaseChange A B M N).toModuleIso

/-- Two morphisms out of `B ⊗ (M ⊗ N)` are equal if they agree on the elements `1 ⊗ (m ⊗ n)`. -/
lemma extendScalars_tensor_hom_ext {M N : ModuleCat.{u} A} {P : ModuleCat.{u} B}
    {x y : (ModuleCat.extendScalars f).obj (ModuleCat.of A (M ⊗[A] N)) ⟶ P}
    (h : ∀ (m : M) (n : N), x (tmul f 1 (m ⊗ₜ[A] n)) = y (tmul f 1 (m ⊗ₜ[A] n))) : x = y := by
  refine ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ P).injective
    (ModuleCat.tensor_ext fun m n ↦ ?_)
  rw [homEquiv_apply_tmul, homEquiv_apply_tmul]
  exact h m n

end Algebra

section Presheaf

variable {C : Type u₁} [Category.{v₁} C] {R R' : Cᵒᵖ ⥤ CommRingCat.{u}} (α : R ⟶ R')
  (M N : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat))

/-- The extension of scalars of presheaves of modules commutes with the tensor product. -/
noncomputable def extendScalarsTensorObjIso :
    (extendScalars α).obj (tensorObj M N) ≅
      tensorObj ((extendScalars α).obj M) ((extendScalars α).obj N) :=
  PresheafOfModules.isoMk
    (fun V ↦ extendScalarsTensorIso (α.app V).hom (M.obj V) (N.obj V))
    (fun {V W} g ↦ by
      refine extendScalars_tensor_hom_ext (α.app V).hom fun m n ↦ ?_
      change tmul (α.app W).hom ((R'.map g).hom 1) (M.restrictₛₗ g m) ⊗ₜ
            tmul (α.app W).hom 1 (N.restrictₛₗ g n)
          = tmul (α.app W).hom ((R'.map g).hom 1) (M.restrictₛₗ g m) ⊗ₜ
            tmul (α.app W).hom ((R'.map g).hom 1) (N.restrictₛₗ g n)
      rw [map_one])

variable (R R') in
/-- The isomorphism `extendScalarsTensorObjIso`, natural in both presheaves. -/
noncomputable def extendScalarsTensorIsoBifunctor :
    (Functor.uncurry.obj (PresheafOfModules.tensorBifunctor.{v₁, u₁, u, u, u} R)) ⋙ extendScalars α
        ≅
      Functor.prod (extendScalars α) (extendScalars α) ⋙ (Functor.uncurry.obj
          (PresheafOfModules.tensorBifunctor.{v₁, u₁, u, u, u} R')) :=
  NatIso.ofComponents (fun P ↦ extendScalarsTensorObjIso α P.1 P.2)
    (fun _ ↦ PresheafOfModules.hom_ext fun V ↦
      extendScalars_tensor_hom_ext (α.app V).hom fun _ _ ↦ rfl)

end Presheaf

section Colimit

open DCAG.PullbackColimit
open scoped MonoidalCategory

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  (F : C ⥤ D) (R : Dᵒᵖ ⥤ CommRingCat.{w})
  (A B : PresheafOfModules.{w} ((F.op ⋙ R) ⋙ forget₂ CommRingCat RingCat))
  [hUL : UnivLE.{u, w}]

include hUL

section Map

variable {A B}

/-- The functor `colimitPullback` on the germ of `1 ⊗ a`. -/
lemma colimitPullback_map_germ_one (ψ : A ⟶ B) {U : Dᵒᵖ} (T : CostructuredArrow F.op U)
    (a : A.obj T.left) :
    Hom.app ((colimitPullback F R).map ψ) U (germ F R A T 1 a)
      = germ F R B T 1 (Hom.app ψ T.left a) := by
  change descMap F R (ψ ≫ homEquiv F R B (obj F R B) (𝟙 _)) U (germ F R A T 1 a) = _
  rw [descMap_germ]
  change (obj F R B).map T.hom (PullbackColimit.unit F R B T.left (Hom.app ψ T.left a)) = _
  rw [PullbackColimit.unit, obj_map_germ, map_one]
  exact germ_congr F R B (Category.id_comp T.hom) 1 (Hom.app ψ T.left a)

end Map

/-- The germ of `r ⊗ (a ⊗ b)` in the inverse image of `A ⊗ B`. -/
noncomputable def germTmul (U : Dᵒᵖ) (T : CostructuredArrow F.op U) (r : ↑(R.obj U))
    (a : A.obj T.left) (b : B.obj T.left) :
    ↑(colimit (diagram F R (tensorObj A B) U)) :=
  germ F R (tensorObj A B) T r (a ⊗ₜ b)

/-- The tensor of the germs of `r ⊗ a` and `1 ⊗ b`. -/
noncomputable def tmulGerm (U : Dᵒᵖ) (T : CostructuredArrow F.op U) (r : ↑(R.obj U))
    (a : A.obj T.left) (b : B.obj T.left) :
    ↑((tensorObj (obj F R A) (obj F R B)).obj U) :=
  germ F R A T r a ⊗ₜ germ F R B T 1 b

section Functoriality

variable {A B} (A' B' : PresheafOfModules.{w} ((F.op ⋙ R) ⋙ forget₂ CommRingCat RingCat))

/-- The inverse image of `u ⊗ v` on the germ of `1 ⊗ (a ⊗ b)`. -/
lemma colimitPullback_map_germTmul (u : A ⟶ A') (v : B ⟶ B') (U : Dᵒᵖ)
    (T : CostructuredArrow F.op U) (a : A.obj T.left) (b : B.obj T.left) :
    Hom.app ((colimitPullback F R).map (tensorHom u v)) U (germTmul F R A B U T 1 a b)
      = germTmul F R A' B' U T 1 (Hom.app u T.left a) (Hom.app v T.left b) :=
  (colimitPullback_map_germ_one F R (tensorHom u v) T (a ⊗ₜ b)).trans
    (congrArg (germ F R (tensorObj A' B') T 1) (tensorHom_tmul u v T.left a b))

/-- The tensor product of the inverse images of `u` and `v` on a tensor of germs. -/
lemma tensorHom_tmulGerm (u : A ⟶ A') (v : B ⟶ B') (U : Dᵒᵖ)
    (T : CostructuredArrow F.op U) (a : A.obj T.left) (b : B.obj T.left) :
    Hom.app (tensorHom ((colimitPullback F R).map u) ((colimitPullback F R).map v)) U
        (tmulGerm F R A B U T 1 a b)
      = tmulGerm F R A' B' U T 1 (Hom.app u T.left a) (Hom.app v T.left b) := by
  refine (tensorHom_tmul ((colimitPullback F R).map u) ((colimitPullback F R).map v) U
    (germ F R A T 1 a) (germ F R B T 1 b)).trans ?_
  exact congrArg₂ (fun (x : (obj F R A').obj U) (y : (obj F R B').obj U) ↦
    x ⊗ₜ[(R ⋙ forget₂ CommRingCat RingCat).obj U] y)
      (colimitPullback_map_germ_one ..) (colimitPullback_map_germ_one ..)

end Functoriality

/-- Two morphisms out of the sections of the inverse image of `A ⊗ B` are equal if they agree on the
germs of `1 ⊗ (a ⊗ b)`. -/
lemma germ_tensor_hom_ext {U : Dᵒᵖ} {P : ModuleCat.{w} ↑(R.obj U)}
    {x y : colimit (diagram F R (tensorObj A B) U) ⟶ P}
    (h : ∀ (T : CostructuredArrow F.op U) (a : A.obj T.left) (b : B.obj T.left),
      x (germTmul F R A B U T 1 a b) = y (germTmul F R A B U T 1 a b)) : x = y :=
  colimit.hom_ext fun T ↦ extendScalars_tensor_hom_ext _ fun a b ↦ h T a b

/-- The restriction of the germ `germTmul`. -/
lemma germTmul_restrict {U U' : Dᵒᵖ} (g : U ⟶ U') (T : CostructuredArrow F.op U)
    (r : ↑(R.obj U)) (a : A.obj T.left) (b : B.obj T.left) :
    (obj F R (tensorObj A B)).map g (germTmul F R A B U T r a b)
      = germTmul F R A B U' (CostructuredArrow.mk (T.hom ≫ g)) ((R.map g).hom r) a b :=
  obj_map_germ F R (tensorObj A B) g T r (a ⊗ₜ b)

/-- The restriction of the tensor `tmulGerm`. -/
lemma tmulGerm_restrict {U U' : Dᵒᵖ} (g : U ⟶ U') (T : CostructuredArrow F.op U)
    (r : ↑(R.obj U)) (a : A.obj T.left) (b : B.obj T.left) :
    (tensorObj (obj F R A) (obj F R B)).map g (tmulGerm F R A B U T r a b)
      = tmulGerm F R A B U' (CostructuredArrow.mk (T.hom ≫ g)) ((R.map g).hom r) a b := by
  refine Eq.trans (tensorObj_restrictₛₗ_tmul (F := obj F R A) (G := obj F R B) g
    (germ F R A T r a) (germ F R B T 1 b)) ?_
  change (obj F R A).map g (germ F R A T r a) ⊗ₜ (obj F R B).map g (germ F R B T 1 b) = _
  rw [obj_map_germ, obj_map_germ]
  exact congrArg (fun s : R.obj U' ↦ germ F R A
      (CostructuredArrow.mk (T.hom ≫ g)) ((R.map g).hom r) a
    ⊗ₜ[(R ⋙ forget₂ CommRingCat RingCat).obj U'] germ F R B
      (CostructuredArrow.mk (T.hom ≫ g)) s b) (map_one (R.map g).hom)

/-- The diagram of the inverse image of `A ⊗ B` is the tensor product of those of `A` and `B`. -/
noncomputable def diagramTensorIso (U : Dᵒᵖ) :
    diagram F R (tensorObj A B) U ≅
      MonoidalCategory.tensorObj (diagram F R A U) (diagram F R B U) :=
  NatIso.ofComponents
    (fun T ↦ extendScalarsTensorIso (R.map T.hom).hom (A.obj T.left) (B.obj T.left))
    (fun _ ↦ extendScalars_tensor_hom_ext _ fun _ _ ↦ rfl)

section Filtered

variable [RepresentablyFlat F]

/-- The tensor product of the two colimit cocones. -/
noncomputable abbrev tensorCocone (U : Dᵒᵖ) : Cocone (diagram F R (tensorObj A B) U) :=
  (Cocone.precompose (diagramTensorIso F R A B U).hom).obj
    (Cocone.tensor (colimit.cocone (diagram F R A U)) (colimit.cocone (diagram F R B U)))

/-- The tensor product of the two colimit cocones is a colimit. -/
noncomputable def isColimitTensorCocone (U : Dᵒᵖ) :
    IsColimit (tensorCocone F R A B U) :=
  (IsColimit.precomposeHomEquiv (diagramTensorIso F R A B U) _).symm
    (IsColimit.tensor (colimit.isColimit (diagram F R A U))
      (colimit.isColimit (diagram F R B U)))

/-- The isomorphism of the sections of the inverse image of `A ⊗ B` with the tensor product of those
of `A` and `B`. -/
noncomputable def colimitTensorIso (U : Dᵒᵖ) :
    colimit (diagram F R (tensorObj A B) U) ≅
      MonoidalCategory.tensorObj (colimit (diagram F R A U)) (colimit (diagram F R B U)) :=
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) (isColimitTensorCocone F R A B U)

/-- The isomorphism `colimitTensorIso` on a member of the diagram. -/
lemma colimitTensorIso_ι (U : Dᵒᵖ) (T : CostructuredArrow F.op U) :
    colimit.ι (diagram F R (tensorObj A B) U) T ≫ (colimitTensorIso F R A B U).hom =
      (diagramTensorIso F R A B U).hom.app T ≫
        MonoidalCategory.tensorHom (colimit.ι (diagram F R A U) T)
          (colimit.ι (diagram F R B U) T) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _)
    (isColimitTensorCocone F R A B U) T

/-- The isomorphism `colimitTensorIso` sends `germTmul` to `tmulGerm`. -/
lemma colimitTensorIso_hom_germTmul (U : Dᵒᵖ) (T : CostructuredArrow F.op U) (r : ↑(R.obj U))
    (a : A.obj T.left) (b : B.obj T.left) :
    (colimitTensorIso F R A B U).hom (germTmul F R A B U T r a b)
      = tmulGerm F R A B U T r a b :=
  ConcreteCategory.congr_hom (colimitTensorIso_ι F R A B U T)
    (tmul (R.map T.hom).hom r (a ⊗ₜ b))

/-- The isomorphism of `colimitTensorIso` as one of presheaves of modules. -/
noncomputable def objTensorIso :
    obj F R (tensorObj A B) ≅ tensorObj (obj F R A) (obj F R B) :=
  PresheafOfModules.isoMk (fun U ↦ colimitTensorIso F R A B U)
    (fun {U U'} g ↦ germ_tensor_hom_ext F R A B fun T a b ↦ by
      change (colimitTensorIso F R A B U').hom
            ((obj F R (tensorObj A B)).map g (germTmul F R A B U T 1 a b))
          = (tensorObj (obj F R A) (obj F R B)).map g
            ((colimitTensorIso F R A B U).hom (germTmul F R A B U T 1 a b))
      rw [germTmul_restrict, colimitTensorIso_hom_germTmul, colimitTensorIso_hom_germTmul,
        tmulGerm_restrict])

/-- The isomorphism `objTensorIso` sends `germTmul` to `tmulGerm`. -/
lemma objTensorIso_hom_germTmul (U : Dᵒᵖ) (T : CostructuredArrow F.op U) (r : ↑(R.obj U))
    (a : A.obj T.left) (b : B.obj T.left) :
    Hom.app (objTensorIso F R A B).hom U (germTmul F R A B U T r a b)
      = tmulGerm F R A B U T r a b :=
  colimitTensorIso_hom_germTmul F R A B U T r a b

/-- The isomorphism `objTensorIso`, natural in `A` and `B`. -/
noncomputable def colimitPullbackTensorIso :
    (Functor.uncurry.obj (PresheafOfModules.tensorBifunctor.{u, u, w, w, w} (F.op ⋙ R))) ⋙
        colimitPullback F R ≅
      Functor.prod (colimitPullback F R) (colimitPullback F R) ⋙
        (Functor.uncurry.obj (PresheafOfModules.tensorBifunctor.{u, u, w, w, w} R)) :=
  NatIso.ofComponents (fun P ↦ objTensorIso F R P.1 P.2)
    (fun {P Q} uv ↦ by
      have comparison :
          (colimitPullback F R).map (tensorHom uv.1 uv.2) ≫ (objTensorIso F R Q.1 Q.2).hom =
            (objTensorIso F R P.1 P.2).hom ≫
              tensorHom ((colimitPullback F R).map uv.1) ((colimitPullback F R).map uv.2) :=
        PresheafOfModules.hom_ext fun U ↦
          germ_tensor_hom_ext F R P.1 P.2 fun T a b ↦ by
            change Hom.app (objTensorIso F R Q.1 Q.2).hom U
                  (Hom.app ((colimitPullback F R).map (tensorHom uv.1 uv.2)) U
                    (germTmul F R P.1 P.2 U T 1 a b))
                = Hom.app (tensorHom ((colimitPullback F R).map uv.1)
                    ((colimitPullback F R).map uv.2)) U
                  (Hom.app (objTensorIso F R P.1 P.2).hom U
                    (germTmul F R P.1 P.2 U T 1 a b))
            rw [colimitPullback_map_germTmul, objTensorIso_hom_germTmul,
              objTensorIso_hom_germTmul, tensorHom_tmulGerm]
      exact (congrArg (fun morphism ↦
        (colimitPullback F R).map morphism ≫ (objTensorIso F R Q.1 Q.2).hom)
          (PresheafOfModules.tensorBifunctor_uncurry_map (O := F.op ⋙ R) uv.1 uv.2)).trans
        (comparison.trans (congrArg (fun morphism ↦ (objTensorIso F R P.1 P.2).hom ≫ morphism)
          (PresheafOfModules.tensorBifunctor_uncurry_map (O := R)
            ((colimitPullback F R).map uv.1) ((colimitPullback F R).map uv.2)).symm)))

end Filtered

end Colimit

/-! ### The pullback of presheaves of modules and the objectwise tensor product -/

section Pullback

open DCAG.PullbackColimit

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  {F : C ⥤ D} [RepresentablyFlat F]
  {S : Cᵒᵖ ⥤ CommRingCat.{w}} {R : Dᵒᵖ ⥤ CommRingCat.{w}} (α : S ⟶ F.op ⋙ R)
  [hUL : UnivLE.{u, w}]

include hUL

/-- The inverse image as a colimit of extensions of scalars commutes with the tensor product. -/
noncomputable def modelPullbackTensorIso :
    (Functor.uncurry.obj (PresheafOfModules.tensorBifunctor.{u, u, w, w, w} S)) ⋙ extendScalars α ⋙
        colimitPullback F R ≅
      Functor.prod (extendScalars α ⋙ colimitPullback F R)
          (extendScalars α ⋙ colimitPullback F R) ⋙
        (Functor.uncurry.obj (PresheafOfModules.tensorBifunctor.{u, u, w, w, w} R)) :=
  Functor.isoWhiskerRight (extendScalarsTensorIsoBifunctor S (F.op ⋙ R) α) (colimitPullback F R) ≪≫
    Functor.isoWhiskerLeft (Functor.prod (extendScalars α) (extendScalars α))
      (colimitPullbackTensorIso F R)

/-- The inverse image of presheaves of modules commutes with the tensor product, naturally in both.
-/
noncomputable def pullbackTensorIso :
    (Functor.uncurry.obj (PresheafOfModules.tensorBifunctor.{u, u, w, w, w} S)) ⋙
        PresheafOfModules.pullback.{w} (toRingCatPullback α) ≅
      Functor.prod (PresheafOfModules.pullback.{w} (toRingCatPullback α))
          (PresheafOfModules.pullback.{w} (toRingCatPullback α)) ⋙
        (Functor.uncurry.obj (PresheafOfModules.tensorBifunctor.{u, u, w, w, w} R)) :=
  Functor.isoWhiskerLeft ((Functor.uncurry.obj (PresheafOfModules.tensorBifunctor.{u, u, w, w, w}
      S))) (pullbackIso α) ≪≫
    modelPullbackTensorIso α ≪≫
      Functor.isoWhiskerRight (NatIso.prod (pullbackIso α) (pullbackIso α)).symm
        ((Functor.uncurry.obj (PresheafOfModules.tensorBifunctor.{u, u, w, w, w} R)))

end Pullback

/-! ### The ringed-space pullback and the tensor product of sheaves of modules -/

section RingedSpace

open AlgebraicGeometry RingedSpaceModuleAdjunction DCAG.RingedSpace DCAG.PullbackColimit
open CategoryTheory.Sheaf

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The direct image of presheaves of modules along a morphism of ringed spaces is a right adjoint.
-/
noncomputable instance isRightAdjoint_pushforward_structureSheafHom :
    (PresheafOfModules.pushforward.{u} (structureSheafHom f).hom).IsRightAdjoint :=
  PresheafOfModules.instIsRightAdjointPushforward _

variable (X) in
/-- The two sheafifications of presheaves of modules on a ringed space agree. -/
lemma moduleSheafification_id_eq :
    PresheafOfModules.moduleSheafification.{u, u, u, u}
        (Opens.grothendieckTopology X.carrier) (𝟙 X.sheaf.obj)
      = PresheafOfModules.sheafification (𝟙 (structureRingSheaf X).obj) := by
  congr 1

variable (X) in
/-- The sheafification of modules on a ringed space commutes with the tensor product. -/
noncomputable def sheafificationTensorObjIso
    (P Q : PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat RingCat)) :
    (PresheafOfModules.sheafification (𝟙 (structureRingSheaf X).obj)).obj
        (PresheafOfModules.tensorObj P Q) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨X.presheaf, X.IsSheaf⟩).obj
          ((PresheafOfModules.sheafification (𝟙 (structureRingSheaf X).obj)).obj P)).obj
            ((PresheafOfModules.sheafification (𝟙 (structureRingSheaf X).obj)).obj Q) := by
  rw [← moduleSheafification_id_eq X]
  exact ((PresheafOfModules.sheafificationTensorIso.{u, u, u, u, u}
    (Opens.grothendieckTopology X.carrier) (𝟙 X.sheaf.obj)).app (P, Q)).symm

/-- The isomorphism `f^*(A ⊗ B) ≅ f^* A ⊗ f^* B` of sheaves of modules. -/
noncomputable def pullbackTensorSheafObjIso
    (A B : SheafOfModules.{u} (structureRingSheaf Y)) :
    (pullbackFunctor f).obj
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨Y.presheaf, Y.IsSheaf⟩).obj A).obj B) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨X.presheaf, X.IsSheaf⟩).obj ((pullbackFunctor f).obj A)).obj
          ((pullbackFunctor f).obj B) :=
  (pullbackFunctor f).mapIso (DCAG.SheafOfModules.Tensor.sheafTensorObjIso _ A B) ≪≫
    (SheafOfModules.sheafificationCompPullback.{u} (structureSheafHom f)).app
      (PresheafOfModules.tensorObj A.val B.val) ≪≫
    (PresheafOfModules.sheafification (𝟙 (structureRingSheaf X).obj)).mapIso
      ((pullbackTensorIso f.hom.c).app (A.val, B.val)) ≪≫
    sheafificationTensorObjIso X
        ((PresheafOfModules.pullback.{u} (structureSheafHom f).hom).obj A.val)
        ((PresheafOfModules.pullback.{u} (structureSheafHom f).hom).obj B.val) ≪≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨X.presheaf, X.IsSheaf⟩).mapIso
          ((SheafOfModules.pullbackIso.{u} (structureSheafHom f)).app A).symm).app _ ≪≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨X.presheaf, X.IsSheaf⟩).obj _).mapIso
            ((SheafOfModules.pullbackIso.{u} (structureSheafHom f)).app B).symm

end RingedSpace

end DCAG.PullbackTensor
