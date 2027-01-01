/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/GlobalSections/ModuleCohomologyComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; part of a file; names, universes.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# The presheaf of modules of a presheaf of abelian groups

Let `R` be a presheaf of rings. The presheaf of modules `R ⊗ F` of a presheaf of abelian groups `F`
has the sections `R(X) ⊗_ℤ F(X)`. It is left adjoint to the passage to the underlying presheaf of
abelian groups.

## Main definitions

* `PresheafOfModules.tensorPresheaf`: the presheaf of modules `R ⊗ F`.
* `PresheafOfModules.tensorPresheafHomAddEquiv`: the isomorphism `Hom(R ⊗ F, M) ≃+ Hom(F, M)`.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Limits TensorProduct

universe t w v u

namespace PresheafOfModules

variable {D : Type w} [Category.{v} D] (R : Dᵒᵖ ⥤ RingCat.{u})

/-- The restriction map of `R ⊗ F` along `f`, as a semilinear map. -/
def tensorPresheafRestrict (F : Dᵒᵖ ⥤ Ab.{max u t}) {X Y : Dᵒᵖ} (f : X ⟶ Y) :
    (R.obj X ⊗[ℤ] F.obj X) →ₛₗ[(R.map f).hom] (R.obj Y ⊗[ℤ] F.obj Y) where
  toFun := TensorProduct.map (R.map f).hom.toAddMonoidHom.toIntLinearMap
    (F.map f).hom.toIntLinearMap
  map_add' := map_add _
  map_smul' r x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | tmul a x => simp [TensorProduct.smul_tmul', smul_eq_mul]

/-- The map `tensorPresheafRestrict` on elementary tensors. -/
lemma tensorPresheafRestrict_tmul (F : Dᵒᵖ ⥤ Ab.{max u t})
    {X Y : Dᵒᵖ} (f : X ⟶ Y) (r : R.obj X) (x : F.obj X) :
    tensorPresheafRestrict R F f (r ⊗ₜ[ℤ] x) = R.map f r ⊗ₜ[ℤ] F.map f x :=
  TensorProduct.map_tmul _ _ _ _

/-- The map `tensorPresheafRestrict` along an identity is the identity. -/
lemma tensorPresheafRestrict_id (F : Dᵒᵖ ⥤ Ab.{max u t}) {X : Dᵒᵖ} (z : R.obj X ⊗[ℤ] F.obj X) :
    tensorPresheafRestrict R F (𝟙 X) z = z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy]
  | tmul a x => simp [tensorPresheafRestrict_tmul]

/-- The map `tensorPresheafRestrict` along a composite is the composite of the two maps. -/
lemma tensorPresheafRestrict_comp (F : Dᵒᵖ ⥤ Ab.{max u t}) {X Y Z : Dᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z)
    (z : R.obj X ⊗[ℤ] F.obj X) :
    tensorPresheafRestrict R F (f ≫ g) z =
      tensorPresheafRestrict R F g (tensorPresheafRestrict R F f z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x => simp [tensorPresheafRestrict_tmul]

/-- The presheaf of modules `R ⊗ F` for a presheaf of abelian groups `F`. -/
def tensorPresheaf (F : Dᵒᵖ ⥤ Ab.{max u t}) : PresheafOfModules.{max u t} R where
  obj X := ModuleCat.of (R.obj X) (R.obj X ⊗[ℤ] F.obj X)
  map f := (ModuleCat.semilinearMapAddEquiv (R.map f).hom _ _)
    (tensorPresheafRestrict R F f)
  map_id X := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (tensorPresheafRestrict_id R F)
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (tensorPresheafRestrict_comp R F f g)

/-- The restriction map of `R ⊗ F` on elementary tensors. -/
lemma tensorPresheaf_map_tmul (F : Dᵒᵖ ⥤ Ab.{max u t})
    {X Y : Dᵒᵖ} (f : X ⟶ Y) (r : R.obj X) (x : F.obj X) :
    (tensorPresheaf R F).map f (r ⊗ₜ[ℤ] x) = R.map f r ⊗ₜ[ℤ] F.map f x :=
  TensorProduct.map_tmul _ _ _ _

/-- The morphism `R ⊗ F ⟶ R ⊗ G` that a morphism `F ⟶ G` induces. -/
def tensorPresheafMap {F G : Dᵒᵖ ⥤ Ab.{max u t}} (f : F ⟶ G) :
    tensorPresheaf R F ⟶ tensorPresheaf R G where
  app X := ModuleCat.ofHom (AlgebraTensorModule.map (LinearMap.id : R.obj X →ₗ[R.obj X] R.obj X)
    (f.app X).hom.toIntLinearMap)
  naturality {X Y} g := by
    apply ModuleCat.hom_ext
    apply TensorProduct.AlgebraTensorModule.ext
    intro r x
    exact congrArg (R.map g r ⊗ₜ[ℤ] ·) (NatTrans.naturality_apply f g x)

/-- The morphism `R ⊗ F ⟶ M` of presheaves of modules that a morphism `F ⟶ M` of presheaves of
abelian groups induces. -/
def tensorPresheafLift {F : Dᵒᵖ ⥤ Ab.{max u t}} {M : PresheafOfModules.{max u t} R}
    (f : F ⟶ M.presheaf) : tensorPresheaf R F ⟶ M where
  app X := ModuleCat.ofHom
    (X := (tensorPresheaf R F).obj X) (Y := M.obj X)
    (AlgebraTensorModule.lift
      (LinearMap.toSpanSingleton (R.obj X) (F.obj X →ₗ[ℤ] M.obj X)
        (f.app X).hom.toIntLinearMap))
  naturality {X Y} g := by
    apply ModuleCat.hom_ext
    apply TensorProduct.AlgebraTensorModule.ext
    intro r x
    exact (congrArg (R.map g r • ·) (NatTrans.naturality_apply f g x)).trans
      (M.map_smul g r (f.app X x : M.obj X)).symm

/-- The morphism `tensorPresheafLift` on elementary tensors. -/
lemma tensorPresheafLift_app_tmul {F : Dᵒᵖ ⥤ Ab.{max u t}}
    {M : PresheafOfModules.{max u t} R} (f : F ⟶ M.presheaf)
    (X : Dᵒᵖ) (r : R.obj X) (x : F.obj X) :
    (tensorPresheafLift R f).app X (r ⊗ₜ[ℤ] x) = r • f.app X x := rfl

/-- The morphism `F ⟶ R ⊗ F` given by `x ↦ 1 ⊗ x`. -/
def tensorPresheafUnit (F : Dᵒᵖ ⥤ Ab.{max u t}) :
    F ⟶ (tensorPresheaf R F).presheaf where
  app X := AddCommGrpCat.ofHom ((TensorProduct.mk ℤ (R.obj X) (F.obj X) 1).toAddMonoidHom)
  naturality {X Y} f := by
    ext x
    exact ((tensorPresheaf_map_tmul R F f 1 x).trans
      (congrArg (· ⊗ₜ[ℤ] F.map f x) (map_one (R.map f).hom))).symm

/-- The composition of `F ⟶ R ⊗ F` with the morphism that `f : F ⟶ M` induces is `f`. -/
lemma tensorPresheafUnit_comp_lift {F : Dᵒᵖ ⥤ Ab.{max u t}}
    {M : PresheafOfModules.{max u t} R} (f : F ⟶ M.presheaf) :
    tensorPresheafUnit R F ≫ (PresheafOfModules.toPresheaf R).map
      (tensorPresheafLift R f) = f := by
  ext X x
  exact (tensorPresheafLift_app_tmul R f X 1 x).trans (one_smul _ _)

/-- The morphism `F ⟶ R ⊗ F` is natural in `F`. -/
lemma tensorPresheafUnit_naturality {F G : Dᵒᵖ ⥤ Ab.{max u t}} (f : F ⟶ G) :
    f ≫ tensorPresheafUnit R G = tensorPresheafUnit R F ≫
      (PresheafOfModules.toPresheaf R).map (tensorPresheafMap R f) := by
  ext X x
  rfl

/-- The isomorphism between the morphisms `R ⊗ F ⟶ M` of presheaves of modules and the morphisms
`F ⟶ M` of presheaves of abelian groups. -/
def tensorPresheafHomAddEquiv (F : Dᵒᵖ ⥤ Ab.{max u t})
    (M : PresheafOfModules.{max u t} R) :
    (tensorPresheaf R F ⟶ M) ≃+ (F ⟶ M.presheaf) where
  toFun f := tensorPresheafUnit R F ≫ (PresheafOfModules.toPresheaf R).map f
  invFun := tensorPresheafLift R
  left_inv f := by
    ext1 X
    apply ModuleCat.hom_ext
    apply TensorProduct.AlgebraTensorModule.ext
    intro r x
    exact ((f.app X).hom.map_smul r (1 ⊗ₜ[ℤ] x)).symm.trans
      (congrArg (fun a ↦ (f.app X).hom (a ⊗ₜ[ℤ] x)) (mul_one r))
  right_inv := tensorPresheafUnit_comp_lift R
  map_add' f g := by
    ext X x
    rfl

/-- The isomorphism `tensorPresheafHomAddEquiv` is natural in the presheaf of abelian groups. -/
lemma tensorPresheafHomAddEquiv_map_comp {F G : Dᵒᵖ ⥤ Ab.{max u t}} (p : F ⟶ G)
    {M : PresheafOfModules.{max u t} R} (h : tensorPresheaf R G ⟶ M) :
    tensorPresheafHomAddEquiv R F M (tensorPresheafMap R p ≫ h) =
      p ≫ tensorPresheafHomAddEquiv R G M h := by
  ext X x
  rfl

/-- Morphisms of presheaves of modules from `R ⊗ F` to `M` are morphisms of presheaves of abelian
groups from `F` to `M`, naturally in `M`. -/
def tensorPresheafCoyonedaIso (F : Dᵒᵖ ⥤ Ab.{max u t}) :
    preadditiveCoyoneda.obj (op (tensorPresheaf R F)) ≅
      PresheafOfModules.toPresheaf R ⋙ preadditiveCoyoneda.obj (op F) :=
  NatIso.ofComponents (fun M ↦ (tensorPresheafHomAddEquiv R F M).toAddCommGrpIso)
    (fun _ ↦ by ext; rfl)

end PresheafOfModules
