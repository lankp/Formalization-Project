/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorStalkRingedSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.Topology.Sheaves.Sheafify
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace

/-!
# The stalk of a tensor product of sheaves of modules

## Main definitions

* `DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk`: the stalk `𝒪_{X, x}`.
* `DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk`: the stalk `F_x` as an abelian group.
* `DCAG.SheafOfModules.TensorStalkRingedSpace.stalkMapL`: the linear map `F_x → F'_x` of a morphism.
* `DCAG.SheafOfModules.TensorStalkRingedSpace.tensorStalkIso`: the isomorphism `(F ⊗ G)_x ≅ F_x ⊗
  G_x`.

## Main results

* `DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule`: the structure of `𝒪_{X, x}`-module on
  `F_x`.
* `DCAG.SheafOfModules.TensorStalkRingedSpace.tensorStalkIso_germ`: the isomorphism `tensorStalkIso`
  sends the germ of `m ⊗ n` to `m_x ⊗ n_x`.
* `DCAG.SheafOfModules.TensorStalkRingedSpace.tensorStalkIso_natural`: the isomorphism
  `tensorStalkIso` is natural in `F` and `G`.

## References

* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
-/

@[expose] public section

attribute [local implicit_reducible] PresheafOfModules.presheaf
  PresheafOfModules.tensorObj PresheafOfModules.tensorHom
  AlgebraicGeometry.SheafedSpace.sheaf
  TopCat.Sheaf
  PresheafOfModules.ofPresheaf ModuleCat.restrictScalars
  TopologicalSpace.OpenNhds TopologicalSpace.OpenNhds.inclusion

open CategoryTheory TensorProduct

namespace DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

variable (X : AlgebraicGeometry.RingedSpace.{u, u})

/-! ### The structure sheaf as a presheaf/sheaf of rings. -/

/-- The structure sheaf as a presheaf of rings. -/
noncomputable abbrev O : (TopologicalSpace.Opens X.carrier)ᵒᵖ ⥤ RingCat.{u} :=
  X.presheaf ⋙ forget₂ CommRingCat RingCat

/-- The topology of the open coverings of `X`. -/
abbrev JX : GrothendieckTopology (TopologicalSpace.Opens X.carrier) :=
  Opens.grothendieckTopology X.carrier

/-! ### Stalks at a point `x`. -/

/-- The stalk `𝒪_{X, x}`. -/
noncomputable abbrev ringStalk (x : X.carrier) : CommRingCat.{u} := X.presheaf.stalk x

/-- The homomorphism `𝒪_X(U) → 𝒪_{X, x}` of the germ. -/
noncomputable def ringGerm (x : X.carrier) (U : TopologicalSpace.Opens X.carrier) (h : x ∈ U) :
    X.presheaf.obj (Opposite.op U) →+* (ringStalk X x) :=
  (X.presheaf.germ U x h).hom

/-- The stalk `F_x` as an abelian group. -/
noncomputable abbrev grpStalk (F : PresheafOfModules.{u} (O X)) (x : X.carrier) :
    AddCommGrpCat.{u} :=
  TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := X.carrier) F.presheaf x

/-- The homomorphism `F(U) → F_x` of the germ. -/
noncomputable def grpGerm (F : PresheafOfModules.{u} (O X)) (x : X.carrier)
    (U : TopologicalSpace.Opens X.carrier) (h : x ∈ U) :
    F.obj (Opposite.op U) →+ (grpStalk X F x) :=
  (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X.carrier) F.presheaf U x h).hom

/-- The homomorphism of groups `F_x → F'_x` of a morphism. -/
noncomputable def stalkMap (F F' : PresheafOfModules.{u} (O X)) (φ : F ⟶ F') (x : X.carrier) :
    (grpStalk X F x) →+ (grpStalk X F' x) :=
  ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
    ((PresheafOfModules.toPresheaf (O X)).map φ)).hom

/-- The structure of `𝒪_{X, x}`-module on `F_x`. -/
noncomputable instance stalkModule (F : PresheafOfModules.{u} (O X)) (x : X.carrier) :
    Module (ringStalk X x) (grpStalk X F x) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := X.presheaf) F x

/-- The germ of `r • m` is the product of the germs. -/
theorem stalkModule_germ_smul (F : PresheafOfModules.{u} (O X)) (x : X.carrier)
    (U : TopologicalSpace.Opens X.carrier) (hxU : x ∈ U)
    (r : X.presheaf.obj (Opposite.op U)) (m : F.obj (Opposite.op U)) :
    grpGerm X F x U hxU (r • m)
      = (ringGerm X x U hxU r) • grpGerm X F x U hxU m :=
  PresheafOfModules.germ_smul (R := X.presheaf) F x U hxU r m

/-- The germ of the restriction of a section of `𝒪_X` is that of the section. -/
private theorem ringGerm_map (x : X.carrier) {U V : TopologicalSpace.Opens X.carrier}
    (i : U ⟶ V) (hxU : x ∈ U) (hxV : x ∈ V) (s : X.presheaf.obj (Opposite.op V)) :
    ringGerm X x U hxU ((X.presheaf.map i.op).hom s) = ringGerm X x V hxV s :=
  TopCat.Presheaf.germ_res_apply X.presheaf i x hxU s

/-- The germ of the restriction of a section of `F` is that of the section. -/
private theorem grpGerm_map (F : PresheafOfModules.{u} (O X)) (x : X.carrier)
    {U V : TopologicalSpace.Opens X.carrier} (i : U ⟶ V) (hxU : x ∈ U) (hxV : x ∈ V)
    (s : F.obj (Opposite.op V)) :
    grpGerm X F x U hxU ((F.map i.op).hom s) = grpGerm X F x V hxV s :=
  TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u}) F.presheaf i x hxU s

/-! ### The presheaf tensor product `U ↦ F(U) ⊗_{O_X(U)} G(U)` (Tag 01CA). -/

/-- The sheafification of presheaves of modules. -/
noncomputable def sheafifyFunctor :
    PresheafOfModules.{u} (O X) ⥤ SheafOfModules.{u} (structureSheafRing X) :=
  PresheafOfModules.sheafification (R := structureSheafRing X) (𝟙 (structureSheafRing X).obj)

/-- The morphism from a presheaf of modules to its sheafification. -/
noncomputable def sheafifyUnit (M : PresheafOfModules.{u} (O X)) :
    M ⟶ (SheafOfModules.forget (structureSheafRing X) ⋙
          PresheafOfModules.restrictScalars (𝟙 (structureSheafRing X).obj)).obj
        ((sheafifyFunctor X).obj M) :=
  (PresheafOfModules.sheafificationAdjunction (R := structureSheafRing X)
    (𝟙 (structureSheafRing X).obj)).unit.app M

attribute [local implicit_reducible] sheafifyFunctor sheafifyUnit

/-- The map `F(U) ⊗ G(U) → (F ⊗ G)(U)`. -/
noncomputable def toTensorSheafSection (F G : SheafOfModules.{u} (structureSheafRing X))
    (U : (TopologicalSpace.Opens X.carrier)ᵒᵖ) :
    TensorProduct (X.presheaf.obj U) (F.val.obj U) (G.val.obj U) →
      ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj F).obj G)).val.obj U :=
  fun t ↦ (((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
    (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).unit.app
      (PresheafOfModules.tensorObj (O := X.presheaf) F.val G.val)).app U).hom t

/-! ### Functoriality: the canonical induced morphism `φ ⊗ ψ`. -/

/-- The tensor product of morphisms is compatible with composition. -/
theorem tensorSheafMap_comp {A B C D E F : SheafOfModules.{u} (structureSheafRing X)}
    (f : A ⟶ B) (g : B ⟶ C) (h : D ⟶ E) (i : E ⟶ F) :
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}))).map ((f, h) : (_, _) ⟶ (_, _))) ≫
      ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}))).map ((g, i) : (_, _) ⟶ (_, _))) =
      ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}))).map
        (((f ≫ g), (h ≫ i)) : (_, _) ⟶ (_, _)))  := by
  exact ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}))).map_comp
    ((f, h) : (A, D) ⟶ (B, E)) ((g, i) : (B, E) ⟶ (C, F))).symm

/-! ### Statement 1: the stalk of a tensor product (canonical isomorphism). -/

/-- The homomorphism `stalkMap` is linear. -/
lemma stalkMap_map_smul (F F' : PresheafOfModules.{u} (O X)) (φ : F ⟶ F') (x : X.carrier)
    (r : ringStalk X x) (m : grpStalk X F x) :
    stalkMap X F F' φ x (r • m) = r • stalkMap X F F' φ x m := by
  obtain ⟨Ur, hUr, sr, hsr⟩ := X.presheaf.exists_germ_eq r
  obtain ⟨Um, hUm, sm, hsm⟩ :=
    TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{u}) (X := X.carrier) F.presheaf m
  set U : TopologicalSpace.Opens X.carrier := Ur ⊓ Um with hUdef
  set hxU : x ∈ U := ⟨hUr, hUm⟩ with hxUmem
  set iUr : U ⟶ Ur := homOfLE inf_le_left with hiUr
  set iUm : U ⟶ Um := homOfLE inf_le_right with hiUm
  set rU : X.presheaf.obj (Opposite.op U) := (X.presheaf.map iUr.op).hom sr with hrU
  set mU : F.obj (Opposite.op U) := (F.map iUm.op).hom sm with hmU
  have hgr : ringGerm X x U hxU rU = r := (ringGerm_map X x iUr hxU hUr sr).trans hsr
  have hgm : grpGerm X F x U hxU mU = m := (grpGerm_map X F x iUm hxU hUm sm).trans hsm
  rw [← hgr, ← hgm]
  rw [← stalkModule_germ_smul X F x U hxU rU mU]
  have hnat : ∀ (s : F.obj (Opposite.op U)),
      stalkMap X F F' φ x (grpGerm X F x U hxU s)
        = grpGerm X F' x U hxU ((φ.app (Opposite.op U)).hom s) := by
    intro s
    exact TopCat.Presheaf.stalkFunctor_map_germ_apply' U x hxU
      ((PresheafOfModules.toPresheaf (O X)).map φ) s
  rw [hnat (rU • mU), hnat mU]
  have hφ : (φ.app (Opposite.op U)).hom (rU • mU)
      = rU • (φ.app (Opposite.op U)).hom mU := (φ.app (Opposite.op U)).hom.map_smul rU mU
  rw [hφ]
  rw [stalkModule_germ_smul X F' x U hxU rU ((φ.app (Opposite.op U)).hom mU), hgr]

/-- The linear map `F_x → F'_x` of a morphism. -/
noncomputable def stalkMapL (F F' : PresheafOfModules.{u} (O X)) (φ : F ⟶ F') (x : X.carrier) :
    (grpStalk X F x) →ₗ[ringStalk X x] (grpStalk X F' x) where
  toFun := stalkMap X F F' φ x
  map_add' := (stalkMap X F F' φ x).map_add
  map_smul' := stalkMap_map_smul X F F' φ x

/-- The linear map `stalkMapL` is `stalkMap` on groups. -/
@[simp] lemma stalkMapL_toAddMonoidHom (F F' : PresheafOfModules.{u} (O X)) (φ : F ⟶ F')
    (x : X.carrier) :
    (stalkMapL X F F' φ x).toAddMonoidHom = stalkMap X F F' φ x := rfl

/-- The linear map `stalkMapL` sends the germ of a section to that of its image. -/
lemma stalkMapL_germ {F F' : PresheafOfModules.{u} (O X)} (φ : F ⟶ F') (x : X.carrier)
    (U : TopologicalSpace.Opens X.carrier) (hxU : x ∈ U) (t : F.obj (.op U)) :
    stalkMapL X F F' φ x (grpGerm X F x U hxU t) = grpGerm X F' x U hxU ((φ.app (.op U)).hom t) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply' U x hxU
    ((PresheafOfModules.toPresheaf (O X)).map φ) t

section TensorSheafStalkIso

/-- The morphism from a presheaf of modules to its sheafification is an isomorphism on stalks. -/
lemma stalkMap_sheafifyUnit_isIso (x : X.carrier)
    (P : PresheafOfModules.{u} (O X)) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((PresheafOfModules.toPresheaf (O X)).map (sheafifyUnit X P))) := by
  rw [sheafifyUnit, PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app]
  exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} P.presheaf

/-- The statement of `stalkMap_sheafifyUnit_isIso` for
`DCAG.SheafOfModules.Tensor.sheafificationAdjunction`. -/
private lemma stalkMap_sheafificationAdjunction_unit_isIso (x : X.carrier)
    (P : PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((PresheafOfModules.toPresheaf (DCAG.SheafOfModules.Tensor.ringSheaf
          (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj).map
        ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
          (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).unit.app P))) := by
  rw [← DCAG.SheafOfModules.Tensor.unit_comp_sheafificationIso_hom_app, Functor.map_comp,
    Functor.map_comp]
  exact IsIso.comp_isIso' (stalkMap_sheafifyUnit_isIso X x P) inferInstance

end TensorSheafStalkIso

/-- The stalk of `F ⊗ G` is that of the presheaf tensor product. -/
theorem exists_tensorSheafStalkIso (x : X.carrier)
    (F G : SheafOfModules.{u} (structureSheafRing X)) :
    letI := stalkModule X
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj F).obj G).val x
    ∃ θ : (grpStalk X ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ :
        Sheaf (JX X) CommRingCat.{u})).obj F).obj G)).val x) ≃ₗ[ringStalk X x]
        (grpStalk X ((PresheafOfModules.tensorObj (O := X.presheaf) F.val G.val)) x),
      ∀ (U : TopologicalSpace.Opens X.carrier) (hxU : x ∈ U)
        (t : ((PresheafOfModules.tensorObj (O := X.presheaf) F.val G.val)).obj (Opposite.op U)),
        θ (grpGerm X ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj F).obj G)).val x U hxU
            (toTensorSheafSection X F G (Opposite.op U) t))
          = grpGerm X ((PresheafOfModules.tensorObj (O := X.presheaf) F.val G.val)) x U hxU t := by
  let S : Sheaf (JX X) CommRingCat.{u} := ⟨X.presheaf, X.IsSheaf⟩
  let P := PresheafOfModules.tensorObj (O := X.presheaf) F.val G.val
  let T := (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} S).obj F).obj G).val
  let := stalkModule X T x
  let η : P ⟶ T := (DCAG.SheafOfModules.Tensor.sheafificationAdjunction S).unit.app P
  have : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((PresheafOfModules.toPresheaf (O X)).map η)) :=
    stalkMap_sheafificationAdjunction_unit_isIso X x P
  let e := LinearEquiv.ofBijective (stalkMapL X P T η x)
    (ConcreteCategory.bijective_of_isIso (C := AddCommGrpCat.{u})
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((PresheafOfModules.toPresheaf (O X)).map η)))
  exact ⟨e.symm, fun U hxU t ↦
    (LinearEquiv.symm_apply_eq e).2 (stalkMapL_germ X η x U hxU t).symm⟩

section PhiProbe

open TopologicalSpace

/-- The homomorphism `F(U) ⊗ G(U) → F_x ⊗ G_x`. -/
noncomputable def phiLeg (x : X.carrier) (F G : PresheafOfModules.{u} (O X))
    (U : TopologicalSpace.Opens X.carrier) (hxU : x ∈ U) :
    TensorProduct (X.presheaf.obj (Opposite.op U)) (F.obj (Opposite.op U)) (G.obj (Opposite.op U))
      →+ (grpStalk X F x ⊗[ringStalk X x] grpStalk X G x) :=
  TensorProduct.liftAddHom
    (R := X.presheaf.obj (Opposite.op U))
    { toFun := fun m ↦
        { toFun := fun n ↦
            (grpGerm X F x U hxU m) ⊗ₜ[ringStalk X x] (grpGerm X G x U hxU n)
          map_zero' := by simp
          map_add' := fun n₁ n₂ ↦ by simp [tmul_add] }
      map_zero' := by ext n; simp
      map_add' := fun m₁ m₂ ↦ by ext n; simp [add_tmul] }
    (by
      intro r m n
      change (grpGerm X F x U hxU (r • m)) ⊗ₜ[ringStalk X x] (grpGerm X G x U hxU n)
        = (grpGerm X F x U hxU m) ⊗ₜ[ringStalk X x] (grpGerm X G x U hxU (r • n))
      rw [stalkModule_germ_smul X F x U hxU r m, stalkModule_germ_smul X G x U hxU r n]
      rw [TensorProduct.smul_tmul])

/-- The homomorphism `phiLeg` sends `m ⊗ n` to the tensor of the germs. -/
@[simp] lemma phiLeg_tmul (x : X.carrier) (F G : PresheafOfModules.{u} (O X))
    (U : TopologicalSpace.Opens X.carrier) (hxU : x ∈ U)
    (m : F.obj (Opposite.op U)) (n : G.obj (Opposite.op U)) :
    phiLeg X x F G U hxU (m ⊗ₜ[X.presheaf.obj (Opposite.op U)] n)
      = (grpGerm X F x U hxU m) ⊗ₜ[ringStalk X x] (grpGerm X G x U hxU n) :=
  rfl

/-- The homomorphisms `phiLeg`, as a cocone. -/
noncomputable def phiCocone (x : X.carrier) (F G : PresheafOfModules.{u} (O X)) :
    Limits.Cocone ((OpenNhds.inclusion x).op ⋙
      ((PresheafOfModules.tensorObj (O := X.presheaf) F G)).presheaf) where
  pt := AddCommGrpCat.of (grpStalk X F x ⊗[ringStalk X x] grpStalk X G x)
  ι :=
    { app := fun j ↦
        AddCommGrpCat.ofHom (phiLeg X x F G ((OpenNhds.inclusion x).obj j.unop) j.unop.2)
      naturality := by
        intro j k f
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro t
        change (phiLeg X x F G ((OpenNhds.inclusion x).obj k.unop) k.unop.2)
            ((((PresheafOfModules.tensorObj (O := X.presheaf) F G)).presheaf.map
              ((OpenNhds.inclusion x).op.map f)).hom t)
          = (phiLeg X x F G ((OpenNhds.inclusion x).obj j.unop) j.unop.2) t
        induction t using TensorProduct.inductionOn with
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
        | tmul m n =>
            change (grpGerm X F x ((OpenNhds.inclusion x).obj k.unop) k.unop.2)
                  ((F.map ((OpenNhds.inclusion x).op.map f)).hom m)
                ⊗ₜ[ringStalk X x]
                (grpGerm X G x ((OpenNhds.inclusion x).obj k.unop) k.unop.2)
                  ((G.map ((OpenNhds.inclusion x).op.map f)).hom n)
              = (grpGerm X F x ((OpenNhds.inclusion x).obj j.unop) j.unop.2 m)
                ⊗ₜ[ringStalk X x]
                (grpGerm X G x ((OpenNhds.inclusion x).obj j.unop) j.unop.2 n)
            congr 1
            · exact TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u}) F.presheaf
                ((OpenNhds.inclusion x).op.map f).unop x k.unop.2 m
            · exact TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u}) G.presheaf
                ((OpenNhds.inclusion x).op.map f).unop x k.unop.2 n }

end PhiProbe

section PhiProbe2
open TopologicalSpace

example (F : PresheafOfModules.{u} (O X)) (x : X.carrier)
    (U : TopologicalSpace.Opens X.carrier) (hxU : x ∈ U) :
    TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) F.presheaf U x hxU
      = Limits.colimit.ι ((OpenNhds.inclusion x).op ⋙ F.presheaf) (Opposite.op ⟨U, hxU⟩) := by
  rfl

/-- The homomorphism from the stalk of the presheaf tensor product to `F_x ⊗ G_x`. -/
noncomputable def phiHom (x : X.carrier) (F G : PresheafOfModules.{u} (O X)) :
    grpStalk X ((PresheafOfModules.tensorObj (O := X.presheaf) F G)) x
      →+ (grpStalk X F x ⊗[ringStalk X x] grpStalk X G x) :=
  (Limits.colimit.desc _ (phiCocone X x F G)).hom

/-- The homomorphism `phiHom` on a germ. -/
lemma phiHom_germ (x : X.carrier) (F G : PresheafOfModules.{u} (O X))
    (U : TopologicalSpace.Opens X.carrier) (hxU : x ∈ U)
    (t : TensorProduct (X.presheaf.obj (Opposite.op U)) (F.obj (Opposite.op U))
      (G.obj (Opposite.op U))) :
    phiHom X x F G (grpGerm X ((PresheafOfModules.tensorObj (O := X.presheaf) F G)) x U hxU t)
      = phiLeg X x F G U hxU t := by
  have h := Limits.colimit.ι_desc (phiCocone X x F G) (Opposite.op (⟨U, hxU⟩ : OpenNhds x))
  have h2 := congrArg (fun (m : _ ⟶ _) ↦ (ConcreteCategory.hom m) t) h
  exact h2

end PhiProbe2

section PsiProbe
open TopologicalSpace

/-- Two successive restrictions are one. -/
lemma restrictₛₗ_restrictₛₗ (F : PresheafOfModules.{u} (O X))
    {U V W : TopologicalSpace.Opens X.carrier} (a : W ⟶ V) (b : V ⟶ U) (c : W ⟶ U)
    (m : F.obj (Opposite.op U)) :
    F.restrictₛₗ a.op (F.restrictₛₗ b.op m) = F.restrictₛₗ c.op m := by
  obtain rfl : c = a ≫ b := Subsingleton.elim _ _
  exact (ConcreteCategory.congr_hom (F.presheaf.map_comp b.op a.op) m).symm

/-- The germ of a tensor `m ⊗ n` is that of its restriction. -/
lemma grpGerm_tmul (x : X.carrier) (F G : PresheafOfModules.{u} (O X))
    {W W' : TopologicalSpace.Opens X.carrier} (i : W ⟶ W') (hxW : x ∈ W)
    {m' : F.obj (Opposite.op W')} {n' : G.obj (Opposite.op W')}
    {m : F.obj (Opposite.op W)} {n : G.obj (Opposite.op W)}
    (hm : F.restrictₛₗ i.op m' = m) (hn : G.restrictₛₗ i.op n' = n) :
    grpGerm X (PresheafOfModules.tensorObj (O := X.presheaf) F G) x W hxW
        (m ⊗ₜ[X.presheaf.obj (Opposite.op W)] n) =
      grpGerm X (PresheafOfModules.tensorObj (O := X.presheaf) F G) x W' (leOfHom i hxW)
        (m' ⊗ₜ[X.presheaf.obj (Opposite.op W')] n') := by
  subst hm hn
  exact grpGerm_map X (PresheafOfModules.tensorObj (O := X.presheaf) F G) x i hxW _
    (m' ⊗ₜ[X.presheaf.obj (Opposite.op W')] n')

/-- The homomorphism from `G(V)` to the stalk of the presheaf tensor product that sends `n` to the
germ of `m ⊗ n`, for a section `m` of `F`. -/
noncomputable def psiInnerLeg (x : X.carrier) (F G : PresheafOfModules.{u} (O X))
    (U : TopologicalSpace.Opens X.carrier) (hxU : x ∈ U) (m : F.obj (Opposite.op U))
    (V : TopologicalSpace.Opens X.carrier) (hxV : x ∈ V) :
    G.obj (Opposite.op V) →+
      grpStalk X ((PresheafOfModules.tensorObj (O := X.presheaf) F G)) x where
  toFun n := grpGerm X ((PresheafOfModules.tensorObj (O := X.presheaf) F G)) x (U ⊓ V)
    (TopologicalSpace.Opens.mem_inf.mpr ⟨hxU, hxV⟩)
    (((F.restrictₛₗ (homOfLE inf_le_left).op) m)
      ⊗ₜ[X.presheaf.obj (Opposite.op (U ⊓ V))]
      ((G.restrictₛₗ (homOfLE inf_le_right).op) n))
  map_zero' := by
    rw [map_zero, TensorProduct.tmul_zero, map_zero]
  map_add' n₁ n₂ := by
    rw [map_add, TensorProduct.tmul_add, map_add]

/-- The homomorphisms `psiInnerLeg`, as a cocone. -/
noncomputable def psiInnerCocone (x : X.carrier) (F G : PresheafOfModules.{u} (O X))
    (U : TopologicalSpace.Opens X.carrier) (hxU : x ∈ U) (m : F.obj (Opposite.op U)) :
    Limits.Cocone ((OpenNhds.inclusion x).op ⋙ G.presheaf) where
  pt := AddCommGrpCat.of (grpStalk X ((PresheafOfModules.tensorObj (O := X.presheaf) F G)) x)
  ι :=
    { app := fun j ↦
        AddCommGrpCat.ofHom (psiInnerLeg X x F G U hxU m ((OpenNhds.inclusion x).obj j.unop)
            j.unop.2)
      naturality := by
        intro j k g
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro n
        let i := (OpenNhds.inclusion x).map g.unop
        exact grpGerm_tmul X x F G (homOfLE (inf_le_inf_left U (leOfHom i))) ⟨hxU, k.unop.2⟩
          (restrictₛₗ_restrictₛₗ X F _ _ _ m)
          ((restrictₛₗ_restrictₛₗ X G _ _ (homOfLE inf_le_right ≫ i) n).trans
            (restrictₛₗ_restrictₛₗ X G _ _ _ n).symm) }

/-- The homomorphism from `G_x` to the stalk of the presheaf tensor product of a section `m` of `F`.
-/
noncomputable def psiInnerHom (x : X.carrier) (F G : PresheafOfModules.{u} (O X))
    (U : TopologicalSpace.Opens X.carrier) (hxU : x ∈ U) (m : F.obj (Opposite.op U)) :
    grpStalk X G x →+ grpStalk X ((PresheafOfModules.tensorObj (O := X.presheaf) F G)) x :=
  (Limits.colimit.desc _ (psiInnerCocone X x F G U hxU m)).hom

/-- The homomorphism `psiInnerHom` on a germ. -/
lemma psiInnerHom_germ (x : X.carrier) (F G : PresheafOfModules.{u} (O X))
    (U : TopologicalSpace.Opens X.carrier) (hxU : x ∈ U) (m : F.obj (Opposite.op U))
    (V : TopologicalSpace.Opens X.carrier) (hxV : x ∈ V) (n : G.obj (Opposite.op V)) :
    psiInnerHom X x F G U hxU m (grpGerm X G x V hxV n)
      = grpGerm X ((PresheafOfModules.tensorObj (O := X.presheaf) F G)) x (U ⊓ V)
        (TopologicalSpace.Opens.mem_inf.mpr ⟨hxU, hxV⟩)
        (((F.restrictₛₗ (homOfLE inf_le_left).op) m)
          ⊗ₜ[X.presheaf.obj (Opposite.op (U ⊓ V))]
          ((G.restrictₛₗ (homOfLE inf_le_right).op) n)) := by
  have h := Limits.colimit.ι_desc (psiInnerCocone X x F G U hxU m)
    (Opposite.op (⟨V, hxV⟩ : OpenNhds x))
  have h2 := congrArg (fun (q : _ ⟶ _) ↦ (ConcreteCategory.hom q) n) h
  exact h2

/-- The homomorphism `m ↦ psiInnerHom m` on `F(U)`. -/
noncomputable def psiOuterLeg (x : X.carrier) (F G : PresheafOfModules.{u} (O X))
    (U : TopologicalSpace.Opens X.carrier) (hxU : x ∈ U) :
    F.obj (Opposite.op U) →+ (grpStalk X G x →+
        grpStalk X ((PresheafOfModules.tensorObj (O := X.presheaf) F G)) x) where
  toFun m := psiInnerHom X x F G U hxU m
  map_zero' := by
    apply AddMonoidHom.ext
    intro q
    obtain ⟨V, hxV, n, rfl⟩ :=
      TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{u}) (X := X.carrier) G.presheaf q
    change psiInnerHom X x F G U hxU 0 (grpGerm X G x V hxV n) = 0
    rw [psiInnerHom_germ]
    rw [map_zero, TensorProduct.zero_tmul, map_zero]
  map_add' m₁ m₂ := by
    apply AddMonoidHom.ext
    intro q
    obtain ⟨V, hxV, n, rfl⟩ :=
      TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{u}) (X := X.carrier) G.presheaf q
    change psiInnerHom X x F G U hxU (m₁ + m₂) (grpGerm X G x V hxV n)
      = psiInnerHom X x F G U hxU m₁ (grpGerm X G x V hxV n)
        + psiInnerHom X x F G U hxU m₂ (grpGerm X G x V hxV n)
    rw [psiInnerHom_germ, psiInnerHom_germ, psiInnerHom_germ]
    rw [map_add, TensorProduct.add_tmul, map_add]

/-- The homomorphisms `psiOuterLeg`, as a cocone. -/
noncomputable def psiOuterCocone (x : X.carrier) (F G : PresheafOfModules.{u} (O X)) :
    Limits.Cocone ((OpenNhds.inclusion x).op ⋙ F.presheaf) where
  pt := AddCommGrpCat.of (grpStalk X G x →+
      grpStalk X ((PresheafOfModules.tensorObj (O := X.presheaf) F G)) x)
  ι :=
    { app := fun j ↦
        AddCommGrpCat.ofHom (psiOuterLeg X x F G ((OpenNhds.inclusion x).obj j.unop) j.unop.2)
      naturality := by
        intro j k f
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro m
        let i := (OpenNhds.inclusion x).map f.unop
        apply AddMonoidHom.ext
        intro q
        obtain ⟨V, hxV, n, rfl⟩ :=
          TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{u}) (X := X.carrier) G.presheaf q
        refine (psiInnerHom_germ X x F G _ k.unop.2 (F.restrictₛₗ i.op m) V hxV n).trans
          (Eq.trans ?_ (psiInnerHom_germ X x F G _ j.unop.2 m V hxV n).symm)
        exact grpGerm_tmul X x F G (homOfLE (inf_le_inf_right V (leOfHom i))) ⟨k.unop.2, hxV⟩
          ((restrictₛₗ_restrictₛₗ X F _ _ (homOfLE inf_le_left ≫ i) m).trans
            (restrictₛₗ_restrictₛₗ X F _ _ _ m).symm)
          (restrictₛₗ_restrictₛₗ X G _ _ _ n) }

/-- The biadditive map from `F_x × G_x` to the stalk of the presheaf tensor product. -/
noncomputable def psiBiAdd (x : X.carrier) (F G : PresheafOfModules.{u} (O X)) :
    grpStalk X F x →+ (grpStalk X G x →+
        grpStalk X ((PresheafOfModules.tensorObj (O := X.presheaf) F G)) x) :=
  (Limits.colimit.desc _ (psiOuterCocone X x F G)).hom

/-- The map `psiBiAdd` on a germ of `F`. -/
lemma psiBiAdd_germ (x : X.carrier) (F G : PresheafOfModules.{u} (O X))
    (U : TopologicalSpace.Opens X.carrier) (hxU : x ∈ U) (m : F.obj (Opposite.op U)) :
    psiBiAdd X x F G (grpGerm X F x U hxU m) = psiInnerHom X x F G U hxU m := by
  have h := Limits.colimit.ι_desc (psiOuterCocone X x F G)
    (Opposite.op (⟨U, hxU⟩ : OpenNhds x))
  have h2 := congrArg (fun (q : _ ⟶ _) ↦ (ConcreteCategory.hom q) m) h
  exact h2

/-- The map `psiBiAdd` on two germs. -/
lemma psiBiAdd_germ_germ (x : X.carrier) (F G : PresheafOfModules.{u} (O X))
    (U : TopologicalSpace.Opens X.carrier) (hxU : x ∈ U) (m : F.obj (Opposite.op U))
    (V : TopologicalSpace.Opens X.carrier) (hxV : x ∈ V) (n : G.obj (Opposite.op V)) :
    psiBiAdd X x F G (grpGerm X F x U hxU m) (grpGerm X G x V hxV n)
      = grpGerm X ((PresheafOfModules.tensorObj (O := X.presheaf) F G)) x (U ⊓ V)
        (TopologicalSpace.Opens.mem_inf.mpr ⟨hxU, hxV⟩)
        (((F.restrictₛₗ (homOfLE inf_le_left).op) m)
          ⊗ₜ[X.presheaf.obj (Opposite.op (U ⊓ V))]
          ((G.restrictₛₗ (homOfLE inf_le_right).op) n)) := by
  rw [psiBiAdd_germ, psiInnerHom_germ]

/-- A germ of `𝒪_X`, one of `F` and one of `G` come from sections over one open set. -/
lemma exists_germs (x : X.carrier) (F G : PresheafOfModules.{u} (O X))
    (r : ringStalk X x) (p : grpStalk X F x) (q : grpStalk X G x) :
    ∃ (U : TopologicalSpace.Opens X.carrier) (hxU : x ∈ U) (rU : X.presheaf.obj (Opposite.op U))
      (mU : F.obj (Opposite.op U)) (nU : G.obj (Opposite.op U)),
      ringGerm X x U hxU rU = r ∧ grpGerm X F x U hxU mU = p ∧ grpGerm X G x U hxU nU = q := by
  obtain ⟨Ur, hUr, sr, hsr⟩ := X.presheaf.exists_germ_eq r
  obtain ⟨Um, hUm, sm, hsm⟩ :=
    TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{u}) (X := X.carrier) F.presheaf p
  obtain ⟨Un, hUn, sn, hsn⟩ :=
    TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{u}) (X := X.carrier) G.presheaf q
  exact ⟨Ur ⊓ Um ⊓ Un, ⟨⟨hUr, hUm⟩, hUn⟩, _, _, _,
    (ringGerm_map X x (homOfLE (inf_le_left.trans inf_le_left)) _ hUr sr).trans hsr,
    (grpGerm_map X F x (homOfLE (inf_le_left.trans inf_le_right)) _ hUm sm).trans hsm,
    (grpGerm_map X G x (homOfLE inf_le_right) _ hUn sn).trans hsn⟩

/-- The map `psiBiAdd` satisfies `B(r p, q) = B(p, r q)`. -/
lemma psiBiAdd_balance (x : X.carrier) (F G : PresheafOfModules.{u} (O X))
    (r : ringStalk X x) (p : grpStalk X F x) (q : grpStalk X G x) :
    psiBiAdd X x F G (r • p) q = psiBiAdd X x F G p (r • q) := by
  obtain ⟨U, hxU, rU, mU, nU, rfl, rfl, rfl⟩ := exists_germs X x F G r p q
  rw [← stalkModule_germ_smul X F x U hxU rU mU, ← stalkModule_germ_smul X G x U hxU rU nU]
  rw [psiBiAdd_germ_germ, psiBiAdd_germ_germ]
  congr 1
  rw [map_smulₛₗ, map_smulₛₗ]
  change ((X.presheaf.map (homOfLE inf_le_left).op).hom rU
        • (F.restrictₛₗ (homOfLE inf_le_left).op) mU)
        ⊗ₜ[X.presheaf.obj (Opposite.op (U ⊓ U))]
        ((G.restrictₛₗ (homOfLE inf_le_right).op) nU)
      = ((F.restrictₛₗ (homOfLE inf_le_left).op) mU)
        ⊗ₜ[X.presheaf.obj (Opposite.op (U ⊓ U))]
        ((X.presheaf.map (homOfLE inf_le_right).op).hom rU
          • (G.restrictₛₗ (homOfLE inf_le_right).op) nU)
  rw [show (X.presheaf.map (homOfLE inf_le_left).op).hom rU
      = (X.presheaf.map (homOfLE inf_le_right).op).hom rU from by
        congr 2]
  rw [TensorProduct.smul_tmul]

/-- The homomorphism from `F_x ⊗ G_x` to the stalk of the presheaf tensor product. -/
noncomputable def psiHom (x : X.carrier) (F G : PresheafOfModules.{u} (O X)) :
    (grpStalk X F x ⊗[ringStalk X x] grpStalk X G x)
      →+ grpStalk X ((PresheafOfModules.tensorObj (O := X.presheaf) F G)) x :=
  TensorProduct.liftAddHom (psiBiAdd X x F G) (psiBiAdd_balance X x F G)

/-- The homomorphism `psiHom` on a tensor. -/
@[simp] lemma psiHom_tmul (x : X.carrier) (F G : PresheafOfModules.{u} (O X))
    (p : grpStalk X F x) (q : grpStalk X G x) :
    psiHom X x F G (p ⊗ₜ[ringStalk X x] q) = psiBiAdd X x F G p q :=
  rfl

/-- The homomorphism `psiHom` sends the tensor of the germs of `m` and `n` to the germ of `m ⊗ n`.
-/
lemma psiHom_germ_tmul (x : X.carrier) (F G : PresheafOfModules.{u} (O X))
    (U : TopologicalSpace.Opens X.carrier) (hxU : x ∈ U)
    (m : F.obj (Opposite.op U)) (n : G.obj (Opposite.op U)) :
    psiHom X x F G ((grpGerm X F x U hxU m) ⊗ₜ[ringStalk X x] (grpGerm X G x U hxU n))
      = grpGerm X ((PresheafOfModules.tensorObj (O := X.presheaf) F G)) x U hxU
        (m ⊗ₜ[X.presheaf.obj (Opposite.op U)] n) := by
  rw [psiHom_tmul, psiBiAdd_germ_germ]
  refine Eq.trans ?_ (TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u})
    ((PresheafOfModules.tensorObj (O := X.presheaf) F G)).presheaf
    (homOfLE inf_le_left) x ⟨hxU, hxU⟩
    (m ⊗ₜ[X.presheaf.obj (Opposite.op U)] n))
  congr 1

/-- The homomorphism `psiHom` is a left inverse of `phiHom`. -/
lemma psiHom_phiHom (x : X.carrier) (F G : PresheafOfModules.{u} (O X))
    (z : grpStalk X ((PresheafOfModules.tensorObj (O := X.presheaf) F G)) x) :
    psiHom X x F G (phiHom X x F G z) = z := by
  obtain ⟨U, hxU, t, rfl⟩ :=
    TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{u}) (X := X.carrier)
      ((PresheafOfModules.tensorObj (O := X.presheaf) F G)).presheaf z
  change psiHom X x F G (phiHom X x F G
      (grpGerm X ((PresheafOfModules.tensorObj (O := X.presheaf) F G)) x U hxU t))
    = grpGerm X ((PresheafOfModules.tensorObj (O := X.presheaf) F G)) x U hxU t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | tmul m n =>
      rw [phiHom_germ]
      exact (congrArg (psiHom X x F G) (phiLeg_tmul X x F G U hxU m n)).trans
        (psiHom_germ_tmul X x F G U hxU m n)

/-- The homomorphism `psiHom` is a right inverse of `phiHom`. -/
lemma phiHom_psiHom (x : X.carrier) (F G : PresheafOfModules.{u} (O X))
    (w : grpStalk X F x ⊗[ringStalk X x] grpStalk X G x) :
    phiHom X x F G (psiHom X x F G w) = w := by
  induction w using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul p q =>
      obtain ⟨Um, hUm, sm, rfl⟩ :=
        TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{u}) (X := X.carrier) F.presheaf p
      obtain ⟨Un, hUn, sn, rfl⟩ :=
        TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{u}) (X := X.carrier) G.presheaf q
      set U : TopologicalSpace.Opens X.carrier := Um ⊓ Un with hUdef
      have hxU : x ∈ U := ⟨hUm, hUn⟩
      set mU : F.obj (Opposite.op U) := (F.restrictₛₗ (homOfLE inf_le_left).op) sm with hmU
      set nU : G.obj (Opposite.op U) := (G.restrictₛₗ (homOfLE inf_le_right).op) sn with hnU
      have hgm : grpGerm X F x U hxU mU = grpGerm X F x Um hUm sm :=
        grpGerm_map X F x (homOfLE inf_le_left) hxU hUm sm
      have hgn : grpGerm X G x U hxU nU = grpGerm X G x Un hUn sn :=
        grpGerm_map X G x (homOfLE inf_le_right) hxU hUn sn
      change phiHom X x F G (psiHom X x F G
          ((grpGerm X F x Um hUm sm) ⊗ₜ[ringStalk X x] (grpGerm X G x Un hUn sn)))
        = (grpGerm X F x Um hUm sm) ⊗ₜ[ringStalk X x] (grpGerm X G x Un hUn sn)
      rw [← hgm, ← hgn, psiHom_germ_tmul, phiHom_germ, phiLeg_tmul]

/-- The homomorphism `phiLeg` is semilinear. -/
lemma phiLeg_smul (x : X.carrier) (F G : PresheafOfModules.{u} (O X))
    (U : TopologicalSpace.Opens X.carrier) (hxU : x ∈ U)
    (r : X.presheaf.obj (Opposite.op U))
    (t : TensorProduct (X.presheaf.obj (Opposite.op U)) (F.obj (Opposite.op U))
      (G.obj (Opposite.op U))) :
    phiLeg X x F G U hxU (r • t)
      = (ringGerm X x U hxU r) • phiLeg X x F G U hxU t := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [smul_add, map_add, map_add, smul_add, ha, hb]
  | tmul m n =>
      rw [TensorProduct.smul_tmul', phiLeg_tmul, phiLeg_tmul]
      rw [stalkModule_germ_smul X F x U hxU r m]
      rw [TensorProduct.smul_tmul']

/-- The homomorphism `phiHom` is linear. -/
lemma phiHom_smul (x : X.carrier) (F G : PresheafOfModules.{u} (O X))
    (r : ringStalk X x) (z : grpStalk X ((PresheafOfModules.tensorObj (O := X.presheaf) F G)) x) :
    phiHom X x F G (r • z) = r • phiHom X x F G z := by
  obtain ⟨Ur, hUr, sr, hsr⟩ := X.presheaf.exists_germ_eq r
  obtain ⟨Uz, hUz, sz, hsz⟩ :=
    TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{u}) (X := X.carrier)
      ((PresheafOfModules.tensorObj (O := X.presheaf) F G)).presheaf z
  set U : TopologicalSpace.Opens X.carrier := Ur ⊓ Uz with hUdef
  have hxU : x ∈ U := ⟨hUr, hUz⟩
  set rU : X.presheaf.obj (Opposite.op U) :=
    (X.presheaf.map (homOfLE inf_le_left).op).hom sr with hrU
  set tU : ((PresheafOfModules.tensorObj (O := X.presheaf) F G)).obj (Opposite.op U) :=
    (((PresheafOfModules.tensorObj (O := X.presheaf) F G)).map
      (homOfLE inf_le_right).op).hom sz with htU
  have hgr : ringGerm X x U hxU rU = r :=
    (ringGerm_map X x (homOfLE inf_le_left) hxU hUr sr).trans hsr
  have hgz : grpGerm X ((PresheafOfModules.tensorObj (O := X.presheaf) F G)) x U hxU tU = z :=
    (grpGerm_map X _ x (homOfLE inf_le_right) hxU hUz sz).trans hsz
  rw [← hgr, ← hgz]
  rw [← stalkModule_germ_smul X ((PresheafOfModules.tensorObj (O := X.presheaf) F G)) x U hxU rU tU]
  rw [phiHom_germ, phiHom_germ, phiLeg_smul]

end PsiProbe

/-- The stalk of the presheaf tensor product is `F_x ⊗ G_x`. -/
theorem exists_presheafTensorStalkIso (x : X.carrier)
    (F G : SheafOfModules.{u} (structureSheafRing X)) :
    ∃ Φ : (grpStalk X
        ((PresheafOfModules.tensorObj (O := X.presheaf) F.val G.val)) x) ≃ₗ[ringStalk X x]
        ((grpStalk X F.val x) ⊗[ringStalk X x] (grpStalk X G.val x)),
      ∀ (U : TopologicalSpace.Opens X.carrier) (hxU : x ∈ U)
        (m : F.val.obj (Opposite.op U)) (n : G.val.obj (Opposite.op U)),
        Φ (grpGerm X ((PresheafOfModules.tensorObj (O := X.presheaf) F.val G.val)) x U hxU
            (m ⊗ₜ[X.presheaf.obj (Opposite.op U)] n))
          = (grpGerm X F.val x U hxU m) ⊗ₜ[ringStalk X x] (grpGerm X G.val x U hxU n) := by
  refine ⟨{
      toFun := phiHom X x F.val G.val
      map_add' := (phiHom X x F.val G.val).map_add
      map_smul' := phiHom_smul X x F.val G.val
      invFun := psiHom X x F.val G.val
      left_inv := psiHom_phiHom X x F.val G.val
      right_inv := phiHom_psiHom X x F.val G.val }, ?_⟩
  intro U hxU m n
  change phiHom X x F.val G.val
      (grpGerm X ((PresheafOfModules.tensorObj (O := X.presheaf) F.val G.val)) x U hxU
        (m ⊗ₜ[X.presheaf.obj (Opposite.op U)] n))
    = (grpGerm X F.val x U hxU m) ⊗ₜ[ringStalk X x] (grpGerm X G.val x U hxU n)
  rw [phiHom_germ, phiLeg_tmul]

/-- There is an isomorphism `(F ⊗ G)_x ≅ F_x ⊗ G_x` that sends the germ of `m ⊗ n` to `m_x ⊗ n_x`.
-/
theorem exists_tensorStalkIso (x : X.carrier)
    (F G : SheafOfModules.{u} (structureSheafRing X)) :
    letI := stalkModule X
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj F).obj G).val x
    ∃ e : (grpStalk X ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ :
        Sheaf (JX X) CommRingCat.{u})).obj F).obj G)).val x) ≃ₗ[ringStalk X x]
        ((grpStalk X F.val x) ⊗[ringStalk X x] (grpStalk X G.val x)),
      ∀ (U : TopologicalSpace.Opens X.carrier) (hxU : x ∈ U)
        (m : F.val.obj (Opposite.op U)) (n : G.val.obj (Opposite.op U)),
        e (grpGerm X ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj F).obj G)).val x U hxU
            (toTensorSheafSection X F G (Opposite.op U)
              (m ⊗ₜ[X.presheaf.obj (Opposite.op U)] n)))
          = (grpGerm X F.val x U hxU m) ⊗ₜ[ringStalk X x] (grpGerm X G.val x U hxU n) := by
  obtain ⟨θ, hθ⟩ := exists_tensorSheafStalkIso X x F G
  obtain ⟨Φ, hΦ⟩ := exists_presheafTensorStalkIso X x F G
  refine ⟨θ.trans Φ, ?_⟩
  intro U hxU m n
  rw [LinearEquiv.trans_apply, hθ U hxU (m ⊗ₜ[X.presheaf.obj (Opposite.op U)] n), hΦ U hxU m n]

/-- The isomorphism `(F ⊗ G)_x ≅ F_x ⊗ G_x`. -/
@[stacks 01CB, sga "4 IV 13.5" "ringed spaces"]
noncomputable def tensorStalkIso (x : X.carrier)
    (F G : SheafOfModules.{u} (structureSheafRing X)) :
    letI := stalkModule X
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj F).obj G).val x
    (grpStalk X ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ :
        Sheaf (JX X) CommRingCat.{u})).obj F).obj G)).val x) ≃ₗ[ringStalk X x]
      ((grpStalk X F.val x) ⊗[ringStalk X x] (grpStalk X G.val x)) :=
  (exists_tensorStalkIso X x F G).choose

/-- The isomorphism `tensorStalkIso` sends the germ of `m ⊗ n` to `m_x ⊗ n_x`. -/
@[stacks 01CB "the value on germs"]
theorem tensorStalkIso_germ (x : X.carrier)
    (F G : SheafOfModules.{u} (structureSheafRing X))
    (U : TopologicalSpace.Opens X.carrier) (hxU : x ∈ U)
    (m : F.val.obj (Opposite.op U)) (n : G.val.obj (Opposite.op U)) :
    tensorStalkIso X x F G
        (grpGerm X ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj F).obj G)).val x U hxU
          (toTensorSheafSection X F G (Opposite.op U)
            (m ⊗ₜ[X.presheaf.obj (Opposite.op U)] n)))
      = (grpGerm X F.val x U hxU m) ⊗ₜ[ringStalk X x] (grpGerm X G.val x U hxU n) :=
  (exists_tensorStalkIso X x F G).choose_spec U hxU m n

/-- Two additive maps out of `(A ⊗ B)_x` are equal if they agree on the germs of tensors of
sections. -/
lemma addHom_ext_of_tensor_germ (A B : SheafOfModules.{u} (structureSheafRing X)) (x : X.carrier)
    {P : Type u} [AddCommGroup P]
    (l r : ↑(grpStalk X (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj A).obj B).val x) →+ P)
    (h : ∀ (U : TopologicalSpace.Opens X.carrier) (hx : x ∈ U)
      (m : A.val.obj (Opposite.op U)) (n : B.val.obj (Opposite.op U)),
      l (grpGerm X (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj A).obj B).val x U hx
          (toTensorSheafSection X A B (Opposite.op U) (m ⊗ₜ n))) =
        r (grpGerm X (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj A).obj B).val x U hx
          (toTensorSheafSection X A B (Opposite.op U) (m ⊗ₜ n)))) : l = r := by
  refine AddMonoidHom.ext fun t ↦ ?_
  obtain ⟨w, rfl⟩ : ∃ w, (tensorStalkIso X x A B).symm w = t :=
    ⟨tensorStalkIso X x A B t, (tensorStalkIso X x A B).symm_apply_apply t⟩
  induction w using TensorProduct.inductionOn with
  | add a b ha hb => simpa only [map_add] using congrArg₂ (· + ·) ha hb
  | tmul p q =>
      obtain ⟨U, hx, _, m, n, _, rfl, rfl⟩ := exists_germs X x A.val B.val 0 p q
      have e := (LinearEquiv.symm_apply_eq _).2 (tensorStalkIso_germ X x A B U hx m n).symm
      exact (congrArg l e).trans ((h U hx m n).trans (congrArg r e).symm)

/-- The morphism `φ ⊗ ψ` sends `m ⊗ n` to `φ(m) ⊗ ψ(n)`. -/
lemma tensorSheafMap_app_toTensorSheafSection
    (F G F' G' : SheafOfModules.{u} (structureSheafRing X))
    (φ : F ⟶ F') (ψ : G ⟶ G')
    (U : TopologicalSpace.Opens X.carrier)
    (m : F.val.obj (Opposite.op U)) (n : G.val.obj (Opposite.op U)) :
    ((((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}))).map
        ((φ, ψ) : (_, _) ⟶ (_, _)))).val.app (Opposite.op U)).hom
        (toTensorSheafSection X F G (Opposite.op U)
          (m ⊗ₜ[X.presheaf.obj (Opposite.op U)] n))
      = toTensorSheafSection X F' G' (Opposite.op U)
          ((φ.val.app (Opposite.op U)).hom m ⊗ₜ[X.presheaf.obj (Opposite.op U)]
            (ψ.val.app (Opposite.op U)).hom n) := by
  let sourceTensor := ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj F).obj G
  let targetTensor := ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj F').obj G'
  have tensorMap := DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map
    (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}) φ ψ
  have sectionMap := congrArg (fun morphism : sourceTensor ⟶ targetTensor ↦
    (morphism.val.app (Opposite.op U)).hom
      (toTensorSheafSection X F G (Opposite.op U)
        (m ⊗ₜ[X.presheaf.obj (Opposite.op U)] n))) tensorMap
  have hnat := (DCAG.SheafOfModules.Tensor.sheafificationAdjunction
    (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).unit.naturality
      (PresheafOfModules.tensorHom (O := X.presheaf) φ.val ψ.val)
  have happ := congrArg (fun α ↦ (PresheafOfModules.Hom.app α (Opposite.op U)).hom
      (m ⊗ₜ[X.presheaf.obj (Opposite.op U)] n)) hnat
  exact sectionMap.trans happ.symm
/-! ### Statement 2: functoriality (naturality) of the isomorphism. -/

/-- The isomorphism `tensorStalkIso` is natural in `F` and `G`. -/
@[stacks 01CB "functorial"]
theorem tensorStalkIso_natural (x : X.carrier)
    (F G F' G' : SheafOfModules.{u} (structureSheafRing X))
    (φ : F ⟶ F') (ψ : G ⟶ G') :
    letI := stalkModule X
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj F).obj G).val x
    letI := stalkModule X
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj F').obj G').val x
    (TensorProduct.map (stalkMapL X F.val F'.val φ.val x) (stalkMapL X G.val G'.val ψ.val x)).comp
        (tensorStalkIso X x F G).toLinearMap
      = (tensorStalkIso X x F' G').toLinearMap.comp
          (stalkMapL X ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj F).obj G)).val
      ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj F').obj G')).val
            (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}))).map
        ((φ, ψ) : (_, _) ⟶ (_, _)))).val x)  := by
  let S : Sheaf (JX X) CommRingCat.{u} := ⟨X.presheaf, X.IsSheaf⟩
  let T := DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} S
  let := stalkModule X ((T.obj F).obj G).val x
  let := stalkModule X ((T.obj F').obj G').val x
  let ξ := (Functor.uncurry.obj T).map ((φ, ψ) : (F, G) ⟶ (F', G'))
  let a := TensorProduct.map (stalkMapL X F.val F'.val φ.val x) (stalkMapL X G.val G'.val ψ.val x)
  let l := a.comp (tensorStalkIso X x F G).toLinearMap
  let r := (tensorStalkIso X x F' G').toLinearMap.comp
    (stalkMapL X ((T.obj F).obj G).val ((T.obj F').obj G').val ξ.val x)
  have h : l.toAddMonoidHom = r.toAddMonoidHom := by
    refine addHom_ext_of_tensor_germ X F G x _ _ fun U hx m n ↦ ?_
    refine ((congrArg a (tensorStalkIso_germ X x F G U hx m n)).trans (congrArg₂ (· ⊗ₜ ·)
      (stalkMapL_germ X φ.val x U hx m)
      (stalkMapL_germ X ψ.val x U hx n))).trans (Eq.symm ?_)
    exact (congrArg (tensorStalkIso X x F' G') ((stalkMapL_germ X ξ.val x U hx _).trans
      (congrArg (grpGerm X _ x U hx)
        (tensorSheafMap_app_toTensorSheafSection X F G F' G' φ ψ U m n)))).trans
      (tensorStalkIso_germ X x F' G' U hx _ _)
  exact LinearMap.ext fun t ↦ DFunLike.congr_fun h t

end DCAG.SheafOfModules.TensorStalkRingedSpace
