/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AlgebraSheafModuleFunctor/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpec.QuasicoherentSquare

/-!
# The underlying module of a sheaf of algebras, as a functor

## Main definitions

* `DCAG.RelativeSpec.AlgebraSheaf.ringSheafMap`: the morphism of sheaves of rings of a morphism of
  sheaves of `𝒪_X`-algebras.
* `DCAG.RelativeSpec.AlgebraSheaf.underlyingModuleFunctor`: the functor from sheaves of commutative
  `𝒪_X`-algebras to `𝒪_X`-modules.

## Main results

* `DCAG.RelativeSpec.AlgebraSheaf.isQuasicoherent_of_iso`: quasi-coherence of a sheaf of algebras is
  invariant under isomorphisms.

## References

* [The Stacks Project, Tag 05JT](https://stacks.math.columbia.edu/tag/05JT)
* [The Stacks Project, Tag 0817](https://stacks.math.columbia.edu/tag/0817)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace DCAG.RelativeSpec.AlgebraSheaf

variable {X : Scheme.{u}}

/-- Post-composition of sheaves of commutative rings with the forgetful functor to rings. -/
private abbrev forgetRingSheaf (X : Scheme.{u}) :=
  sheafCompose (Opens.grothendieckTopology X) (forget₂ CommRingCat RingCat)

/-- The morphism of sheaves of rings of a morphism of sheaves of algebras. -/
def ringSheafMap {A B : AlgebraSheaf X} (f : A ⟶ B) : ringSheaf A ⟶ ringSheaf B :=
  (sheafCompose (Opens.grothendieckTopology X) (forget₂ CommRingCat RingCat)).map f.right

/-- `ringSheafMap` sends the identity to the identity. -/
@[simp]
theorem ringSheafMap_id (A : AlgebraSheaf X) : ringSheafMap (𝟙 A) = 𝟙 (ringSheaf A) :=
  (forgetRingSheaf X).map_id A.right

/-- `ringSheafMap` is compatible with composition. -/
@[simp]
theorem ringSheafMap_comp {A B C : AlgebraSheaf X} (f : A ⟶ B) (g : B ⟶ C) :
    ringSheafMap (f ≫ g) = ringSheafMap f ≫ ringSheafMap g :=
  (forgetRingSheaf X).map_comp f.right g.right

/-- A morphism of sheaves of algebras is compatible with the structure morphisms. -/
theorem structureMap_comp_ringSheafMap {A B : AlgebraSheaf X} (f : A ⟶ B) :
    structureMap A ≫ ringSheafMap f = structureMap B :=
  ((forgetRingSheaf X).map_comp A.hom f.right).symm.trans
    (congrArg _ (Under.w f))

/-- A morphism of sheaves of algebras is compatible with the structure morphisms on sections. -/
theorem ringSheafMap_app_structureMap_app {A B : AlgebraSheaf X} (f : A ⟶ B)
    (U : (X.Opens)ᵒᵖ) (r : (X.ringCatSheaf.obj.obj U : Type u)) :
    (ringSheafMap f).hom.app U ((structureMap A).hom.app U r) =
      (structureMap B).hom.app U r :=
  have h : (structureMap A).hom.app U ≫ (ringSheafMap f).hom.app U =
      (structureMap B).hom.app U :=
    congrArg (fun φ : X.ringCatSheaf ⟶ ringSheaf B ↦ φ.hom.app U)
      (structureMap_comp_ringSheafMap f)
  congr($(h).hom r)

/-- A morphism of sheaves of algebras is `𝒪_X`-linear on sections, in terms of products. -/
theorem ringSheafMap_app_mul_structureMap_app {A B : AlgebraSheaf X} (f : A ⟶ B)
    (U : (X.Opens)ᵒᵖ) (r : (X.ringCatSheaf.obj.obj U : Type u))
    (x : ((ringSheaf A).obj.obj U : Type u)) :
    (ringSheafMap f).hom.app U (((structureMap A).hom.app U).hom r * x) =
      ((structureMap B).hom.app U).hom r * (ringSheafMap f).hom.app U x := by
  rw [map_mul, ringSheafMap_app_structureMap_app]

/-- A morphism of sheaves of algebras on the sections over an open, as a linear map. -/
def underlyingModuleLinear {A B : AlgebraSheaf X} (f : A ⟶ B) (U : (X.Opens)ᵒᵖ) :
    (underlyingModule A).val.obj U →ₗ[X.ringCatSheaf.obj.obj U]
      (underlyingModule B).val.obj U where
  toFun x := (ringSheafMap f).hom.app U x
  map_add' x y := map_add ((ringSheafMap f).hom.app U).hom x y
  map_smul' r x := ringSheafMap_app_mul_structureMap_app f U r x

/-- The morphism of presheaves of modules of a morphism of sheaves of algebras. -/
def underlyingModuleValMap {A B : AlgebraSheaf X} (f : A ⟶ B) :
    (underlyingModule A).val ⟶ (underlyingModule B).val where
  app U := ConcreteCategory.ofHom (C := ModuleCat (X.ringCatSheaf.obj.obj U))
    (underlyingModuleLinear f U)
  naturality {U V} i := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x ↦ ?_
    exact NatTrans.naturality_apply (ringSheafMap f).hom i x

/-- On sections, the morphism of underlying modules is that of sheaves of rings. -/
@[simp]
theorem underlyingModuleValMap_app_apply {A B : AlgebraSheaf X} (f : A ⟶ B) (U : (X.Opens)ᵒᵖ)
    (x : ((underlyingModule A).val.obj U : Type u)) :
    (underlyingModuleValMap f).app U x = (ringSheafMap f).hom.app U x :=
  rfl

/-- The morphism of underlying `𝒪_X`-modules of a morphism of sheaves of algebras. -/
def underlyingModuleMap {A B : AlgebraSheaf X} (f : A ⟶ B) :
    underlyingModule A ⟶ underlyingModule B :=
  show SheafOfModules.Hom _ _ from { val := underlyingModuleValMap f }

/-- The underlying `𝒪_X`-module of a sheaf of algebras, as a functor. -/
def underlyingModuleFunctor (X : Scheme.{u}) : AlgebraSheaf X ⥤ X.Modules where
  obj A := underlyingModule A
  map f := underlyingModuleMap f
  map_id A := by
    apply SheafOfModules.hom_ext
    refine PresheafOfModules.hom_ext fun U ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    change (ringSheafMap (𝟙 A)).hom.app U x = x
    exact congrArg (fun φ ↦ φ.hom.app U x) (ringSheafMap_id A)
  map_comp {A B C} f g := by
    apply SheafOfModules.hom_ext
    refine PresheafOfModules.hom_ext fun U ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    change (ringSheafMap (f ≫ g)).hom.app U x =
      (ringSheafMap g).hom.app U ((ringSheafMap f).hom.app U x)
    exact congrArg (fun φ ↦ φ.hom.app U x) (ringSheafMap_comp f g)

/-- Quasi-coherence of a sheaf of algebras is invariant under isomorphisms. -/
theorem isQuasicoherent_of_iso {A B : AlgebraSheaf X} (e : A ≅ B) (hA : A.IsQuasicoherent) :
    B.IsQuasicoherent :=
  ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent X.ringCatSheaf)
    ((underlyingModuleFunctor X).mapIso e) hA

end DCAG.RelativeSpec.AlgebraSheaf
