/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SymmetricFree/Sheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.SymmetricFree.Basic
public import Preliminaries.SheavesOfModules.SymmetricSituation.PowerEpi

/-!
# Symmetric powers of a free sheaf of modules

## Main definitions

* `DCAG.SymmetricFree.isColimitFreeObjCofan`: the free presheaf of modules on `I` is the direct sum
  of `I` copies of the structure presheaf.
* `DCAG.SymmetricFree.sheafifyFreeObjIso`: the sheafification of the free presheaf of modules on `I`
  is the free sheaf of modules on `I`.
* `DCAG.SymmetricFree.sheafifiedSymmetricPieceFreeIso`: the symmetric power of degree `n` of the
  free sheaf of modules on `I` is free on the monomials of degree `n` in `I`.

## References

* [Stacks Project, Tag 00DN](https://stacks.math.columbia.edu/tag/00DN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite Module
  PresheafOfModules

universe v u w

namespace DCAG.SymmetricFree

section Free

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{w}}

/-- The inclusion of a copy of the structure presheaf into the free presheaf of modules on `I`. -/
noncomputable def freeObjι (I : Type w) (i : I) :
    PresheafOfModules.unit R ⟶ freeObj ((Functor.const Cᵒᵖ).obj I) where
  app _X := ModuleCat.ofHom (Finsupp.lsingle i)
  naturality {_X _Y} f :=
    ModuleCat.hom_ext (LinearMap.ext_ring
      (freeObj_const_restrictₛₗ_single I f i (1 : R.obj _)).symm)

/-- The morphism `freeObjDesc φ` sends the basis section `i` to `φ i`. -/
theorem freeObjDesc_single {F : Cᵒᵖ ⥤ Type w} {G : PresheafOfModules.{w} R}
    (φ : F ⟶ G.presheaf ⋙ forget _) (X : Cᵒᵖ) (i : F.obj X) :
    Hom.app (freeObjDesc φ) X (Finsupp.single i 1) = φ.app X i := by
  rw [freeObjDesc_app]
  exact ModuleCat.freeDesc_apply (φ.app X) i

/-- The free presheaf of modules on `I` with its inclusions. -/
noncomputable def freeObjCofan (I : Type w) :
    Cofan (fun _ : I ↦ PresheafOfModules.unit R) :=
  Cofan.mk (freeObj ((Functor.const Cᵒᵖ).obj I)) (freeObjι I)

/-- The sections that a family of morphisms out of the structure presheaf gives. -/
noncomputable def freeObjCofanDescApp {I : Type w}
    (t : Cofan (fun _ : I ↦ PresheafOfModules.unit R)) :
    (Functor.const Cᵒᵖ).obj I ⟶ t.pt.presheaf ⋙ forget _ where
  app X := ↾fun i ↦ Hom.app (t.inj i) X (1 : R.obj X)
  naturality {X Y} f := by
    ext i
    exact ((naturality_apply (t.inj i) f (1 : R.obj X)).symm.trans
      (congrArg (Hom.app (t.inj i) Y) (unit_map_one R f))).symm

/-- The free presheaf of modules on `I` is the direct sum of `I` copies of the structure presheaf.
-/
noncomputable def isColimitFreeObjCofan (I : Type w) :
    IsColimit (freeObjCofan (R := R) I) :=
  Cofan.IsColimit.mk _ (fun t ↦ freeObjDesc (freeObjCofanDescApp t))
    (fun t i ↦ PresheafOfModules.hom_ext fun X ↦
      ModuleCat.hom_ext (LinearMap.ext_ring (freeObjDesc_single (freeObjCofanDescApp t) X i)))
    (fun t _m hm ↦ PresheafOfModules.hom_ext fun X ↦
      ModuleCat.free_hom_ext fun i ↦
        ((congrArg (fun φ : PresheafOfModules.unit R ⟶ t.pt ↦ Hom.app φ X (1 : R.obj X))
          (hm i)).trans (freeObjDesc_single (freeObjCofanDescApp t) X i).symm))

end Free

section Sheafify

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The sheafification of the structure presheaf is the structure sheaf. -/
noncomputable def sheafifyUnitIso :
    (PresheafOfModules.sheafification (𝟙 R.obj)).obj (PresheafOfModules.unit R.obj) ≅
      SheafOfModules.unit R :=
  @asIso _ _ _ _ ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app
      (SheafOfModules.unit R)) (NatIso.isIso_app_of_isIso _ _)

/-- The sheafification of the free presheaf of modules on `I` is the free sheaf of modules on `I`.
-/
noncomputable def sheafifyFreeObjIso (I : Type w) :
    (PresheafOfModules.sheafification (𝟙 R.obj)).obj
        (freeObj ((Functor.const Cᵒᵖ).obj I)) ≅
      SheafOfModules.free (R := R) I :=
  letI : (PresheafOfModules.sheafification (𝟙 R.obj)).IsLeftAdjoint :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).isLeftAdjoint
  (isColimitOfPreserves (PresheafOfModules.sheafification (𝟙 R.obj))
      (isColimitFreeObjCofan I)).coconePointsIsoOfNatIso
    (SheafOfModules.isColimitFreeCofan I) (Discrete.natIso fun _ ↦ sheafifyUnitIso)

/-- A presheaf of modules with a basis on `I` has the free sheaf of modules on `I` as its
sheafification. -/
noncomputable def SectionwiseBasis.sheafifyIso {Q : PresheafOfModules.{w} R.obj} {I : Type w}
    (hQ : SectionwiseBasis Q I) :
    (PresheafOfModules.sheafification (𝟙 R.obj)).obj Q ≅ SheafOfModules.free (R := R) I :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).mapIso hQ.isoFreeObj ≪≫ sheafifyFreeObjIso I

end Sheafify

section Symmetric

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The symmetric power of degree `n` of the free sheaf of modules on `I` is free on the monomials
of degree `n` in `I`. -/
noncomputable def sheafifiedSymmetricPieceFreeIso (I : Type w) (n : ℕ) :
    (SheafOfModules.sheafifiedSymmetricAlgebra J
        (SheafOfModules.free (R := toRingCat J Osharp) I)).piece (n : ℤ) ≅
      SheafOfModules.free (R := toRingCat J Osharp) {d : I →₀ ℕ | Finsupp.degree d = n} :=
  (SheafOfModules.symmetricPieceSheafifyIso J (freeObj ((Functor.const Cᵒᵖ).obj I))
      (SheafOfModules.free I) (sheafifyFreeObjIso I).symm (n : ℤ)).symm ≪≫
    ((freeObjSectionwiseBasis I).symPowInt n).sheafifyIso

end Symmetric

end DCAG.SymmetricFree

end
