/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForMathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.LeftDerived

/-!
# The degree zero homology of a functor applied to a projective resolution

For a projective resolution `P` of `X` and an additive functor `F`, the augmentation induces a
morphism `H₀(F P) ⟶ F X`, which is an isomorphism when `F` is right exact (Mathlib's
`CategoryTheory.ProjectiveResolution.fromLeftDerivedZero'`).  This file records it as a morphism
from the homology and proves that it is natural in the functor `F`.

## Main definitions

* `CategoryTheory.ProjectiveResolution.homologyZeroToObj`: the morphism `H₀(F P) ⟶ F X`.

## Main results

* `CategoryTheory.ProjectiveResolution.homologyπ_comp_homologyZeroToObj`: on cycles it is
  `F` applied to the augmentation.
* `CategoryTheory.ProjectiveResolution.homologyMap_comp_homologyZeroToObj`: naturality in `F`.
* `CategoryTheory.ProjectiveResolution.homologyZeroToObj_moduleCatHomologyClass`: for a functor
  to modules, its value on the class of an element.
-/

open CategoryTheory Category Limits

namespace CategoryTheory.ProjectiveResolution

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D] {X : C}
  (P : ProjectiveResolution X) (F : C ⥤ D) [F.Additive]

/-- For a projective resolution `P` of `X` and an additive functor `F`, the canonical morphism
from the homology in degree `0` of `F` applied to `P` to `F X`, induced by the augmentation. -/
noncomputable def homologyZeroToObj :
    ((F.mapHomologicalComplex _).obj P.complex).homology 0 ⟶ F.obj X :=
  ((F.mapHomologicalComplex _).obj P.complex).homologyι 0 ≫ P.fromLeftDerivedZero' F

/-- For `F` right exact, the morphism `H₀(F P) ⟶ F X` is an isomorphism. -/
instance instIsIsoHomologyZeroToObj [PreservesFiniteColimits F] : IsIso (P.homologyZeroToObj F) :=
  inferInstanceAs (IsIso (((F.mapHomologicalComplex _).obj P.complex).homologyι 0 ≫
    P.fromLeftDerivedZero' F))

@[reassoc]
lemma homologyπ_comp_homologyZeroToObj :
    ((F.mapHomologicalComplex _).obj P.complex).homologyπ 0 ≫ P.homologyZeroToObj F =
      ((F.mapHomologicalComplex _).obj P.complex).iCycles 0 ≫ F.map (P.π.f 0) :=
  (HomologicalComplex.homology_π_ι_assoc ..).trans
    (congrArg (_ ≫ ·) (pOpcycles_comp_fromLeftDerivedZero' P F))

/-- The morphism `P.fromLeftDerivedZero' F` is natural in the functor `F`. -/
lemma opcyclesMap_comp_fromLeftDerivedZero' {G : C ⥤ D} [G.Additive] (α : F ⟶ G) :
    HomologicalComplex.opcyclesMap
        ((NatTrans.mapHomologicalComplex α (ComplexShape.down ℕ)).app P.complex) 0 ≫
      P.fromLeftDerivedZero' G = P.fromLeftDerivedZero' F ≫ α.app X := by
  simp only [← cancel_epi (HomologicalComplex.pOpcycles _ _),
    HomologicalComplex.p_opcyclesMap_assoc, pOpcycles_comp_fromLeftDerivedZero',
    pOpcycles_comp_fromLeftDerivedZero'_assoc, NatTrans.mapHomologicalComplex_app_f]
  exact (α.naturality (P.π.f 0)).symm

/-- The morphism `H₀(F P) ⟶ F X` is natural in the functor `F`. -/
@[reassoc]
lemma homologyMap_comp_homologyZeroToObj {G : C ⥤ D} [G.Additive] (α : F ⟶ G) :
    HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex α (ComplexShape.down ℕ)).app P.complex) 0 ≫
      P.homologyZeroToObj G = P.homologyZeroToObj F ≫ α.app X :=
  (HomologicalComplex.homologyι_naturality_assoc ..).trans
    ((congrArg (_ ≫ ·) (P.opcyclesMap_comp_fromLeftDerivedZero' F α)).trans (assoc _ _ _).symm)

end CategoryTheory.ProjectiveResolution

universe v u

namespace CategoryTheory.ProjectiveResolution

variable {A : Type u} [Ring A] {D : Type*} [Category D] [Abelian D] {X : D}
  (P : ProjectiveResolution X) (F : D ⥤ ModuleCat.{v} A) [F.Additive]

/-- For a functor `F` to modules, the morphism `H₀(F P) ⟶ F X` sends the class of `x` to the
image of `x` under `F` applied to the augmentation. -/
lemma homologyZeroToObj_moduleCatHomologyClass
    (x : LinearMap.ker (((F.mapHomologicalComplex _).obj P.complex).d 0 0).hom) :
    P.homologyZeroToObj F
        (((F.mapHomologicalComplex _).obj P.complex).moduleCatHomologyClass 1 0 0
          (by simp) (by simp) x) = F.map (P.π.f 0) x.1 := by
  rw [((F.mapHomologicalComplex _).obj P.complex).moduleCatHomologyClass_eq_homologyπ 1 0 0
    (by simp) (by simp) x
    (((F.mapHomologicalComplex _).obj P.complex).cyclesMk x.1 0 (by simp) x.2)
    (((F.mapHomologicalComplex _).obj P.complex).i_cyclesMk _ _ _ _)]
  exact (congrArg (fun ψ : ((F.mapHomologicalComplex _).obj P.complex).cycles 0 ⟶ F.obj X ↦
    ψ (((F.mapHomologicalComplex _).obj P.complex).cyclesMk x.1 0 (by simp) x.2))
      (P.homologyπ_comp_homologyZeroToObj F)).trans
        (congrArg (F.map (P.π.f 0))
          (((F.mapHomologicalComplex _).obj P.complex).i_cyclesMk _ _ _ _))

end CategoryTheory.ProjectiveResolution
