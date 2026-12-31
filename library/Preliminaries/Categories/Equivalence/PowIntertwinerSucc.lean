/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Equivalence/PowIntertwinerSucc.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.Categories.Equivalence.PowIntertwiner
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPower

/-!
# Iterates of equivalences and the successor isomorphism

Let `e : A ≌ A` and `e' : B ≌ B` be equivalences, let `R : A ⥤ B` be a functor, and let
`α : R (e M) ≅ e' (R M)`. The induced isomorphisms `R (eⁿ M) ≅ e'ⁿ (R M)` are compatible with the
isomorphisms `e (eⁿ M) ≅ eⁿ⁺¹ M` for every integer `n`.

## Main results

* `DCAG.Equivalence.powNatIntertwineObj_succIso`: the case of natural exponents
* `DCAG.Equivalence.powNatIntertwineObj_inverseSuccIso`: the case of the inverse functors
* `DCAG.Equivalence.powIntertwineObj_succIso`: the case of integral exponents
-/

@[expose] public section

open CategoryTheory

universe v₁ v₂ u₁ u₂

namespace DCAG.Equivalence

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

/-- If `x ≫ c` factors as `a ≫ F.map c' ≫ s₀` and `s₀ ≫ g` is `F.map g' ≫ s`, then `x ≫ c ≫ g`
factors as `a ≫ F.map (c' ≫ g') ≫ s`. -/
private theorem comp_comp_eq_of_naturality {C D : Type*} [Category C] [Category D] {F : D ⥤ C}
    {P Q R S : C} {U V W : D} (x : P ⟶ Q) (c : Q ⟶ R) (g : R ⟶ S) (a : P ⟶ F.obj U)
    (c' : U ⟶ V) (g' : V ⟶ W) (s₀ : F.obj V ⟶ R) (s : F.obj W ⟶ S)
    (ih : x ≫ c = a ≫ F.map c' ≫ s₀) (hnat : F.map g' ≫ s = s₀ ≫ g) :
    x ≫ c ≫ g = a ≫ F.map (c' ≫ g') ≫ s := by
  rw [← Category.assoc, ih]
  simp only [Category.assoc, Functor.map_comp]
  rw [← hnat]

/-- For a natural number `n`, the image under `R` of `e (eⁿ M) ≅ eⁿ⁺¹ M` followed by
`R (eⁿ⁺¹ M) ≅ e'ⁿ⁺¹ (R M)` is the composite of `α`, of `e'` of `R (eⁿ M) ≅ e'ⁿ (R M)` and of
`e' (e'ⁿ (R M)) ≅ e'ⁿ⁺¹ (R M)`. -/
theorem powNatIntertwineObj_succIso (e : A ≌ A) (e' : B ≌ B) (R : A ⥤ B)
    (α : ∀ M : A, R.obj (e.functor.obj M) ≅ e'.functor.obj (R.obj M)) :
    ∀ (n : ℕ) (M : A),
      R.map (powNatSuccIso e n M).hom ≫ (powNatIntertwineObj e e' R α (n + 1) M).hom =
        (α ((e.powNat n).functor.obj M)).hom ≫
          e'.functor.map (powNatIntertwineObj e e' R α n M).hom ≫
            (powNatSuccIso e' n (R.obj M)).hom
  | 0, M => by
      change R.map (𝟙 (e.functor.obj M)) ≫ (α M).hom =
        (α M).hom ≫ e'.functor.map (𝟙 (R.obj M)) ≫ 𝟙 (e'.functor.obj (R.obj M))
      simp
  | 1, M => by
      change R.map (𝟙 (e.functor.obj (e.functor.obj M))) ≫
          ((α (e.functor.obj M)).hom ≫ e'.functor.map (α M).hom) =
        (α (e.functor.obj M)).hom ≫
          e'.functor.map (α M).hom ≫ 𝟙 (e'.functor.obj (e'.functor.obj (R.obj M)))
      simp
  | n + 2, M => by
      have ih := powNatIntertwineObj_succIso e e' R α (n + 1) (e.functor.obj M)
      have hnat := powNatSuccIso_naturality e' (n + 1) (R.obj (e.functor.obj M))
        (e'.functor.obj (R.obj M)) (α M).hom
      exact comp_comp_eq_of_naturality _ _ _ _ _ _ _ _ ih hnat

/-- The case of exponent `0` of `powNatIntertwineObj_inverseSuccIso`. -/
private theorem map_counit_app_eq (e : A ≌ A) (e' : B ≌ B) (R : A ⥤ B)
    (α : ∀ M : A, R.obj (e.functor.obj M) ≅ e'.functor.obj (R.obj M)) (M : A) :
    R.map (e.counit.app M) = (α (e.inverse.obj M)).hom ≫
      e'.functor.map (inverseIntertwineObj e e' R α M).hom ≫ e'.counit.app (R.obj M) := by
  have key : (inverseIntertwineObj e e' R α M).hom =
      e'.unit.app (R.obj (e.inverse.obj M)) ≫
        e'.inverse.map ((α (e.inverse.obj M)).inv ≫ R.map (e.counit.app M)) := rfl
  rw [key, Functor.map_comp, Category.assoc]
  rw [show e'.functor.map (e'.inverse.map ((α (e.inverse.obj M)).inv ≫
        R.map (e.counit.app M))) ≫ e'.counit.app (R.obj M) =
      e'.counit.app (e'.functor.obj (R.obj (e.inverse.obj M))) ≫
        ((α (e.inverse.obj M)).inv ≫ R.map (e.counit.app M)) from
    e'.counit.naturality _]
  simp

/-- The form of `powNatIntertwineObj_succIso` for the iterates of the inverse functors, where `e`
cancels one inverse. -/
theorem powNatIntertwineObj_inverseSuccIso (e : A ≌ A) (e' : B ≌ B) (R : A ⥤ B)
    (α : ∀ M : A, R.obj (e.functor.obj M) ≅ e'.functor.obj (R.obj M)) :
    ∀ (n : ℕ) (M : A),
      R.map (powNatInverseSuccIso e n M).hom ≫
          (powNatIntertwineObj e.symm e'.symm R (inverseIntertwineObj e e' R α) n M).hom =
        (α ((e.symm.powNat (n + 1)).functor.obj M)).hom ≫
          e'.functor.map (powNatIntertwineObj e.symm e'.symm R
            (inverseIntertwineObj e e' R α) (n + 1) M).hom ≫
            (powNatInverseSuccIso e' n (R.obj M)).hom
  | 0, M => (Category.comp_id _).trans (map_counit_app_eq e e' R α M)
  | 1, M => by
      have hnat : e'.functor.map (e'.inverse.map (inverseIntertwineObj e e' R α M).hom) ≫
          e'.counit.app (e'.inverse.obj (R.obj M)) =
        e'.counit.app (R.obj (e.inverse.obj M)) ≫ (inverseIntertwineObj e e' R α M).hom :=
        e'.counit.naturality _
      change R.map (e.counit.app (e.inverse.obj M)) ≫ (inverseIntertwineObj e e' R α M).hom =
        (α (e.inverse.obj (e.inverse.obj M))).hom ≫
          e'.functor.map ((inverseIntertwineObj e e' R α (e.inverse.obj M)).hom ≫
            e'.inverse.map (inverseIntertwineObj e e' R α M).hom) ≫
            e'.counit.app (e'.inverse.obj (R.obj M))
      rw [map_counit_app_eq e e' R α (e.inverse.obj M), Functor.map_comp]
      simp only [Category.assoc]
      rw [hnat]
  | n + 2, M => by
      have ih := powNatIntertwineObj_inverseSuccIso e e' R α (n + 1) (e.inverse.obj M)
      have hnat := powNatInverseSuccIso_naturality e' (n + 1) (R.obj (e.inverse.obj M))
        (e'.inverse.obj (R.obj M)) (inverseIntertwineObj e e' R α M).hom
      exact comp_comp_eq_of_naturality _ _ _ _ _ _ _ _ ih hnat

/-- For an integer `n`, the image under `R` of `e (eⁿ M) ≅ eⁿ⁺¹ M` followed by
`R (eⁿ⁺¹ M) ≅ e'ⁿ⁺¹ (R M)` is the composite of `α`, of `e'` of `R (eⁿ M) ≅ e'ⁿ (R M)` and of
`e' (e'ⁿ (R M)) ≅ e'ⁿ⁺¹ (R M)`. -/
theorem powIntertwineObj_succIso (e : A ≌ A) (e' : B ≌ B) (R : A ⥤ B)
    (α : ∀ M : A, R.obj (e.functor.obj M) ≅ e'.functor.obj (R.obj M)) (n : ℤ) (M : A) :
    R.map (powSuccIso e n M).hom ≫ (powIntertwineObj e e' R α (n + 1) M).hom =
      (α ((e ^ n).functor.obj M)).hom ≫
        e'.functor.map (powIntertwineObj e e' R α n M).hom ≫
          (powSuccIso e' n (R.obj M)).hom := by
  match n with
  | Int.ofNat k => exact powNatIntertwineObj_succIso e e' R α k M
  | Int.negSucc 0 => exact powNatIntertwineObj_inverseSuccIso e e' R α 0 M
  | Int.negSucc (k + 1) => exact powNatIntertwineObj_inverseSuccIso e e' R α (k + 1) M

end DCAG.Equivalence

end
