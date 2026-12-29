/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerMultiplication.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerConstraints
public import Preliminaries.Categories.Equivalence.Pow
public import Preliminaries.Tags.StacksAttribute

/-!
# The canonical multiplication on the tensor powers of an invertible sheaf of modules

Let `O` be a sheaf of commutative rings on a site and let `L` be an invertible sheaf of
`O`-modules. The integer tensor powers `L^{⊗ n}`, defined as the powers of the autoequivalence
`e = - ⊗_O L` applied to the structure sheaf, carry canonical multiplication isomorphisms
`L^{⊗ n} ⊗_O L^{⊗ m} ≅ L^{⊗ (n + m)}`, obtained from the addition law for the integer powers of
`e` and the identification of `(e ^ m).functor` with `- ⊗_O L^{⊗ m}`.

## Main definitions

* `DCAG.SheafOfModules.TensorPower.tensorSheafMapIso`: the tensor product sheaf of two
  isomorphisms.

## Main results

* `DCAG.Equivalence.powSucc_app`: the successor comparison `DCAG.Equivalence.powSuccIso` is
  the addition law `CategoryTheory.Equivalence.powAdd` at right exponent one, evaluated at an
  object.
* `DCAG.SheafOfModules.TensorPower.tensorPowerReindex_eq_eqToIso`: reindexing a tensor power
  along an equality of exponents is the transport isomorphism.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe v u w

namespace DCAG.Equivalence

variable {A : Type u} [Category.{v} A] (e : A ≌ A)

private theorem id_comp' {X Z : A} (a : X ⟶ X) (ha : a = 𝟙 X) (f : X ⟶ Z) : a ≫ f = f := by
  rw [ha, Category.id_comp]

private theorem comp_id' {X Z : A} (b : Z ⟶ Z) (hb : b = 𝟙 Z) (f : X ⟶ Z) : f ≫ b = f := by
  rw [hb, Category.comp_id]

/-- `DCAG.Equivalence.powSucc_app` at a non-negative exponent. -/
theorem powSucc_app_ofNat : (k : ℕ) → (M : A) →
    (CategoryTheory.Equivalence.powSucc e (Int.ofNat k) (Int.ofNat k + 1) rfl).app M =
      powSuccIso e (Int.ofNat k) M
  | 0, M => (congrArg (Iso.app · M) (CategoryTheory.Equivalence.powSucc_zero e)).trans rfl
  | 1, M => by
      have h1 : (CategoryTheory.Equivalence.powStepUp e (Int.ofNat 0)
          (Int.ofNat 1) rfl).inv.app M = 𝟙 _ := rfl
      have h2 : (CategoryTheory.Equivalence.powStepUp e (Int.ofNat 1)
          (Int.ofNat 1 + 1) rfl).hom.app M = 𝟙 _ := rfl
      have ha := (congrArg (fun g => e.functor.map g) h1).trans (e.functor.map_id _)
      have ih := congrArg Iso.hom (powSucc_app_ofNat 0 (e.functor.obj M))
      rw [CategoryTheory.Equivalence.powSucc_succ e (Int.ofNat 0)
        (Int.ofNat 1) (Int.ofNat 1 + 1) rfl rfl]
      exact Iso.ext ((id_comp' _ ha _).trans ((comp_id' _ h2 _).trans ih))
  | k + 2, M => by
      have h1 : (CategoryTheory.Equivalence.powStepUp e (Int.ofNat (k + 1))
          (Int.ofNat (k + 2)) rfl).inv.app M = 𝟙 _ := rfl
      have h2 : (CategoryTheory.Equivalence.powStepUp e (Int.ofNat (k + 2))
          (Int.ofNat (k + 2) + 1) rfl).hom.app M = 𝟙 _ := rfl
      have ha := (congrArg (fun g => e.functor.map g) h1).trans (e.functor.map_id _)
      have ih := congrArg Iso.hom (powSucc_app_ofNat (k + 1) (e.functor.obj M))
      rw [CategoryTheory.Equivalence.powSucc_succ e (Int.ofNat (k + 1))
        (Int.ofNat (k + 2)) (Int.ofNat (k + 2) + 1) rfl rfl]
      exact Iso.ext ((id_comp' _ ha _).trans ((comp_id' _ h2 _).trans ih))

/-- `DCAG.Equivalence.powSucc_app` at a negative exponent. -/
theorem powSucc_app_negSucc : (k : ℕ) → (M : A) →
    (CategoryTheory.Equivalence.powSucc e (Int.negSucc k) (Int.negSucc k + 1) rfl).app M =
      powSuccIso e (Int.negSucc k) M
  | 0, M => by
      have hstep := CategoryTheory.Equivalence.powAdd_pred e 0 1 1 0 (Int.negSucc 0)
        rfl rfl rfl
      simp only [CategoryTheory.Equivalence.powAdd_one_right] at hstep
      have h1 : (CategoryTheory.Equivalence.powStepDown e 0 (Int.negSucc 0) rfl).inv.app M =
          𝟙 _ := rfl
      have ha := (congrArg (fun g => (e ^ (1 : ℤ)).functor.map g) h1).trans
        ((e ^ (1 : ℤ)).functor.map_id _)
      have hb : (CategoryTheory.Equivalence.powSucc e 0 1 rfl).hom.app (e.inverse.obj M) =
          𝟙 _ := rfl
      have hc : (CategoryTheory.Equivalence.powStepDown e 1 0 rfl).hom.app M =
          e.counitIso.hom.app M := by
        rw [CategoryTheory.Equivalence.powStepDown_of_pos e (n := (1 : ℤ)) (p := (0 : ℤ))
          rfl one_pos]
        exact id_comp' _ rfl _
      change (CategoryTheory.Equivalence.powSucc e (Int.negSucc 0) 0 rfl).app M =
        powSuccIso e (Int.negSucc 0) M
      rw [hstep]
      exact Iso.ext ((id_comp' _ ha _).trans ((id_comp' _ hb _).trans hc))
  | 1, M => by
      have hstep := CategoryTheory.Equivalence.powAdd_pred e (Int.negSucc 0) 1
        (Int.negSucc 0 + 1) (Int.negSucc 0) (Int.negSucc 1) rfl rfl rfl
      simp only [CategoryTheory.Equivalence.powAdd_one_right] at hstep
      have h1 : (CategoryTheory.Equivalence.powStepDown e (Int.negSucc 0)
          (Int.negSucc 1) rfl).inv.app M = 𝟙 _ := rfl
      have h2 : (CategoryTheory.Equivalence.powStepDown e (Int.negSucc 0 + 1)
          (Int.negSucc 0) rfl).hom.app M = 𝟙 _ := rfl
      have ha := (congrArg (fun g => (e ^ (1 : ℤ)).functor.map g) h1).trans
        ((e ^ (1 : ℤ)).functor.map_id _)
      have ih := congrArg Iso.hom (powSucc_app_negSucc 0 (e.inverse.obj M))
      change (CategoryTheory.Equivalence.powSucc e (Int.negSucc 1) (Int.negSucc 0) rfl).app M =
        powSuccIso e (Int.negSucc 1) M
      rw [hstep]
      exact Iso.ext ((id_comp' _ ha _).trans ((comp_id' _ h2 _).trans ih))
  | k + 2, M => by
      have hstep := CategoryTheory.Equivalence.powAdd_pred e (Int.negSucc (k + 1)) 1
        (Int.negSucc (k + 1) + 1) (Int.negSucc (k + 1)) (Int.negSucc (k + 2)) rfl rfl rfl
      simp only [CategoryTheory.Equivalence.powAdd_one_right] at hstep
      have h1 : (CategoryTheory.Equivalence.powStepDown e (Int.negSucc (k + 1))
          (Int.negSucc (k + 2)) rfl).inv.app M = 𝟙 _ := rfl
      have h2 : (CategoryTheory.Equivalence.powStepDown e (Int.negSucc (k + 1) + 1)
          (Int.negSucc (k + 1)) rfl).hom.app M = 𝟙 _ := rfl
      have ha := (congrArg (fun g => (e ^ (1 : ℤ)).functor.map g) h1).trans
        ((e ^ (1 : ℤ)).functor.map_id _)
      have ih := congrArg Iso.hom (powSucc_app_negSucc (k + 1) (e.inverse.obj M))
      change (CategoryTheory.Equivalence.powSucc e (Int.negSucc (k + 2))
          (Int.negSucc (k + 1)) rfl).app M = powSuccIso e (Int.negSucc (k + 2)) M
      rw [hstep]
      exact Iso.ext ((id_comp' _ ha _).trans ((comp_id' _ h2 _).trans ih))

/-- The successor comparison `powSuccIso` is the addition law
`CategoryTheory.Equivalence.powAdd` at right exponent one, evaluated at an object. -/
theorem powSucc_app (n : ℤ) (M : A) :
    (CategoryTheory.Equivalence.powSucc e n (n + 1) rfl).app M = powSuccIso e n M := by
  match n with
  | Int.ofNat k => exact powSucc_app_ofNat e k M
  | Int.negSucc k => exact powSucc_app_negSucc e k M

end DCAG.Equivalence

namespace DCAG.SheafOfModules.TensorPower

open DCAG.SheafOfModules DCAG.Equivalence

attribute [local instance] monoidalCategoryPresheafOfModules symmetricCategoryPresheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

variable (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
  [((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
        L).IsEquivalence]

/-- The tensor product sheaf of two isomorphisms of sheaves of modules. -/
noncomputable def tensorSheafMapIso
    {M M' N N' : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO)}
    (i : M ≅ M') (j : N ≅ N') :
    (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂
      CommRingCat RingCat) (hO)⟩).obj (M)).obj (N)) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O)
        (forget₂ CommRingCat RingCat) (hO)⟩).obj (M')).obj (N')) :=
  (Tensor.sheafification
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).mapIso
    (tensorIso ((SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO)).mapIso i)
      ((SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
        hO)).mapIso j))

/-- Reindexing a tensor power along an equality of exponents is the transport isomorphism. -/
theorem tensorPowerReindex_eq_eqToIso {n m : ℤ} (h : n = m) :
    tensorPowerReindex O hO L h = eqToIso (congrArg (tensorPower O hO L) h) := by
  subst h
  simp

end DCAG.SheafOfModules.TensorPower

end
