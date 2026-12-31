/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GradedSectionRing/PowerSystemComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.GradedSectionRing.Basic
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# Veronese power systems, and the comparison of two power systems

A `DCAG.Monoidal.PowerSystem` is a system of tensor powers `obj n` of an object `gen` of a
monoidal category.

## Main definitions

* `DCAG.Monoidal.PowerSystem.veronese`: the powers `obj (a * n)` of `obj a`.
* `DCAG.Monoidal.PowerSystem.compare`: the isomorphisms `S.obj n ≅ T.obj n` given by an isomorphism
  `S.gen ≅ T.gen`.

## Main results

* `DCAG.Monoidal.PowerSystem.veronese_mulIso`: the multiplication of the Veronese system is that of
  `S`.
* `DCAG.Monoidal.PowerSystem.compare_mul`: the comparison isomorphisms are multiplicative.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace DCAG.Monoidal

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace PowerSystem

/-- The `a`-th Veronese system of `S`: its generator is `S.obj a`, and its `n`-th power is
`S.obj (a * n)`. -/
@[reducible]
def veronese (S : PowerSystem C) (a : ℕ) : PowerSystem C where
  gen := S.obj a
  obj n := S.obj (a * n)
  objZeroIso := S.objZeroIso
  succIso n := S.mulIso (a * n) a

/-- The generator of the `a`-th Veronese system is `S.obj a`. -/
@[simp]
theorem veronese_gen (S : PowerSystem C) (a : ℕ) : (S.veronese a).gen = S.obj a := rfl

/-- The `n`-th power of the `a`-th Veronese system is `S.obj (a * n)`. -/
@[simp]
theorem veronese_obj (S : PowerSystem C) (a n : ℕ) :
    (S.veronese a).obj n = S.obj (a * n) := rfl

/-- The isomorphism of the zeroth power of a Veronese system with the unit is that of `S`. -/
@[simp]
theorem veronese_objZeroIso (S : PowerSystem C) (a : ℕ) :
    (S.veronese a).objZeroIso = S.objZeroIso := rfl

/-- The isomorphism of the `a`-th Veronese system in degree `n` is
`S.obj (a * n) ⊗ S.obj a ≅ S.obj (a * n + a)`. -/
@[simp]
theorem veronese_succIso (S : PowerSystem C) (a n : ℕ) :
    (S.veronese a).succIso n = S.mulIso (a * n) a := rfl

/-- The multiplication isomorphisms are compatible with an equality of the left exponents. -/
theorem eqToHom_whiskerRight_mulIso (S : PowerSystem C) {m n : ℕ} (e : m = n) (b : ℕ) :
    (eqToHom (congrArg S.obj e) ▷ S.obj b) ≫ (S.mulIso n b).hom
      = (S.mulIso m b).hom ≫ eqToHom (congrArg S.obj (congrArg (· + b) e)) := by
  subst e; simp

/-- The multiplication isomorphisms of the `a`-th Veronese system are those of `S` for the exponents
`a * p` and `a * q`. -/
theorem veronese_mulIso (S : PowerSystem C) (a p : ℕ) : ∀ q : ℕ,
    ((S.veronese a).mulIso p q).hom
      = (S.mulIso (a * p) (a * q)).hom
          ≫ eqToHom (congrArg S.obj (mul_add a p q).symm)
  | 0 => by simp [mulIso_zero]
  | q + 1 => by
      change ((S.veronese a).mulIso p (q + 1)).hom
          = (S.mulIso (a * p) (a * q + a)).hom
              ≫ eqToHom (congrArg S.obj (mul_add a p (q + 1)).symm)
      rw [mulIso_succ]
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        veronese_mulIso S a p q, comp_whiskerRight, Category.assoc]
      rw [S.eqToHom_whiskerRight_mulIso (mul_add a p q).symm a,
        reassoc_of% S.mulIso_assoc (a * p) (a * q) a]
      simp

/-- The isomorphisms `S.obj n ≅ T.obj n` given by the tensor powers of an isomorphism
`β : S.gen ≅ T.gen`. -/
def compare (S T : PowerSystem C) (β : S.gen ≅ T.gen) : (n : ℕ) → S.obj n ≅ T.obj n
  | 0 => S.objZeroIso ≪≫ T.objZeroIso.symm
  | n + 1 => (S.succIso n).symm ≪≫ tensorIso (compare S T β n) β ≪≫ T.succIso n

/-- In degree zero, the comparison is `S.obj 0 ≅ 𝟙_ C ≅ T.obj 0`. -/
theorem compare_zero (S T : PowerSystem C) (β : S.gen ≅ T.gen) :
    compare S T β 0 = S.objZeroIso ≪≫ T.objZeroIso.symm := rfl

/-- In degree `n + 1`, the comparison is the tensor product of the comparison in degree `n` with
`β`. -/
theorem compare_succ (S T : PowerSystem C) (β : S.gen ≅ T.gen) (n : ℕ) :
    compare S T β (n + 1)
      = (S.succIso n).symm ≪≫ tensorIso (compare S T β n) β ≪≫ T.succIso n := rfl

/-- The comparisons in degrees `n` and `n + 1` commute with the isomorphisms
`obj n ⊗ gen ≅ obj (n + 1)`. -/
theorem tensorHom_compare_comp_succIso (S T : PowerSystem C) (β : S.gen ≅ T.gen) (n : ℕ) :
    ((compare S T β n).hom ⊗ₘ β.hom) ≫ (T.succIso n).hom
      = (S.succIso n).hom ≫ (compare S T β (n + 1)).hom := by
  simp [compare_succ]

/-- The step `q = 0` of `compare_mul`: `cp` and an isomorphism of two units are compatible with the
right unitors. -/
private theorem compare_mul_aux_zero {Ap A₀ Bp B₀ : C} (cp : Ap ⟶ Bp) (eA : A₀ ≅ 𝟙_ C)
    (eB : B₀ ≅ 𝟙_ C) :
    (cp ⊗ₘ (eA.hom ≫ eB.inv)) ≫ (Bp ◁ eB.hom) ≫ (ρ_ Bp).hom
      = (Ap ◁ eA.hom) ≫ (ρ_ Ap).hom ≫ cp := by
  rw [tensorHom_def, Category.assoc, ← whiskerLeft_comp_assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← whisker_exchange_assoc, rightUnitor_naturality]

/-- The step from `q` to `q + 1` of `compare_mul`: the compatibilities `hq`, `hpq` and `ih` give the
one for the next exponent. -/
private theorem compare_mul_aux_succ {Ap Aq Ag Aq1 Apq Apq1 Bp Bq Bg Bq1 Bpq Bpq1 : C}
    (cp : Ap ⟶ Bp) (cq : Aq ⟶ Bq) (bg : Ag ⟶ Bg) (cq1 : Aq1 ⟶ Bq1) (cpq : Apq ⟶ Bpq)
    (cpq1 : Apq1 ⟶ Bpq1) (σA : Aq ⊗ Ag ≅ Aq1) (σB : Bq ⊗ Bg ≅ Bq1)
    (τA : Apq ⊗ Ag ≅ Apq1) (τB : Bpq ⊗ Bg ≅ Bpq1) (mA : Ap ⊗ Aq ⟶ Apq) (mB : Bp ⊗ Bq ⟶ Bpq)
    (hq : (cq ⊗ₘ bg) ≫ σB.hom = σA.hom ≫ cq1)
    (hpq : (cpq ⊗ₘ bg) ≫ τB.hom = τA.hom ≫ cpq1)
    (ih : (cp ⊗ₘ cq) ≫ mB = mA ≫ cpq) :
    (cp ⊗ₘ cq1) ≫ (Bp ◁ σB.inv) ≫ (α_ Bp Bq Bg).inv ≫ (mB ▷ Bg) ≫ τB.hom
      = (Ap ◁ σA.inv) ≫ (α_ Ap Aq Ag).inv ≫ (mA ▷ Ag) ≫ τA.hom ≫ cpq1 := by
  have hσ : cq1 ≫ σB.inv = σA.inv ≫ (cq ⊗ₘ bg) := by
    rw [(Iso.eq_comp_inv σB).2 hq, Category.assoc, Iso.inv_hom_id_assoc]
  have e1 : (cp ⊗ₘ cq1) ≫ (Bp ◁ σB.inv) = (Ap ◁ σA.inv) ≫ (cp ⊗ₘ (cq ⊗ₘ bg)) := by
    rw [← id_tensorHom Bp σB.inv, tensorHom_comp_tensorHom, Category.comp_id, hσ,
      ← id_tensorHom Ap σA.inv, tensorHom_comp_tensorHom, Category.id_comp]
  have e2 : ((cp ⊗ₘ cq) ⊗ₘ bg) ≫ (mB ▷ Bg) = (mA ▷ Ag) ≫ (cpq ⊗ₘ bg) := by
    rw [← tensorHom_id mB Bg, ← tensorHom_id mA Ag, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, ih]
  rw [reassoc_of% e1, associator_inv_naturality_assoc, reassoc_of% e2, hpq]

/-- The comparison isomorphisms commute with the multiplication isomorphisms of the two power
systems. -/
theorem compare_mul (S T : PowerSystem C) (β : S.gen ≅ T.gen) (p : ℕ) : ∀ q : ℕ,
    ((compare S T β p).hom ⊗ₘ (compare S T β q).hom) ≫ (T.mulIso p q).hom
      = (S.mulIso p q).hom ≫ (compare S T β (p + q)).hom
  | 0 => by
      rw [mulIso_zero, mulIso_zero, compare_zero]
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]
      exact compare_mul_aux_zero (compare S T β p).hom S.objZeroIso T.objZeroIso
  | q + 1 => by
      rw [mulIso_succ, mulIso_succ, compare_succ]
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        tensorIso_hom, Category.assoc]
      exact compare_mul_aux_succ (compare S T β p).hom (compare S T β q).hom β.hom
        (compare S T β (q + 1)).hom (compare S T β (p + q)).hom (compare S T β (p + q + 1)).hom
        (S.succIso q) (T.succIso q) (S.succIso (p + q)) (T.succIso (p + q))
        (S.mulIso p q).hom (T.mulIso p q).hom
        (tensorHom_compare_comp_succIso S T β q)
        (tensorHom_compare_comp_succIso S T β (p + q))
        (compare_mul S T β p q)

end PowerSystem

end DCAG.Monoidal
