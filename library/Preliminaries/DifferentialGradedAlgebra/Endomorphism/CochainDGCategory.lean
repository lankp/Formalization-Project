/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Endomorphism/CochainDGCategory.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Preliminaries.DifferentialGradedAlgebra.DGCategory

/-!
# Cochain complexes of modules as a differential graded category

The cochain complexes of modules over a commutative ring `R` form a differential graded category
over `R`: the morphisms `K ⟶ L` of degree `n` are the cochains of degree `n`, with the usual
differential and composition. -/

@[expose] public section

open CategoryTheory CochainComplex CochainComplex.HomComplex

namespace CochainComplex

universe u

variable {R : Type u} [CommRing R]

/-- The Leibniz rule for the graded commutator differential on cochains, with the sign written as
the scalar `(-1 : R) ^ m.natAbs` rather than as an action of `ℤˣ`. -/
theorem moduleCatDGCategory_leibniz
    {K L M : CochainComplex (ModuleCat.{u} R) ℤ} {m n k : ℤ} (h : m + n = k)
    (g : Cochain L M m) (f : Cochain K L n) :
    δ k (k + 1) (f.comp g (show n + m = k by lia)) =
      f.comp (δ m (m + 1) g) (show n + (m + 1) = k + 1 by lia) +
        (-1 : R) ^ m.natAbs •
          (δ n (n + 1) f).comp g (show n + 1 + m = k + 1 by lia) := by
  have hd := δ_comp f g (show n + m = k by lia) (n + 1) (m + 1) (k + 1)
    (by lia) (by lia) (by lia)
  rw [Units.smul_def] at hd
  rw [← Int.cast_smul_eq_zsmul R (m.negOnePow : ℤ), Int.coe_negOnePow R m] at hd
  exact hd

/-- The differential graded category over `R` of cochain complexes of `R`-modules. -/
def moduleCatDGCategory (R : Type u) [CommRing R] :
    DGCategory.{u, u + 1, u} R where
  Obj := CochainComplex (ModuleCat.{u} R) ℤ
  Hom K L n := Cochain K L n
  addCommGroup _ _ _ := inferInstance
  module _ _ _ := inferInstance
  d {_ _ n} f := δ n (n + 1) f
  d_add {_ _ n} f g := δ_add n (n + 1) f g
  d_smul {_ _ n} r f := δ_smul n (n + 1) r f
  d_d {_ _ n} f := δ_δ n (n + 1) (n + 1 + 1) f
  comp {_ _ _ m n k} _ g f := f.comp g (show n + m = k by lia)
  comp_add_left {_ _ _ m n k} _ g₁ g₂ f :=
    Cochain.comp_add f g₁ g₂ (show n + m = k by lia)
  comp_add_right {_ _ _ m n k} _ g f₁ f₂ :=
    Cochain.add_comp f₁ f₂ g (show n + m = k by lia)
  comp_smul_left {_ _ _ m n k} _ r g f :=
    Cochain.comp_smul f r g (show n + m = k by lia)
  comp_smul_right {_ _ _ m n k} _ r g f :=
    Cochain.smul_comp r f g (show n + m = k by lia)
  leibniz h g f := moduleCatDGCategory_leibniz h g f
  assoc {_ _ _ _ l m n p q r} h₁ h₂ h₃ h₄ e g f :=
    Cochain.comp_assoc f g e (show n + m = p by lia) (show m + l = q by lia)
      (show n + m + l = r by lia)
  id K := Cochain.ofHom (𝟙 K)
  id_comp f := Cochain.comp_id f
  comp_id f := Cochain.id_comp f
  d_id K := δ_ofHom (p := (1 : ℤ)) (𝟙 K)

/-- The objects are the cochain complexes of `R`-modules. -/
@[simp]
theorem moduleCatDGCategory_Obj :
    (moduleCatDGCategory R).Obj = CochainComplex (ModuleCat.{u} R) ℤ := rfl

/-- The morphisms of degree `n` are the cochains of degree `n`. -/
@[simp]
theorem moduleCatDGCategory_Hom (K L : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    (moduleCatDGCategory R).Hom K L n = Cochain K L n := rfl

end CochainComplex
