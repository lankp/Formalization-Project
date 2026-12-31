/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraDescentTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraDescentHom
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraIdentityGenerator

/-!
# Descent of sheaves of graded algebras along isomorphisms
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe t a v u

namespace SheafOfModules.GradedAlgebra

section Transport

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}
  {A B : GradedAlgebra.{t, a} R}

/-- If `φ : A ⟶ B` is an isomorphism in degree `n`, then a section that annihilates `B_n`
annihilates `A_n`. -/
theorem UnitalHom.smul_piece_eq_zero (φ : UnitalHom A B) (n : ℤ) [IsIso (φ.app n)] {V : Cᵒᵖ}
    {b : R.obj.obj V} (hB : ∀ m : (B.piece n).val.obj V, b • m = 0)
    (m : (A.piece n).val.obj V) : b • m = 0 := by
  have hrt : (inv (φ.app n)).val.app V ((φ.app n).val.app V m) = m :=
    congrFun (congrArg (fun g ↦ ⇑(ConcreteCategory.hom
      ((_root_.SheafOfModules.Hom.val g).app V))) (IsIso.hom_inv_id (φ.app n))) m
  calc b • m = b • (inv (φ.app n)).val.app V ((φ.app n).val.app V m) := by rw [hrt]
    _ = (inv (φ.app n)).val.app V (b • (φ.app n).val.app V m) := (map_smul _ _ _).symm
    _ = (inv (φ.app n)).val.app V 0 := by rw [hB]
    _ = 0 := map_zero _

end Transport

section Link

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R R' : Sheaf J RingCat.{t}}
  (α : R ⟶ R') [Presheaf.IsLocallySurjective J α.hom] {A B : GradedAlgebra.{t, t} R}
  (hA : ∀ (n : ℤ) (V : Cᵒᵖ) (b : R.obj.obj V), b ∈ RingHom.ker (α.hom.app V).hom →
    ∀ m : (A.piece n).val.obj V, b • m = 0)
  (hB : ∀ (n : ℤ) (V : Cᵒᵖ) (b : R.obj.obj V), b ∈ RingHom.ker (α.hom.app V).hom →
    ∀ m : (B.piece n).val.obj V, b • m = 0)

/-- If `A ≅ B` in each degree and the descent of `B` is an exterior algebra, then so is that of `A`.
-/
theorem isExteriorAlgebra_id_descend_of_degreewiseIso (φ : UnitalHom A B)
    (hφ : ∀ n, IsIso (φ.app n))
    (h : IsExteriorAlgebra (descend α B hB) (𝟙 ((descend α B hB).piece 1))) :
    IsExteriorAlgebra (descend α A hA) (𝟙 ((descend α A hA).piece 1)) :=
  have : ∀ n, IsIso (φ.app n) := hφ
  h.id_of_degreewiseIso (φ.descend α hA hB)

end Link

end SheafOfModules.GradedAlgebra
