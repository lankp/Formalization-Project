/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraDegreeZeroIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.ExteriorAlgebraPullback
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.DegreeZero.Basic

/-!
# Homomorphisms of graded algebras in degree zero

## References

* [Stacks Project, Tag 0BQY](https://stacks.math.columbia.edu/tag/0BQY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u w

namespace SheafOfModules.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- Let `e : A₀ ≅ R` take `1` to `1`. Then it takes `c · 1` to `c`. -/
theorem pieceZeroIsoUnit_smul_one (A : GradedAlgebra.{w, w} R)
    (e : A.piece 0 ≅ SheafOfModules.unit R)
    (he : ∀ U : Cᵒᵖ, e.hom.val.app U (A.one.eval U) = (1 : R.obj.obj U)) (U : Cᵒᵖ)
    (c : R.obj.obj U) : e.hom.val.app U (c • A.one.eval U) = c := by
  rw [map_smul, he]
  exact _root_.mul_one c

/-- Let `e : A₀ ≅ R` take `1` to `1`. Then its inverse takes `c` to `c · 1`. -/
theorem inv_pieceZeroIsoUnit_apply (A : GradedAlgebra.{w, w} R)
    (e : A.piece 0 ≅ SheafOfModules.unit R)
    (he : ∀ U : Cᵒᵖ, e.hom.val.app U (A.one.eval U) = (1 : R.obj.obj U)) (U : Cᵒᵖ)
    (c : R.obj.obj U) : e.inv.val.app U c = c • A.one.eval U := by
  refine Eq.trans (congrArg (e.inv.val.app U)
    (pieceZeroIsoUnit_smul_one A e he U c).symm) ?_
  exact congrFun (congrArg (fun g ↦ ⇑(ConcreteCategory.hom
    ((SheafOfModules.Hom.val g).app U))) e.hom_inv_id) (c • A.one.eval U)

/-- Let `A` and `B` be graded algebras with isomorphisms `A₀ ≅ R` and `B₀ ≅ R` that take `1` to `1`.
Then every homomorphism `A ⟶ B` with `1 ↦ 1` is an isomorphism in degree zero. -/
theorem isIso_unitalHom_app_zero {A B : GradedAlgebra.{w, w} R}
    (e₁ : A.piece 0 ≅ SheafOfModules.unit R)
    (he₁ : ∀ U : Cᵒᵖ, e₁.hom.val.app U (A.one.eval U) = (1 : R.obj.obj U))
    (e₂ : B.piece 0 ≅ SheafOfModules.unit R)
    (he₂ : ∀ U : Cᵒᵖ, e₂.hom.val.app U (B.one.eval U) = (1 : R.obj.obj U))
    (g : UnitalHom A B) : IsIso (g.app 0) := by
  have hsec : ∀ (U : Cᵒᵖ) (c : R.obj.obj U),
      e₂.hom.val.app U ((g.app 0).val.app U (e₁.inv.val.app U c)) = c := by
    intro U c
    refine Eq.trans (congrArg (fun z ↦ e₂.hom.val.app U ((g.app 0).val.app U z))
      (inv_pieceZeroIsoUnit_apply A e₁ he₁ U c)) ?_
    refine Eq.trans (congrArg (e₂.hom.val.app U) (map_smul _ c (A.one.eval U))) ?_
    refine Eq.trans (congrArg (fun z ↦ e₂.hom.val.app U (c • z)) (g.map_one U)) ?_
    exact pieceZeroIsoUnit_smul_one B e₂ he₂ U c
  have key : e₁.inv ≫ g.app 0 ≫ e₂.hom = 𝟙 (SheafOfModules.unit R) :=
    SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦
      ModuleCat.hom_ext (LinearMap.ext (hsec U)))
  have hX : g.app 0 ≫ e₂.hom = e₁.hom :=
    ((Iso.inv_comp_eq e₁).mp key).trans (Category.comp_id _)
  rw [(Iso.eq_comp_inv e₂).mpr hX]
  infer_instance

end SheafOfModules.GradedAlgebra
