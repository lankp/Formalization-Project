/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Koszul/Sheaf/Differential.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Contraction

/-!
# The Koszul differential of a presheaf of modules

## Main definitions

* `PresheafOfModules.ExteriorFunctional`: a linear form on a presheaf of modules: linear forms on
  the sections over every object, compatible with restriction.
* `PresheafOfModules.exteriorKoszulD`: the Koszul differential `⋀^{n+1} F ⟶ ⋀^n F` of a linear form:
  contraction on the sections over every object.

## Main results

* `PresheafOfModules.exteriorAlgebraPieceVal_exteriorKoszulD`: on sections, the Koszul differential
  is contraction by the linear form.
* `PresheafOfModules.exteriorKoszulD_comp_exteriorKoszulD`: the square of the Koszul differential is
  zero.

## References

* [Stacks Project, Tag 062K](https://stacks.math.columbia.edu/tag/062K)
-/

@[expose] public section

open CategoryTheory Opposite

open scoped ExteriorAlgebra

universe v u w a

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}

/-- A linear form on a presheaf of modules: linear forms on the sections over every object,
compatible with restriction. -/
structure ExteriorFunctional (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)) where
  /-- The linear form on the sections over an object. -/
  dual (X : Cᵒᵖ) : Module.Dual ((O ⋙ forget₂ CommRingCat RingCat).obj X) (F.obj X)
  /-- The linear forms are compatible with restriction. -/
  naturality {X Y : Cᵒᵖ} (f : X ⟶ Y) (m : F.obj X) :
    ((O ⋙ forget₂ CommRingCat RingCat).map f).hom (dual X m) = dual Y (F.map f m)

variable (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat))

/-- The Koszul differential `⋀^{n+1} F ⟶ ⋀^n F` of a linear form: contraction on the sections over
every object. -/
@[sga "7 XII 1.3.1" "more general"]
noncomputable def exteriorKoszulD (φ : ExteriorFunctional.{v, u, w, a} F) (n : ℤ) :
    exteriorAlgebraPiece (n + 1) F ⟶ exteriorAlgebraPiece n F where
  app X := ModuleCat.ofHom (Koszul.intPowD (φ.dual X) n)
  naturality f := ModuleCat.hom_ext (LinearMap.ext fun _x ↦ Subtype.ext
    (Koszul.mapₛₗ_contraction _ (F.restrictₛₗ f) (φ.dual _) (φ.dual _)
      (fun e ↦ φ.naturality f e) _).symm)

variable (φ : ExteriorFunctional.{v, u, w, a} F)

/-- On sections, the Koszul differential is contraction by the linear form. -/
theorem exteriorAlgebraPieceVal_exteriorKoszulD (n : ℤ) (X : Cᵒᵖ)
    (x : (exteriorAlgebraPiece (n + 1) F).obj X) :
    exteriorAlgebraPieceVal n F X (Hom.app (exteriorKoszulD F φ n) X x) =
      Koszul.contraction (φ.dual X) (exteriorAlgebraPieceVal (n + 1) F X x) :=
  rfl

/-- The square of the Koszul differential is zero. -/
theorem exteriorKoszulD_comp_exteriorKoszulD (n : ℤ) :
    exteriorKoszulD F φ (n + 1) ≫ exteriorKoszulD F φ n = 0 := by
  refine hom_ext fun X ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  refine exteriorAlgebraPieceVal_injective n F X ?_
  rw [exteriorAlgebraPieceVal]
  exact CliffordAlgebra.contractLeft_contractLeft (φ.dual X)
    (exteriorAlgebraPieceVal (n + 1 + 1) F X x)

end PresheafOfModules

end
