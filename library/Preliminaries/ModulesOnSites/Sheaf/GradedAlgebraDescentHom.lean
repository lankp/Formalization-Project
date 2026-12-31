/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraDescentHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.ExteriorAlgebraPullback
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraDescent
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful

/-!
# Descent of homomorphisms of sheaves of graded algebras
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u t

namespace DCAG.SheafOfModules.ChangeOfRings

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R R' : Sheaf J RingCat.{t}} (α : R ⟶ R') [Presheaf.IsLocallySurjective J α.hom]
  {G₁ G₂ : SheafOfModules.{t} R}
  (hG₁ : ∀ (X : Cᵒᵖ) (b : R.obj.obj X), b ∈ RingHom.ker (α.hom.app X).hom →
    ∀ m : G₁.val.obj X, b • m = 0)
  (hG₂ : ∀ (X : Cᵒᵖ) (b : R.obj.obj X), b ∈ RingHom.ker (α.hom.app X).hom →
    ∀ m : G₂.val.obj X, b • m = 0)

/-- A morphism of `R`-modules annihilated by the kernel of `α : R ⟶ R'`, as one of `R'`-modules. -/
def liftedSheafMap (f : G₁ ⟶ G₂) : liftedSheaf α G₁ hG₁ ⟶ liftedSheaf α G₂ hG₂ :=
  (fullyFaithfulOfIsLocallySurjective.{t} α).preimage
    ((restrictScalarsLiftedSheafIso α G₁ hG₁).hom ≫ f ≫
      (restrictScalarsLiftedSheafIso α G₂ hG₂).inv)

/-- The restriction of scalars of `liftedSheafMap` is the given morphism. -/
theorem restrictScalars_map_liftedSheafMap (f : G₁ ⟶ G₂) :
    (SheafOfModules.restrictScalars.{t} α).map (liftedSheafMap α hG₁ hG₂ f) =
      (restrictScalarsLiftedSheafIso α G₁ hG₁).hom ≫ f ≫
        (restrictScalarsLiftedSheafIso α G₂ hG₂).inv :=
  (fullyFaithfulOfIsLocallySurjective.{t} α).map_preimage _

/-- `liftedSheafMap α hG₁ hG₂ f` is `f` on sections. -/
theorem liftedSheafMap_val_app (f : G₁ ⟶ G₂) (U : Cᵒᵖ)
    (x : (liftedSheaf α G₁ hG₁).val.obj U) :
    (liftedSheafMap α hG₁ hG₂ f).val.app U x = f.val.app U x :=
  ConcreteCategory.congr_hom
    (congrArg (fun g ↦ (SheafOfModules.Hom.val g).app U)
      (restrictScalars_map_liftedSheafMap α hG₁ hG₂ f)) x

/-- `liftedSheafMap` of an isomorphism is one. -/
instance isIso_liftedSheafMap (f : G₁ ⟶ G₂) [IsIso f] :
    IsIso (liftedSheafMap α hG₁ hG₂ f) := by
  have : IsIso ((SheafOfModules.restrictScalars.{t} α).map (liftedSheafMap α hG₁ hG₂ f)) := by
    rw [restrictScalars_map_liftedSheafMap]
    infer_instance
  exact (fullyFaithfulOfIsLocallySurjective.{t} α).isIso_of_isIso_map _

end DCAG.SheafOfModules.ChangeOfRings

namespace SheafOfModules.GradedAlgebra

open DCAG.SheafOfModules.ChangeOfRings

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R R' : Sheaf J RingCat.{t}} (α : R ⟶ R') [Presheaf.IsLocallySurjective J α.hom]
  {A B : GradedAlgebra.{t, t} R}
  (hA : ∀ (n : ℤ) (X : Cᵒᵖ) (b : R.obj.obj X), b ∈ RingHom.ker (α.hom.app X).hom →
    ∀ m : (A.piece n).val.obj X, b • m = 0)
  (hB : ∀ (n : ℤ) (X : Cᵒᵖ) (b : R.obj.obj X), b ∈ RingHom.ker (α.hom.app X).hom →
    ∀ m : (B.piece n).val.obj X, b • m = 0)

/-- The descent of a homomorphism of sheaves of graded algebras to `R'`. -/
def UnitalHom.descend (g : UnitalHom A B) :
    UnitalHom (GradedAlgebra.descend α A hA) (GradedAlgebra.descend α B hB) where
  app n := liftedSheafMap α (hA n) (hB n) (g.app n)
  map_mul i j U x y :=
    (liftedSheafMap_val_app α (hA (i + j)) (hB (i + j)) (g.app (i + j)) U
      (((GradedAlgebra.descend α A hA).mul i j).app U x y)).trans <|
    (g.map_mul i j U x y).trans <|
      congrArg₂ (fun a b ↦ ((GradedAlgebra.descend α B hB).mul i j).app U a b)
        (liftedSheafMap_val_app α (hA i) (hB i) (g.app i) U x).symm
        (liftedSheafMap_val_app α (hA j) (hB j) (g.app j) U y).symm
  map_one U :=
    (liftedSheafMap_val_app α (hA 0) (hB 0) (g.app 0) U
      ((GradedAlgebra.descend α A hA).one.eval U)).trans (g.map_one U)

/-- The components of `g.descend α hA hB` are the `liftedSheafMap` of those of `g`. -/
@[simp] theorem UnitalHom.descend_app (g : UnitalHom A B) (n : ℤ) :
    (g.descend α hA hB).app n = liftedSheafMap α (hA n) (hB n) (g.app n) :=
  rfl

/-- If `g` is an isomorphism in degree `n`, then so is its descent. -/
instance UnitalHom.isIso_descend_app (g : UnitalHom A B) (n : ℤ) [IsIso (g.app n)] :
    IsIso ((g.descend α hA hB).app n) :=
  isIso_liftedSheafMap α (hA n) (hB n) (g.app n)

end SheafOfModules.GradedAlgebra
