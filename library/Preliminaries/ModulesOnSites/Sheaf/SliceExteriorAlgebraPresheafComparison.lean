/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SliceExteriorAlgebraPresheafComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.HomogeneousProdLeft
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafificationRecognition
public import Preliminaries.ModulesOnSites.Sheaf.GradedSliceRestriction
public import Preliminaries.ModulesOnSites.Sheaf.TensorAlgebraInhabitant
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SlicePowerRestriction

/-!
# Exterior powers of a presheaf of modules and restriction to an object

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf Opposite PresheafOfModules
  DCAG.SheafOfModules.SliceSheafification

universe v u w

namespace DCAG.SheafOfModules.SliceExterior

section Comparison

variable {C : Type u} [Category.{v} C] (U : C) {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  (F : PresheafOfModules.{w} (O ⋙ forget₂ CommRingCat.{w} RingCat.{w}))

/-- The exterior powers of `F|_U`, zero in negative degrees. -/
abbrev sliceExtPowFamily : ℤ → PresheafOfModules.{w} ((Over.forget U).op ⋙ O ⋙
    forget₂ CommRingCat.{w} RingCat.{w}) :=
  DCAG.GradedAlgebra.extendFamily
    (fun k ↦ extPow (O := (Over.forget U).op ⋙ O) k ((sliceRestrict U (O := O)).obj F))

/-- The morphism from the exterior powers of `F|_U` to the restrictions of those of `F`. -/
def extendExtPowOver : (n : ℤ) → sliceExtPowFamily U F n ⟶
    (sliceRestrict U (O := O)).obj
      (DCAG.GradedAlgebra.extendFamily (fun k ↦ extPow k F) n)
  | Int.ofNat k => (extPowOverIso U k F).inv
  | Int.negSucc _ => 0

/-- The exterior powers of `F|_U` are the restrictions of those of `F`. -/
def extendExtPowOverIso : (n : ℤ) → (sliceExtPowFamily U F n ≅
    (sliceRestrict U (O := O)).obj
      (DCAG.GradedAlgebra.extendFamily (fun k ↦ extPow k F) n))
  | Int.ofNat k => (extPowOverIso U k F).symm
  | Int.negSucc _ =>
    { hom := 0
      inv := 0
      hom_inv_id := by ext X x; exact Subsingleton.elim (α := PUnit.{w + 1}) _ _
      inv_hom_id := by ext X x; exact Subsingleton.elim (α := PUnit.{w + 1}) _ _ }

/-- `extendExtPowOverIso` is `extendExtPowOver`. -/
theorem extendExtPowOverIso_hom :
    (n : ℤ) → (extendExtPowOverIso U F n).hom = extendExtPowOver U F n
  | Int.ofNat _ => rfl
  | Int.negSucc _ => rfl

/-- `extendExtPowOver` is an isomorphism. -/
instance isIso_extendExtPowOver (n : ℤ) : IsIso (extendExtPowOver U F n) :=
  extendExtPowOverIso_hom U F n ▸ (extendExtPowOverIso U F n).isIso_hom

/-- `extendExtPowOver` is an isomorphism of presheaves of abelian groups. -/
instance isIso_toPresheaf_map_extendExtPowOver (n : ℤ) :
    IsIso ((PresheafOfModules.toPresheaf ((Over.forget U).op ⋙ O ⋙
      forget₂ CommRingCat.{w} RingCat.{w})).map (extendExtPowOver U F n)) :=
  (PresheafOfModules.toPresheaf ((Over.forget U).op ⋙ O ⋙
    forget₂ CommRingCat.{w} RingCat.{w})).map_isIso _

/-- The restriction of a bilinear map of presheaves of modules to an object. -/
def sliceBilinear {M N Q : PresheafOfModules.{w} (O ⋙ forget₂ CommRingCat.{w} RingCat.{w})}
    (b : DCAG.BilinearMap M N Q) :
    DCAG.BilinearMap ((sliceRestrict U (O := O)).obj M) ((sliceRestrict U (O := O)).obj N)
      ((sliceRestrict U (O := O)).obj Q) where
  app V := b.app (op V.unop.left)
  map_smul_left V r x y := b.map_smul_left (op V.unop.left) r x y
  map_smul_right V r x y := b.map_smul_right (op V.unop.left) r x y
  naturality f x y := b.naturality f.unop.left.op x y

/-- `sliceBilinear U b` over `V ⟶ U` is `b` over `V`. -/
@[simp]
theorem sliceBilinear_app
    {M N Q : PresheafOfModules.{w} (O ⋙ forget₂ CommRingCat.{w} RingCat.{w})}
    (b : DCAG.BilinearMap M N Q) (V : (Over U)ᵒᵖ) :
    (sliceBilinear U b).app V = b.app (op V.unop.left) := rfl

/-- `extendExtPowOver` is multiplicative. -/
theorem extendExtPowOver_mul (i j : ℤ) (V : (Over U)ᵒᵖ)
    (x : (sliceExtPowFamily U F i).obj V) (y : (sliceExtPowFamily U F j).obj V) :
    PresheafOfModules.Hom.app (extendExtPowOver U F (i + j)) V
        (((PresheafOfModules.extPowGradedAlgebra (O := (Over.forget U).op ⋙ O)
          ((sliceRestrict U (O := O)).obj F)).extend.mul i j).app V x y) =
      (sliceBilinear U ((PresheafOfModules.extPowGradedAlgebra F).extend.mul i j)).app V
        (PresheafOfModules.Hom.app (extendExtPowOver U F i) V x)
        (PresheafOfModules.Hom.app (extendExtPowOver U F j) V y) := by
  have zero_case : ∀ (z : (sliceExtPowFamily U F (i + j)).obj V) w, z = 0 → w = 0 →
      PresheafOfModules.Hom.app (extendExtPowOver U F (i + j)) V z = w := by
    rintro z w rfl rfl
    exact map_zero _
  rcases lt_or_ge i 0 with hi | hi
  · exact zero_case _ _
      ((PresheafOfModules.extPowGradedAlgebra (O := (Over.forget U).op ⋙ O)
        ((sliceRestrict U (O := O)).obj F)).extendMul_app_eq_zero_of_neg_left hi j V x y)
      ((PresheafOfModules.extPowGradedAlgebra F).extendMul_app_eq_zero_of_neg_left hi j
        (op V.unop.left) _ _)
  rcases lt_or_ge j 0 with hj | hj
  · exact zero_case _ _
      ((PresheafOfModules.extPowGradedAlgebra (O := (Over.forget U).op ⋙ O)
        ((sliceRestrict U (O := O)).obj F)).extendMul_app_eq_zero_of_neg_right i hj V x y)
      ((PresheafOfModules.extPowGradedAlgebra F).extendMul_app_eq_zero_of_neg_right i hj
        (op V.unop.left) _ _)
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hj
  rfl

/-- `extendExtPowOver` respects the units. -/
theorem extendExtPowOver_one (V : (Over U)ᵒᵖ) :
    PresheafOfModules.Hom.app (extendExtPowOver U F 0) V
        ((PresheafOfModules.extPowGradedAlgebra (O := (Over.forget U).op ⋙ O)
          ((sliceRestrict U (O := O)).obj F)).extend.one.eval V) =
      (PresheafOfModules.extPowGradedAlgebra F).extend.one.eval (op V.unop.left) := rfl

end Comparison

end DCAG.SheafOfModules.SliceExterior
