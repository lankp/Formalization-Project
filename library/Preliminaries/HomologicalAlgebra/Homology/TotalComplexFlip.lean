/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/ChaoticSite/DerivedColimitPointResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.TotalComplexSymmetry
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# The total complex of the flip of a double complex

The isomorphism between the total complex of a double complex and that of its flip is natural.

## Main results

* `DCAG.TotalComplexQuasiIso.totalFlipIso_naturality`: this statement.
-/

@[expose] public noncomputable section

open CategoryTheory Limits HomologicalComplex ComplexShape

namespace DCAG.TotalComplexQuasiIso

universe v u

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The morphism between the flips that a morphism of double complexes induces. -/
abbrev flipHom {Z Z' : HomologicalComplex₂ A (up ℤ) (up ℤ)} (f : Z ⟶ Z') : Z.flip ⟶ Z'.flip :=
  (HomologicalComplex₂.flipFunctor A (up ℤ) (up ℤ)).map f

/-- The isomorphism between the total complex of the flip and that of the double complex is
natural. -/
lemma totalFlipIso_naturality {Z Z' : HomologicalComplex₂ A (up ℤ) (up ℤ)} (f : Z ⟶ Z')
    [Z.HasTotal (up ℤ)] [Z'.HasTotal (up ℤ)] :
    HomologicalComplex₂.total.map (flipHom f) (up ℤ) ≫ (Z'.totalFlipIso (up ℤ)).hom =
      (Z.totalFlipIso (up ℤ)).hom ≫ HomologicalComplex₂.total.map f (up ℤ) := by
  ext n p q h
  simp only [HomologicalComplex.comp_f, HomologicalComplex₂.ιTotal_map_assoc,
    HomologicalComplex₂.ιTotal_totalFlipIso_f_hom,
    HomologicalComplex₂.ιTotal_totalFlipIso_f_hom_assoc,
    Units.smul_def, HomologicalComplex₂.flipFunctor_map_f_f]
  rw (transparency := .default) [Preadditive.zsmul_comp, HomologicalComplex₂.ιTotal_map,
    Preadditive.comp_zsmul]
  rfl

end DCAG.TotalComplexQuasiIso

end
