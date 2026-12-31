/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/KInjectiveHomotopy.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective

/-!
# Morphisms into a K-injective complex that agree in the derived category are homotopic

## Main definitions

* `CochainComplex.homotopyOfQMapEq`: a homotopy between two morphisms of complexes into a
  K-injective complex that agree in the derived category.

## References

* [Stacks Project, Lemma 13.31.2 (Tag 070G)](https://stacks.math.columbia.edu/tag/070G)
-/

@[expose] public section

open CategoryTheory

universe w v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Two morphisms of complexes into a K-injective complex that agree in the derived category agree
in the homotopy category. -/
theorem quotient_map_eq_of_Q_map_eq {K I : CochainComplex C ℤ} [I.IsKInjective]
    {f g : K ⟶ I} (h : DerivedCategory.Q.map f = DerivedCategory.Q.map g) :
    (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f =
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map g := by
  apply (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K) I).injective
  have h1 := DerivedCategory.quotientCompQhIso_hom_naturality (C := C) f
  have h2 := DerivedCategory.quotientCompQhIso_hom_naturality (C := C) g
  rw [h] at h1
  exact (cancel_mono _).mp (h1.trans h2.symm)

/-- A homotopy between two morphisms of complexes into a K-injective complex that agree in the
derived category. -/
noncomputable def homotopyOfQMapEq {K I : CochainComplex C ℤ} [I.IsKInjective]
    {f g : K ⟶ I} (h : DerivedCategory.Q.map f = DerivedCategory.Q.map g) :
    Homotopy f g :=
  HomotopyCategory.homotopyOfEq _ _ (quotient_map_eq_of_Q_map_eq h)

end CochainComplex

end
