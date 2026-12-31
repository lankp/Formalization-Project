/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Injectives/Ext/SpectralSequenceIntoFunctoriality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.Embedding.TruncLEDegreewise
public import Preliminaries.DerivedCategories.Resolution.InjectiveResolution
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.Convergence
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Canonical
public import Preliminaries.HomologicalAlgebra.FilteredComplex.CanonicalTruncation
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.Tower
public import Preliminaries.Injectives.FilteredComplex.KInjectiveResolution
public import Preliminaries.Injectives.KInjective.Enlargement
public import Preliminaries.CohomologyOnSites.Cech.RightDerivedSheafToPresheaf

/-!
# Functoriality of the cohomology of Hom complexes

## Main results

* `DCAG.Injectives.isIso_homologyMap_homComplexPostcomp`: a morphism `X ⟶ Y` induces an isomorphism
  on the cohomology of the complexes `Hom(P, X)` and `Hom(P, Y)` if it does on the morphisms from
  `P` in the homotopy category.

## References

* [Stacks Project, Tag 0G1Y](https://stacks.math.columbia.edu/tag/0G1Y)
-/

@[expose] public noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits Opposite
open CochainComplex.HomComplex

namespace DCAG.Injectives

section HomComplexPostcomp

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The morphism that `g : X ⟶ Y` induces on the `n`-th cohomology of the complexes `Hom(P, X)`
and `Hom(P, Y)` is an isomorphism if composition with `g⟦n⟧` is bijective on the morphisms from
`P` in the homotopy category. -/
theorem isIso_homologyMap_homComplexPostcomp (P : CochainComplex A ℤ)
    {X Y : CochainComplex A ℤ} (g : X ⟶ Y) (n : ℤ)
    (h : Function.Bijective
      (fun a : (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj P ⟶
          (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj (X⟦n⟧) ↦
        a ≫ (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map (g⟦n⟧'))) :
    IsIso (HomologicalComplex.homologyMap (homComplexPostcomp P g) n) := by
  have hb (Z : CochainComplex A ℤ) := CohomologyClass.toHom_bijective P Z n
  have hcomm : (fun a ↦ a ≫ (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map (g⟦n⟧')) ∘
      CohomologyClass.toHom = CohomologyClass.toHom ∘ cohomologyClassPostcomp P g n :=
    funext fun c ↦ (toHom_cohomologyClassPostcomp g n c).symm
  have hbij : Function.Bijective (cohomologyClassPostcomp P g n) := by
    rw [← Function.Bijective.of_comp_iff' (hb Y), ← hcomm]
    exact h.comp (hb X)
  have hcomp : cohomologyClassPostcomp P g n ∘ homologyAddEquiv P X n =
      homologyAddEquiv P Y n ∘ HomologicalComplex.homologyMap (homComplexPostcomp P g) n :=
    funext fun x ↦ homologyAddEquiv_postcomp P g n x
  refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
  rw [← Function.Bijective.of_comp_iff' (homologyAddEquiv P Y n).bijective, ← hcomp]
  exact hbij.comp (homologyAddEquiv P X n).bijective

end HomComplexPostcomp

end DCAG.Injectives
