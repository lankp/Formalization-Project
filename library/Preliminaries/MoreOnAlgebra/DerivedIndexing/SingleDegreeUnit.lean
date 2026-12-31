/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedIndexing/SingleDegreeUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# The derived-functor unit at a complex concentrated in one degree

Let `P : 𝒜 ⥤ ℬ` be an additive functor between abelian categories, `𝒜` with enough injectives, and
`ℱ` an object of `𝒜`.  The map `(Pℱ)[-q] ⟶ RP(ℱ[-q])` comes from the unit of the derived functor on
complexes.

## References

* [Stacks Project, Tag 0FMD](https://stacks.math.columbia.edu/tag/0FMD)
* [Stacks Project, Tag 0FLE](https://stacks.math.columbia.edu/tag/0FLE)
* [Stacks Project, Tag 09NU](https://stacks.math.columbia.edu/tag/09NU)
* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits

universe v v' u u' w w'

namespace DCAG.DerivedIndexing

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]

/-- On the unbounded derived category, the comparison of the single functor with the single
functor into the homotopy category is the comparison of the two localizations, evaluated at
the complex concentrated in degree `q`. This is the definition of
`DerivedCategory.singleFunctors` as the postcomposition of the single functors on complexes with
the localization: the only other factor is an associator, with identity components. -/
theorem singleFunctorIsoCompQh_hom_app (q : ℤ) (Z : C) :
    (DerivedCategory.singleFunctorIsoCompQh C q).hom.app Z =
      (DerivedCategory.quotientCompQhIso C).inv.app
        ((CochainComplex.singleFunctor C q).obj Z) := by
  change (DerivedCategory.quotientCompQhIso C).inv.app
      ((CochainComplex.singleFunctor C q).obj Z) ≫ 𝟙 _ = _
  exact Category.comp_id _

end DCAG.DerivedIndexing
