/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/KFlat/Closure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.BifunctorShift
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.MoreOnAlgebra.Homology.KFlat

/-!
# Translates of K-flat complexes are K-flat

## Main results

* `CochainComplex.KFlat.kFlat_shift`: a translate of a K-flat complex is K-flat.

## References

* [The Stacks Project, Tag 06XZ](https://stacks.math.columbia.edu/tag/06XZ), K-flatness.
* [The Stacks Project, Tag 06Y2](https://stacks.math.columbia.edu/tag/06Y2), two-out-of-three
  for a distinguished triangle.
* [The Stacks Project, Tag 06Y3](https://stacks.math.columbia.edu/tag/06Y3), filtered colimits.
* [The Stacks Project, Tag 0FNG](https://stacks.math.columbia.edu/tag/0FNG), the comparison of
  the total tensor product with the translation.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Limits

universe u v

namespace CochainComplex.KFlat

/-- A translate of a K-flat complex is K-flat. Tensoring with a fixed complex commutes with
the translation (Stacks 0FNG, the `Functor.CommShift` instance of
`Functor.map₂CochainComplex`), and a translate of an acyclic complex is acyclic. -/
theorem kFlat_shift {R : Type u} [CommRing R]
    (K : CochainComplex (ModuleCat.{max u v} R) ℤ) (hK : K.KFlat) (n : ℤ) :
    (K⟦n⟧).KFlat := by
  let _ := ModuleCat.liftedModuleMonoidalStruct.{u, v} (R := R)
  let _ := ModuleCat.liftedModuleMonoidal.{u, v} (R := R)
  intro M hM
  exact HomologicalComplex.Acyclic.of_iso
    ((((curriedTensor (ModuleCat.{max u v} R)).map₂CochainComplex.obj M).commShiftIso n).app K).symm
    (acyclic_shiftFunctor _ (hK M hM) n)

end CochainComplex.KFlat
