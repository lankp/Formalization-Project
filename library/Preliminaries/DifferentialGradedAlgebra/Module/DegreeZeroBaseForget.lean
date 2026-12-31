/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DegreeZeroBaseForget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.DegreeZeroAlgebra

/-!
# Complexes of `R`-modules as differential graded modules over `R`

A complex `K` of `R`-modules is a differential graded module over `R` in degree zero, and the
underlying complex of that module is `K`.

## Main definitions

* `DifferentialGradedModule.degreeZeroTotalForgetSelfIso`: the natural isomorphism

## References

* [Stacks Project, Tag 09JI](https://stacks.math.columbia.edu/tag/09JI)
-/

@[expose] public section

open CategoryTheory DifferentialGradedAlgebra

universe u

namespace DifferentialGradedModule

/-- The composite `CochainComplex (ModuleCat R) ℤ ⥤ Mod(R, d) ⥤ CochainComplex (ModuleCat R) ℤ` is
the identity. -/
noncomputable def degreeZeroTotalForgetSelfIso (R : Type u) [CommRing R] :
    degreeZeroTotalFunctor R R ⋙ forgetToCochainComplex (degreeZero R R) ≅
      𝟭 (CochainComplex (ModuleCat.{u} R) ℤ) :=
  degreeZeroTotalForgetIso ≪≫
    NatIso.mapHomologicalComplex
        (ModuleCat.restrictScalarsId'.{u} (algebraMap R R) rfl) (ComplexShape.up ℤ) ≪≫
      Functor.mapHomologicalComplexIdIso (ModuleCat.{u} R) (ComplexShape.up ℤ)

end DifferentialGradedModule

end
