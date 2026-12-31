/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/PropertyIResolutionExists.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.PropertyIResolutionQuasiIso
public import Preliminaries.DifferentialGradedAlgebra.Module.ResolutionFiltration
public import Preliminaries.Tags.StacksAttribute

/-!
# Resolutions with property (I)

Every right differential graded module has a quasi-isomorphism to a module with property (I).

## Main results

* `DifferentialGradedModule.exists_propertyI_resolution`: the resolution

## References

* [Stacks Project, Tag 09KU](https://stacks.math.columbia.edu/tag/09KU)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace DifferentialGradedModule

universe u

variable {R : Type u} [CommRing R]

/-- Every right differential graded module over `(A, d)` has a quasi-isomorphism to a differential
graded module with property (I). -/
@[stacks 09KU]
theorem exists_propertyI_resolution (A : DifferentialGradedAlgebra R)
    (M : DifferentialGradedModule A) :
    ∃ (I : DifferentialGradedModule A) (f : M ⟶ I),
      QuasiIso ((forgetToCochainComplex A).map f) ∧ Nonempty (PropertyIFiltration I) :=
  ⟨resolutionTotal M, resolutionAug M, quasiIso_resolutionAug M,
    ⟨resolutionPropertyIFiltration M⟩⟩

end DifferentialGradedModule

end
