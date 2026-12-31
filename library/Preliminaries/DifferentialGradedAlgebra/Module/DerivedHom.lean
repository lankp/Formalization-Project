/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedFunctorCriterion
public import Preliminaries.DifferentialGradedAlgebra.Module.InternalHomFunctor

/-!
# The right derived functor of `Hom_B(N, -)`

Let `N` be a differential graded `(A, B)`-bimodule.

## Main definitions

* `DifferentialGradedModule.homToDerivedCategory`: the functor `Hom_B(N, -) : K(B, d) ⥤ D(A, d)`.
* `DifferentialGradedModule.DerivedHomData`: a right derived functor
  `RHom(N, -) : D(B, d) ⥤ D(A, d)`.
* `DifferentialGradedModule.DerivedHomData.ofResolutions`: it exists if every module has a
  quasi-isomorphism into a module `I` with `Hom_{K(B, d)}(M, I) = 0` for all acyclic `M`.

## References

* [Stacks Project, Tag 09LI](https://stacks.math.columbia.edu/tag/09LI)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace DifferentialGradedModule

universe u

variable {R : Type u} [CommRing R] (A B : DifferentialGradedAlgebra R)
  (N : DifferentialGradedModule B) (L : BimoduleStructure A B N)

/-- The functor to be right derived: internal Hom out of `N` on homotopy categories, followed by
localization of the target at the quasi-isomorphisms of differential graded `A`-modules. -/
def homToDerivedCategory :
    HomotopyCategory B ⥤ (quasiIsomorphisms A).Localization :=
  homHomotopyCategoryFunctor A B N L ⋙ (quasiIsomorphisms A).Q

/-- A right derived functor `RHom(N, -) : D(B, d) ⥤ D(A, d)` of `Hom_B(N, -) : K(B, d) ⥤ D(A, d)`.
-/
structure DerivedHomData where
  /-- The derived functor `RHom(N, -) : D(B, d) ⥤ D(A, d)`. -/
  functor : (quasiIsomorphisms B).Localization ⥤ (quasiIsomorphisms A).Localization
  /-- The morphism `Hom_B(N, M) ⟶ RHom(N, M)`, natural in `M`. -/
  comparison : homToDerivedCategory A B N L ⟶ (quasiIsomorphisms B).Q ⋙ functor
  /-- The right derived functor is defined at every object of `K(B, d)`. -/
  derivable : (homToDerivedCategory A B N L).IsRightDerivable (quasiIsomorphisms B)
  /-- The functor is the left Kan extension of `Hom_B(N, -)` along `K(B, d) ⥤ D(B, d)`. -/
  isRightDerived : functor.IsRightDerivedFunctor comparison (quasiIsomorphisms B)

namespace DerivedHomData

/-- If every module has a quasi-isomorphism into a module `I` with `Hom_{K(B, d)}(M, I) = 0` for all
acyclic `M`, then `Hom_B(N, -)` has a right derived functor. -/
def ofResolutions
    (hres : ∀ M : DifferentialGradedModule B, ∃ (I : DifferentialGradedModule B) (f : M ⟶ I),
      QuasiIso ((forgetToCochainComplex B).map f) ∧
        (acyclic B).rightOrthogonal ((toHomotopyCategory B).obj I)) :
    DerivedHomData A B N L :=
  haveI : (homToDerivedCategory A B N L).HasRightDerivedFunctor (quasiIsomorphisms B) :=
    hasRightDerivedFunctor_of_exists_quasiIso_rightOrthogonal B _ hres
  { functor := (homToDerivedCategory A B N L).totalRightDerived
      (quasiIsomorphisms B).Q (quasiIsomorphisms B)
    comparison := (homToDerivedCategory A B N L).totalRightDerivedUnit
      (quasiIsomorphisms B).Q (quasiIsomorphisms B)
    derivable := isRightDerivable_of_exists_quasiIso_rightOrthogonal B _ hres
    isRightDerived := inferInstance }

end DerivedHomData

end DifferentialGradedModule

end
