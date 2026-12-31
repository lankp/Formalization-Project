/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/RegularModuleRepresents.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DifferentialGradedAlgebra.HomotopyCategoryShift
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorHomAdjunction
public import Preliminaries.DifferentialGradedAlgebra.Module.ExtLinear
public import Preliminaries.DifferentialGradedAlgebra.Module.InternalHomCohomology
public import Preliminaries.DifferentialGradedAlgebra.Module.InternalHomShiftFunctor
public import Preliminaries.DerivedCategories.Absolute
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedHomOrthogonal
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedHomFunctor
public import Preliminaries.DifferentialGradedAlgebra.Module.RegularModuleCohomology

/-! # The regular module represents cohomology on the derived category

Let `(A, d)` be a differential graded algebra over a commutative ring `R`, regarded as a right
differential graded module over itself. For every object `X` of the derived category `D(A, d)`
and every `n` there is an isomorphism of `R`-modules
$$H^n(X) \longrightarrow \Hom_{D(A, d)}(A, X[n]),$$
natural in `X`.

## Main definitions

* `DifferentialGradedAlgebra.idHom`: the identity homomorphism of a differential graded algebra.
* `DifferentialGradedModule.regularShiftCompare`: the comparison between the image in `D(A, d)`
  of the shifted regular module and the shift of its image.

## References

* [Stacks Project, Tag 0CS5](https://stacks.math.columbia.edu/tag/0CS5) for the cohomology of
  derived Hom, [Tag 0BYX](https://stacks.math.columbia.edu/tag/0BYX) for derived Hom out of the
  regular bimodule, and [Tag 09K1](https://stacks.math.columbia.edu/tag/09K1) for the
  homotopy-category form.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGradedAlgebra

variable {R : Type u} [CommRing R]

/-- The identity homomorphism of a differential graded algebra. -/
def idHom (A : DifferentialGradedAlgebra R) : A.Hom A where
  toAlgebraHom := AlgHom.id R A.A
  map_grading _ _ ha := ha
  map_d _ := rfl

/-- The underlying algebra homomorphism of `DifferentialGradedAlgebra.idHom A` is the identity. -/
@[simp] theorem idHom_toAlgebraHom (A : DifferentialGradedAlgebra R) :
    (idHom A).toAlgebraHom = AlgHom.id R A.A :=
  rfl

end DifferentialGradedAlgebra

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] (A : DifferentialGradedAlgebra R)

/-! ### The cohomology of the algebra, read in the derived category -/

/-- The image in `D(A, d)` of the `k`-th shift of the regular module, identified with the `k`-th
shift of its image: the comparison isomorphism of the quotient functor onto the homotopy
category, followed by that of the localization functor. -/
def regularShiftCompare (k : ℤ) :
    (quasiIsomorphisms A).Q.obj ((toHomotopyCategory A).obj ((regularModule A).shift k)) ≅
      ((quasiIsomorphisms A).Q.obj ((toHomotopyCategory A).obj (regularModule A)))⟦k⟧ :=
  (quasiIsomorphisms A).Q.mapIso (quotientShiftIso (regularModule A) k) ≪≫
    ((quasiIsomorphisms A).Q.commShiftIso k).app ((toHomotopyCategory A).obj (regularModule A))

end DifferentialGradedModule

end
