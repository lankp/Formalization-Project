/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteTypeSubalgebraFiltered/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiniteTypeDominating.Basic

/-!
# The quasi-coherent subalgebras of finite type form a filtered category

## Main results

* `DCAG.AlgebraicGeometry.FiniteTypeSubalgebraFiltered.isFiltered_finiteTypeSubalgebra`: the
  statement for a quasi-coherent sheaf of algebras on a scheme.

## References

* [Stacks Project, Tag 05JT](https://stacks.math.columbia.edu/tag/05JT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.RelativeSpec

universe u

namespace DCAG.AlgebraicGeometry.FiniteTypeSubalgebraFiltered

/-- The quasi-coherent subalgebras of finite type of a quasi-coherent sheaf of algebras on a scheme
form a filtered category. -/
@[stacks 05JT "directedness"]
theorem isFiltered_finiteTypeSubalgebra {X : Scheme.{u}} (A : AlgebraSheaf X)
    (hA : AlgebraSheaf.IsQuasicoherent A) :
    IsFiltered (FiniteTypeSubalgebras.FiniteTypeSubalgebra A) :=
  FiniteTypeSubalgebras.isFiltered_of_exists_join A
    (FiniteTypeSubalgebras.nonempty_finiteTypeSubalgebra A hA)
    (FiniteTypeDominating.exists_join A hA)

end DCAG.AlgebraicGeometry.FiniteTypeSubalgebraFiltered
