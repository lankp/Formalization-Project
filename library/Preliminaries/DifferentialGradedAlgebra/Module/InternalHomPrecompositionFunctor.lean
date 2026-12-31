/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/InternalHomPrecompositionFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.DGCategory
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DifferentialGradedAlgebra.Module.InternalHomFunctor
public import Preliminaries.DifferentialGradedAlgebra.Endomorphism.BimoduleDefs
public import Preliminaries.DifferentialGradedAlgebra.Module.DGCategoryComp
public import Preliminaries.DifferentialGradedAlgebra.Module.InternalHomPresentation

/-! # The internal hom out of a differential graded bimodule

Let `A` and `B` be differential graded algebras, `X` a differential graded `(A, B)`-bimodule and `P`
a right differential graded `B`-module. The internal hom `Hom^•_B(X, P)` is a right differential
graded `A`-module, functorial in `P` ([Stacks, Tag 0FQQ]).

## Main definitions

* `DifferentialGraded.Bimodule.homPresentation`: the value of the internal hom functor at `P`, as a
  presentation of `Hom^•_B(X, P)`.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra R}

/-- The chosen presentation of the internal hom out of a differential graded bimodule, namely the
value of the differential graded internal hom functor `Hom^•_B(X, -)` at `P`. -/
abbrev homPresentation (X : Bimodule A B) (P : DifferentialGradedModule B) :
    HomModuleData A B X.rightModule P X.leftAction :=
  homModulePresentation A B X.rightModule X.leftAction P

end DifferentialGraded.Bimodule

end
