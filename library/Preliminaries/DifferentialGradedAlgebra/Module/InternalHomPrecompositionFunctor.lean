/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/InternalHomPrecompositionFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.DGCategory
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DifferentialGradedAlgebra.Module.InternalHomFunctor
public import Preliminaries.DifferentialGradedAlgebra.Endomorphism.BimoduleDefs
public import Preliminaries.DifferentialGradedAlgebra.Module.DGCategoryComp
public import Preliminaries.DifferentialGradedAlgebra.Module.InternalHomPresentation

/-! # Precomposition as a transformation of internal hom functors

Let `f : M ⟶ N` be a homomorphism of differential graded `(A, B)`-bimodules. Precomposition with
`f` is a homomorphism `Hom^•_B(N, P) ⟶ Hom^•_B(M, P)` of right differential graded `A`-modules
for every right differential graded `B`-module `P`
(`DifferentialGraded.Bimodule.precompHom`), and it commutes strictly with postcomposition by a
homogeneous map `P → Q`, since the two act on opposite sides of a homogeneous map `N → P`. It is
therefore a natural transformation of the internal hom functors of Tag 0FQQ, in the direction
opposite to `f`: of the differential graded functors, and hence of the induced functors on the
homotopy categories.

## Implementation notes

The internal hom functor is `DifferentialGradedModule.homDGFunctorData`, whose value at `P` is
`DifferentialGradedModule.homModulePresentation A B N L P`; the identification is the `obj_eq`
field of the data and holds by definitional unfolding, so no transport along it intervenes.
Strict naturality is checked on homogeneous elements, where both composites are the triple
composite of the homogeneous maps involved, and is transported to the homotopy categories by
`DGCategory.DGNatTrans.onK`.

Functoriality is proved at the level of the differential graded transformation, where the
components are homomorphisms of differential graded modules rather than homotopy classes, so the
two identities are equalities of homomorphisms and descend to the homotopy categories formally.

## References

* [Stacks Project, Tag 0BYV](https://stacks.math.columbia.edu/tag/0BYV); the internal hom
  functor is [Tag 0FQQ](https://stacks.math.columbia.edu/tag/0FQQ).
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra R}

/-- The chosen presentation of the internal hom out of a differential graded bimodule, namely the
value of the differential graded internal hom functor of Tag 0FQQ. -/
abbrev homPresentation (X : Bimodule A B) (P : DifferentialGradedModule B) :
    HomModuleData A B X.rightModule P X.leftAction :=
  homModulePresentation A B X.rightModule X.leftAction P

end DifferentialGraded.Bimodule

end
