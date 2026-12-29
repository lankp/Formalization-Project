/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/Cech/TotalComplexRefinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Biproducts
public import Mathlib.Algebra.Category.Grp.LargeColimits
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplex
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Preliminaries.Tags.StacksAttribute

/-!
# The map on total Čech complexes induced by a refinement

Let `C` be a category with finite products, let `U : I → C` and `V : J → C` be two families of
objects, and let `t : V ⟶ U` be a refinement of the first by the second, that is a morphism of
the associated formal coproducts: a map `t : J → I` on indices together with morphisms
`V_j ⟶ U_{t j}`. For a complex of abelian presheaves `F^•` on `C`, restriction along the
components of `t` gives a map of total Čech complexes

`T_t : Tot(Č^•(U, F^•)) ⟶ Tot(Č^•(V, F^•))`,

natural in `F^•`. This is the transformation of Stacks 08BM, used there to compare the Čech
complexes of two coverings and to pass to the limit over refinements.

## Main definitions

* `DCAG.Cech.cechComplexFunctorInt`: the nonnegatively graded Čech complex of a family,
  regarded as a complex indexed by the integers.
* `DCAG.Cech.cechBicomplexFunctor` and `DCAG.Cech.cechTotalComplexFunctor`: the Čech
  construction applied degreewise to a complex of presheaves, and the total complex of the
  resulting bicomplex.

## Implementation notes

A refinement is represented by a morphism of formal coproducts
`FormalCoproduct.mk J V ⟶ FormalCoproduct.mk I U`; its index map is the function `t` of the
source and its component morphisms are the inclusions of the members of the refining family.
The component formula `cechMap_f` says, in every Čech degree, that the map is restriction
along the corresponding power `FormalCoproduct.powerMap` of `t`, so the transformation cannot
be replaced by an unrelated natural map.

Mathlib's Čech complex of a family is indexed by `ℕ`, so it is first extended by zero to a
`ℤ`-indexed complex along `embeddingUpNat`; the Čech degree is then the first degree of the
resulting double complex, and the two integer gradings are totalized. The hypotheses that the
Čech-complex functor preserves zero morphisms and that the relevant bicomplexes have total
complexes are carried as fields of the structure rather than as instance arguments, because
they are what makes the two totalizations in the statement exist and they must be the same
witnesses on both sides of `map_eq`.

## References

* [Stacks Project, Tag 08BM](https://stacks.math.columbia.edu/tag/08BM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

universe w v u

namespace DCAG.Cech

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]

/-- The Čech complex of a family, extended by zero from nonnegative degrees to an
integer-indexed cochain complex. -/
noncomputable def cechComplexFunctorInt {I : Type w} (U : I → C) :
    (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ CochainComplex AddCommGrpCat.{w} ℤ :=
  CategoryTheory.cechComplexFunctor U ⋙
    embeddingUpNat.extendFunctor AddCommGrpCat.{w}

/-- Applying the integer-indexed Čech complex degreewise to a complex of presheaves, with the
Čech degree placed first. -/
noncomputable def cechBicomplexFunctor {I : Type w} (U : I → C)
    [(CategoryTheory.cechComplexFunctor (A := AddCommGrpCat.{w}) U).PreservesZeroMorphisms] :
    CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ℤ ⥤
      HomologicalComplex₂ AddCommGrpCat.{w} (up ℤ) (up ℤ) :=
  (CategoryTheory.cechComplexFunctor U ⋙
      embeddingUpNat.extendFunctor AddCommGrpCat.{w}).mapHomologicalComplex (up ℤ) ⋙
    HomologicalComplex₂.flipFunctor AddCommGrpCat.{w} (up ℤ) (up ℤ)

/-- The functor sending a complex of presheaves to the total complex of its Čech bicomplex. -/
noncomputable def cechTotalComplexFunctor {I : Type w} (U : I → C)
    [(CategoryTheory.cechComplexFunctor (A := AddCommGrpCat.{w}) U).PreservesZeroMorphisms]
    [∀ (K : HomologicalComplex₂ AddCommGrpCat.{w} (up ℤ) (up ℤ)), K.HasTotal (up ℤ)] :
    CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ℤ ⥤ CochainComplex AddCommGrpCat.{w} ℤ :=
  cechBicomplexFunctor U ⋙
    HomologicalComplex₂.totalFunctor AddCommGrpCat.{w} (up ℤ) (up ℤ) (up ℤ)

end DCAG.Cech
