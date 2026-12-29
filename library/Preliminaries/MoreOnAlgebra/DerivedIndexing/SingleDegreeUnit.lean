/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedIndexing/SingleDegreeUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorPlusResolution
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Composite

/-!
# The derived-functor unit at a complex concentrated in one degree

Let `P : 𝒜 ⥤ ℬ` be an additive functor between abelian categories, with `𝒜` having enough
injectives, and let `ℱ` be an object of `𝒜`. There are two canonical maps

`(Pℱ)[-q] ⟶ RP(ℱ[-q])`

in `D⁺(ℬ)` on offer, and they are built in different worlds. The first is assembled from the
morphism of complexes `HomologicalComplex.singleMapHomologicalComplex` identifying `P` of a
complex concentrated in degree `q` with the complex concentrated in degree `q` on `Pℱ`, followed
by the generic derived-functor unit `CategoryTheory.Functor.mapCochainComplexPlusDerivedUnit` on
bounded-below *complexes*; it is available in every degree `q`. The second is
`DCAG.DerivedIndexing.rightDerivedPlusUnitSingle`, assembled out of the comparisons of single
functors in the bounded-below *homotopy* category, and is the one
`DCAG.DerivedIndexing.rightDerivedPlusEdge` — hence [Stacks, Tag 09NU]'s pullback read in the
`ℤ`-indexing — is built from; it is stated only in degree `q = 0`.

This file identifies the two in degree zero, and gives the first one a closed form in every
degree, in the shape the degree-zero comparison takes. That is what lets a statement about the
degreewise comparison of a composite of right derived functors be moved to the complex-level
pullback maps the de Rham first Chern class of [Stacks, Tag 0FLE] is built from.

## Implementation notes

Every identity here is between two preimages under the fully faithful inclusion
`DerivedCategory.Plus.ι`, so each is proved by `CategoryTheory.Functor.map_injective` followed by
a computation in the unbounded derived category, where the comparisons involved
(`DerivedCategory.Plus.QhCompιIsoιCompQh`, `HomotopyCategory.Plus.quotientCompιIso`) have
identity components. That computation is done by `show`-ing the reduced form, exactly as in
`AlgebraicGeometry.Scheme.Hom.plusQIsoOn_eq`: the two readings of a complex concentrated in one
degree — as the value of `singlePlusFunctor` and as the value of
`DerivedCategory.Plus.singleFunctor` — agree only definitionally, so a `rw` that moves a
morphism between them builds a motive that is not type-correct at `implicit` transparency. For
the same reason `singleDerivedUnit_eq` is assembled by a chain of term-mode `congrArg`s rather
than by rewriting.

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

/-- **On the unbounded derived category, the comparison of the single functor with the single
functor into the homotopy category is the comparison of the two localizations**, evaluated at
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

end
