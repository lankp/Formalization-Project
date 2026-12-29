/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/UnboundedDerivedFunctor/BoundedBelowRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.LeftTExactness
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology

/-!
# The unbounded right derived functor restricts to the bounded below one

Let `F : A ⥤ B` be an additive functor out of a Grothendieck abelian category. It has two right
derived functors: Mathlib's `F.rightDerivedFunctorPlus : D⁺(A) ⥤ D⁺(B)`, built from injective
resolutions, and the unbounded `DCAG.DerivedFunctor.totalRightDerived F : D(A) ⥤ D(B)`, built
from K-injective resolutions. They agree on bounded below objects: the square

```
D⁺(A) --RF⁺--> D⁺(B)
  |              |
  ι              ι
  v              v
D(A) ---RF---> D(B)
```

commutes up to a canonical isomorphism, compatible with the two comparison maps out of `F`
applied degreewise.

## Main definitions

* `DCAG.DerivedFunctor.totalRightDerivedIsoOfIso`: `RF ≅ RG` for `F ≅ G`.

## References

* [Stacks Project, Tag 05T5](https://stacks.math.columbia.edu/tag/05T5)
* [Stacks Project, Tag 070K](https://stacks.math.columbia.edu/tag/070K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.DerivedFunctor

universe v u vB uB wG wD wE

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{wG} A]
  [HasDerivedCategory.{wD} A]
  {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wE} B]
  (F : A ⥤ B) [F.Additive]

/-- **The unbounded right derived functor only depends on the functor up to isomorphism**: an
isomorphism `e : F ≅ G` of additive functors induces `RF ≅ RG`, the uniqueness isomorphism of the
right derived functors of isomorphic functors on the homotopy category. -/
def totalRightDerivedIsoOfIso {G : A ⥤ B} [G.Additive] (e : F ≅ G) :
    totalRightDerived F ≅ totalRightDerived G :=
  Functor.rightDerivedNatIso _ _
    ((homotopyMap F).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)))
    ((homotopyMap G).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)))
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
    (Functor.isoWhiskerRight (DCAG.Homology.mapHomotopyCategoryIso e (ComplexShape.up ℤ))
      DerivedCategory.Qh)

end DCAG.DerivedFunctor
