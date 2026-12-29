/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedComplete/AdicKoszulCompletion/Construction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Preliminaries.DerivedCategories.QuasiIsoOfAcyclicKernel
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import Mathlib.Algebra.Homology.Monoidal
public import Preliminaries.MoreOnAlgebra.Homology.KFlat
public import Preliminaries.MoreOnAlgebra.DerivedComplete.AdicKoszulPowerDefs
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
import all Mathlib.CategoryTheory.Discrete.Basic
import all Mathlib.CategoryTheory.Functor.Basic
import all Mathlib.CategoryTheory.Functor.OfSequence
import all Mathlib.CategoryTheory.Limits.HasLimits
import all Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Functorial Koszul power completion: the construction

For a finite sequence in a commutative ring, the small-universe coefficient Koszul tower and
the strict countable Milnor mapping-fiber construction combine to give a functor on complexes.
It descends to the derived category and agrees, after universe enlargement, with the derived
tensor--Koszul tower for any chosen derived tensor product.

## Implementation notes

The construction first forms the finite-basis coefficient Koszul tower and then applies the
strict mapping-fiber model for a countable derived limit.  Its descent uses the localization of
cochain complexes at quasi-isomorphisms.  Comparison with an arbitrary derived tensor product is
made only after universe enlargement and only on representatives in the essential image of that
enlargement; no essential-surjectivity assertion for the larger module universe is used.

## References

* [Stacks Project, Tag 091Z](https://stacks.math.columbia.edu/tag/091Z)
* [Stacks Project, Tag 091J](https://stacks.math.columbia.edu/tag/091J)
* [Stacks Project, Tag 06Y4](https://stacks.math.columbia.edu/tag/06Y4)
* [Bhatt--Scholze, *Projectivity of the Witt vector affine Grassmannian*][BS]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.MonoidalCategory

universe u v

namespace KoszulCompletion

variable {A : Type u} [CommRing A]

attribute [local instance] HasDerivedCategory.standard

open scoped ExteriorAlgebra

public local instance derivedCountableProducts (R : Type*) [CommRing R] :
    HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{v} R)) :=
  DCAG.DerivedProducts.hasProductsOfShape_derivedCategory

end KoszulCompletion
end
