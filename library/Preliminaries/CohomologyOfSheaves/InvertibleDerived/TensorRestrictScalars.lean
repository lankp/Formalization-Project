/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InvertibleDerivedTensorRestrictScalars.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.Objects
public import Preliminaries.ModulesOnSites.Sheaf.RingSheafProductFactorTensorMonoidal

/-!
# Tensor products of modules over a factor of the structure sheaf

Let $\mathcal O_X = \prod_n \mathcal O_n$ be a locally finite product decomposition of the structure
sheaf of a ringed space.  For $\mathcal O_n$-modules $A$ and $B$ the $\mathcal O_X$-modules
$A \otimes_{\mathcal O_X} B$ and $A \otimes_{\mathcal O_n} B$ are isomorphic.

## Main definitions

* `DCAG.Cohomology.InvertibleDerived.ProductDecomposition.tensorObjIsoToOXMod`: this isomorphism.

## References

* [Stacks Project, Tag 0FPG](https://stacks.math.columbia.edu/tag/0FPG)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Opposite

universe u d

namespace DCAG.Cohomology.InvertibleDerived.ProductDecomposition

open DCAG.SheafOfModules.RingSheafProductFactor

variable {X : AlgebraicGeometry.RingedSpace.{u, u}}

/-- The product presentation of $\mathcal O_X$ given by a product decomposition. -/
def productPresentation (D : ProductDecomposition X) :
    ProductPresentation X.sheaf D.factor :=
  ProductPresentation.ofIso D.iso

/-- $A \otimes_{\mathcal O_X} B \cong A \otimes_{\mathcal O_n} B$ for $\mathcal O_n$-modules $A$ and
$B$. -/
def tensorObjIsoToOXMod (D : ProductDecomposition X) (n : ℤ)
    (A B : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n))) :
    letI := SheafOfModules.monoidalCategorySheafTensor X.sheaf
    letI := SheafOfModules.monoidalCategorySheafTensor (D.factor n)
    ((D.toOXMod n).obj A ⊗ (D.toOXMod n).obj B) ≅ (D.toOXMod n).obj (A ⊗ B) :=
  tensorObjIsoRestrictScalars₂ D.productPresentation n A B

end DCAG.Cohomology.InvertibleDerived.ProductDecomposition

end
