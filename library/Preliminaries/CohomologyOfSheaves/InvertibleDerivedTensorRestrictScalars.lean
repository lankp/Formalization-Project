/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InvertibleDerivedTensorRestrictScalars.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingSheafProductFactorRetract
public import Preliminaries.Categories.Limits.CoproductOffDiagonal
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorCoproducts
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorShiftCancel
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedSingleTensorIso
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorKFlatOneSided
public import Preliminaries.CohomologyOfSheaves.InvertibleDerivedObjects
public import Preliminaries.ModulesOnSites.QcohRestrictEquiv.IsoLocality
public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel
public import Preliminaries.ModulesOnSites.Sheaf.RingSheafProductFactorLimit
public import Preliminaries.SheavesOfModules.MeromorphicGenericPointDecomposition.Coproduct
public import Preliminaries.ModulesOnSites.Sheaf.RingSheafProductFactorTensorMonoidal

/-!
# Reading an `𝒪_n`-module as an `𝒪_X`-module commutes with the tensor product

Let `𝒪_X = ∏_{n ∈ ℤ} 𝒪_n` be a locally finite direct product decomposition of the structure sheaf
of a ringed space (`DCAG.Cohomology.InvertibleDerived.ProductDecomposition`).  For two sheaves
of `𝒪_n`-modules `A` and `B`,

`(A as an 𝒪_X-module) ⊗_{𝒪_X} (B as an 𝒪_X-module) ≅ (A ⊗_{𝒪_n} B) as an 𝒪_X-module`,

in `Mod(O_X)`.

## Main definitions

* `DCAG.Cohomology.InvertibleDerived.ProductDecomposition.tensorObjIsoToOXMod`: the
  identification above.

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

/-- **The product presentation of `𝒪_X` underlying a locally finite product decomposition**: the
decomposition's identification of `𝒪_X` with `∏ 𝒪_n`, read as a product presentation.  Its `n`-th
projection is `ProductDecomposition.proj n`. -/
public def productPresentation (D : ProductDecomposition X) :
    ProductPresentation X.sheaf D.factor :=
  ProductPresentation.ofIso D.iso

/-- **Reading `𝒪_n`-modules as `𝒪_X`-modules commutes with the tensor product**:

`(A as an 𝒪_X-module) ⊗_{𝒪_X} (B as an 𝒪_X-module) ≅ (A ⊗_{𝒪_n} B) as an 𝒪_X-module`. -/
public def tensorObjIsoToOXMod (D : ProductDecomposition X) (n : ℤ)
    (A B : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n))) :
    letI := SheafOfModules.monoidalCategorySheafTensor X.sheaf
    letI := SheafOfModules.monoidalCategorySheafTensor (D.factor n)
    ((D.toOXMod n).obj A ⊗ (D.toOXMod n).obj B) ≅ (D.toOXMod n).obj (A ⊗ B) :=
  tensorObjIsoRestrictScalars₂ D.productPresentation n A B

end DCAG.Cohomology.InvertibleDerived.ProductDecomposition

end
