/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/CoherentDerivedSubcategory.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.CoherentCohomology
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
import Preliminaries.Tags.EgaSgaAttribute

/-!
# A dualizing complex on a locally Noetherian scheme lies in `D_Coh(𝒪_X)`

For a scheme `X` the subcategory `D_Coh(𝒪_X) ⊆ D(𝒪_X)` consists of the objects whose cohomology
sheaf is coherent in every degree. On a locally Noetherian `X` a dualizing complex
([Stacks, Tag 0A87]) is such an object: this is the first assertion of [Stacks, Tag 0A89].

## Main definitions

* `DCAG.Duality.isCoherentSheaf` — coherence of a sheaf of modules, as an object property.

## Main results

* `DCAG.Duality.mem_coherentDerivedCategory_of_isDualizingComplex` — **[Stacks, Tag 0A89]**, the
  assertion that a dualizing complex is an object of `D_Coh(𝒪_X)`.

## Implementation notes

`D_Coh(𝒪_X)` is `DerivedCategoryB.derivedCategoryB` of `DCAG.Duality.isCoherentSheaf`, the
general `D_B(A)` construction of [Stacks, Tag 06UP]; taking `B` to be coherence is what makes it
the subcategory the duality statements of [Stacks, Tag 0A89] are phrased in. The coherence
predicate is written `_root_.SheafOfModules.IsCoherent`, which inside the `Stacks.` namespace is a
different constant from the unqualified name.

The derived category `D(𝒪_X)` is an instance argument `HasDerivedCategory`, so the membership
statement holds for any model of the derived category.

## References

* [Stacks Project, Tag 06UP](https://stacks.math.columbia.edu/tag/06UP)
* [Stacks Project, Tag 0A87](https://stacks.math.columbia.edu/tag/0A87)
* [Stacks Project, Tag 0A89](https://stacks.math.columbia.edu/tag/0A89)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u w

namespace DCAG.Duality

variable (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules]

/-- Coherence of a sheaf of modules on a scheme, as an object property of `𝒪_X`-modules. -/
def isCoherentSheaf : ObjectProperty X.Modules :=
  fun F => _root_.SheafOfModules.IsCoherent F

variable [IsLocallyNoetherian X]

/-- A dualizing complex on a locally Noetherian scheme is an object of `D_Coh(𝒪_X)`: every one of
its cohomology sheaves is coherent. -/
@[stacks 0A89 "K is an object of D_Coh(O_X)"]
theorem mem_coherentDerivedCategory_of_isDualizingComplex {K : DerivedCategory X.Modules}
    (hK : IsDualizingComplex K) :
    DerivedCategoryB.derivedCategoryB (A := X.Modules) (isCoherentSheaf X) K :=
  fun i => isCoherent_homology_of_isDualizingComplex hK i

end DCAG.Duality

end
