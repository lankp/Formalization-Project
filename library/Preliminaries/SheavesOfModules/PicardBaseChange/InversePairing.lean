/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardBaseChange/InversePairing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.TopologiesOnSchemes.Syntomic.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Presheaf.MonoidalClosed
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Colimits
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.OpenLocus
public import Preliminaries.Categories.Pullback
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The multiplication of an invertible sheaf against its inverse tensor power

## Main definitions

* `DCAG.SheafOfModules.Invertible.tensorPowerMulIsoNegOne`: the multiplication isomorphism `L^{⊗ 1}
  ⊗ L^{⊗ -1} ≅ 𝒪`.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 0CDX](https://stacks.math.columbia.edu/tag/0CDX)
* [Stacks Project, Tag 0CDY](https://stacks.math.columbia.edu/tag/0CDY)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open DCAG.SheafOfModules (IsInvertible)

universe v u w

namespace DCAG.SheafOfModules.Invertible

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The multiplication isomorphism `L^{⊗ 1} ⊗ L^{⊗ -1} ≅ 𝒪`. -/
@[ega "0 5.4.4" "opposite-power case (1"]
def tensorPowerMulIsoNegOne (L : SheafOfModules.{w}
  (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    [IsInvertible O hO L] :
    (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
        ((TensorPower.tensorPower O hO L 1))).obj ((TensorPower.tensorPower O hO L (-1)))) ≅
      SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) :=
  tensorProductBraiding O hO _ _ ≪≫
    tensorProductIso O hO (Iso.refl (TensorPower.tensorPower O hO L (-1)))
      (TensorPower.tensorPowerOneIso O hO L) ≪≫
    TensorPower.tensorPowerSuccIso O hO L (-1) ≪≫
    TensorPower.tensorPowerReindex O hO L (by ring : (-1 : ℤ) + 1 = 0)

end DCAG.SheafOfModules.Invertible

end
