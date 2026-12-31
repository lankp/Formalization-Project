/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SitePointStalkTensorMixed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkTensorSheafifyLocallySmall

/-!
# Stalks of tensor products of sheaves of modules, in independent universes

## References

* [Stacks Project, Tag 04EQ](https://stacks.math.columbia.edu/tag/04EQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open AlgebraicGeometry.SheafOfModules

universe w v u

namespace DCAG

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (Φ : J.Point.{w}) (O : Sheaf J CommRingCat.{w})

/-- The stalk of `M ⊗ N` is the tensor product of the stalks. -/
@[ega "0 4.1.5" "partial", sga "4 IV 13.5" "special case", sga "4 V 1.6.2" "special case"]
noncomputable def tensorSheafModuleFiberIso
    (M N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    (sheafModuleFiberOfCommRing Φ O).obj
        (((DCAG.SheafOfModules.Tensor.sheafTensor O).obj M).obj N) ≅
      ((curriedTensor (ModuleCat.{w} (ringFiber Φ O.obj))).obj
          ((sheafModuleFiberOfCommRing Φ O).obj M)).obj
        ((sheafModuleFiberOfCommRing Φ O).obj N) :=
  SheafOfModules.SitePointStalkSheafify.LocallySmall.stalkSheafTensorIso Φ O M N

end DCAG
