/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorEncodings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.ModulesOnSites.Sheaf.TensorPresentations
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.ModulesOnSites.Tensor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization
public import Mathlib.Algebra.Colimit.TensorProduct
public import Mathlib.CategoryTheory.Adjunction.FullyFaithfulLimits
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.Order.CompletePartialOrder
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPreservesColimits
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.ModulesOnSites.Sheaf.TensorProductRightExact

/-!
# Compatibility and transport for the canonical sheaf tensor

This file retains the ring and presheaf tensor comparisons used by the flatness and colimit
APIs, and transports preservation of colimits and presentation exactness to the native curried
`DCAG.SheafOfModules.Tensor.sheafTensor`. The module and coefficient universes remain
independent in the fixed-factor comparisons.

Reflexive comparisons between former names for the same canonical bifunctor have been removed.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u w z a

namespace DCAG.SheafOfModules.TensorEncodings

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section RingSheaf

variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- The sheaf condition on the presheaf of rings underlying a sheaf of commutative rings, in the
form `DCAG.SheafOfModules.TensorSheafification.structureSheaf` takes it. -/
theorem isSheaf_structureRingPresheaf (O : Sheaf J CommRingCat.{w}) :
    Presheaf.IsSheaf J (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf O.obj) :=
  GrothendieckTopology.HasSheafCompose.isSheaf O.obj O.property

end RingSheaf

end DCAG.SheafOfModules.TensorEncodings

end
