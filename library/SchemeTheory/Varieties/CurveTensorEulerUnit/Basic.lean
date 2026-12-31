/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CurveTensorEulerUnit/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.ModulesOnSites.Presheaf.MonoidalClosed
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
public import Preliminaries.CommutativeAlgebra.Ideal.GoingUpGoingDown.Defs
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Preliminaries.ModulesOnSites.Sheaf.TensorUnitSections
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.TensorCoherence.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.EulerCharIso.Basic

/-!
# The Euler characteristic of a tensor product with the structure sheaf

Let `ℰ` be a coherent sheaf on a proper scheme `X` over a field. Then `χ(X, ℰ ⊗ 𝒪_X) = χ(X, ℰ)`. If
`X` has dimension at most one and `ℰ` is finite locally free of rank `n`, then this number is
`deg(ℰ) + n · χ(X, 𝒪_X)`.

## Main results

* `AlgebraicGeometry.isCoherent_sheafTensor`: tensor products of coherent sheaves are coherent.
* `AlgebraicGeometry.eulerCharacteristic_tensor_unit`: `χ(X, ℰ ⊗ 𝒪_X) = χ(X, ℰ)`.
* `AlgebraicGeometry.eulerCharacteristic_tensor_unit_eq_curveDegree_add`:
  `χ(X, ℰ ⊗ 𝒪_X) = 1 · deg(ℰ) + n · χ(X, 𝒪_X)`.

## References

* [Stacks Project, Tag 0AYV](https://stacks.math.columbia.edu/tag/0AYV)
* [Stacks Project, Tag 0AYR](https://stacks.math.columbia.edu/tag/0AYR)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The tensor product of two sheaves of modules on `X`. -/
local macro:70 M:term:70 " ⊗ₛ " N:term:71 : term =>
  `(((DCAG.SheafOfModules.Tensor.sheafTensor
    ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj $M).obj $N)

/-- The tensor product of two coherent sheaves on a scheme is coherent. -/
theorem isCoherent_sheafTensor (F G : X.Modules) [SheafOfModules.IsCoherent F]
    [SheafOfModules.IsCoherent G] : SheafOfModules.IsCoherent (R := X.ringCatSheaf) (F ⊗ₛ G) :=
  have : SheafOfModules.IsCoherent (R := structureSheafRing X.toRingedSpace) F := ‹_›
  have : SheafOfModules.IsCoherent (R := structureSheafRing X.toRingedSpace) G := ‹_›
  SheafOfModules.tensorSheaf_isCoherent X.toRingedSpace F G

attribute [local instance] isCoherent_sheafTensor

/-- The tensor product of a coherent sheaf with the structure sheaf is coherent if the
structure sheaf is. -/
local instance (E : X.Modules) [SheafOfModules.IsCoherent E]
    [SheafOfModules.IsCoherent (SheafOfModules.unit X.ringCatSheaf)] :
    SheafOfModules.IsCoherent (R := X.ringCatSheaf) (E ⊗ₛ SheafOfModules.unit X.ringCatSheaf) :=
  isCoherent_sheafTensor E (SheafOfModules.unit X.ringCatSheaf)

/-- Tensoring a coherent sheaf with the structure sheaf does not change its Euler characteristic. -/
theorem eulerCharacteristic_tensor_unit [IsProper f] (E : X.Modules)
    [SheafOfModules.IsCoherent E]
    [SheafOfModules.IsCoherent (SheafOfModules.unit X.ringCatSheaf)] :
    eulerCharacteristic k f (E ⊗ₛ SheafOfModules.unit X.ringCatSheaf) =
      eulerCharacteristic k f E :=
  eulerCharacteristic_eq_of_iso k f (SheafOfModules.tensorSheafUnitRightIso X.toRingedSpace E)

/-- For a finite locally free sheaf `ℰ` of rank `n` on a proper scheme `X` over a field of dimension
at most one, `χ(X, ℰ ⊗ 𝒪_X) = 1 · deg(ℰ) + n · χ(X, 𝒪_X)`. -/
theorem eulerCharacteristic_tensor_unit_eq_curveDegree_add [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (E : X.Modules) (n : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E n]
    [SheafOfModules.IsCoherent E]
    [SheafOfModules.IsCoherent (SheafOfModules.unit X.ringCatSheaf)] :
    eulerCharacteristic k f (E ⊗ₛ SheafOfModules.unit X.ringCatSheaf) =
      1 * curveDegree k f hdim E n +
        (n : ℤ) * eulerCharacteristic k f (SheafOfModules.unit X.ringCatSheaf) := by
  rw [eulerCharacteristic_tensor_unit k f E, curveDegree_eq_eulerCharacteristic_sub k f hdim E n]
  ring

end AlgebraicGeometry

end
