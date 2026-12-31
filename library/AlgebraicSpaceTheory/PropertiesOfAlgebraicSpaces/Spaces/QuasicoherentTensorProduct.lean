/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentTensorProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.InverseImage
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.SitesAndSheaves.LocallyBijectiveUniverse
public import Preliminaries.Stacks.Quasicoherent.Descent.Smallness
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsEpiFullyFaithful
public import SchemeTheory.Descent.MixedTensorQuasicoherent

/-!
# Tensor products of quasi-coherent modules on an algebraic space

The tensor product of two quasi-coherent `𝒪_F`-modules on an algebraic space `F` is quasi-coherent
(Stacks 03M1 (5)).

## Main definitions

* `AlgebraicGeometry.Space.tensorModule`: the tensor product of two `𝒪_F`-modules.

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnSite_tensorModule`: it is quasi-coherent for
  quasi-coherent factors.

## Implementation notes

The sections of the two factors may lie in different universes; those of the tensor product lie in
the largest of these and the universe of the schemes.

## References

* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 06WN](https://stacks.math.columbia.edu/tag/06WN)
* [Stacks Project, Tag 03G6](https://stacks.math.columbia.edu/tag/03G6)
-/

@[expose] public section

open CategoryTheory
open DCAG (ringPresheaf)

universe u m n

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The structure presheaf of an algebraic space, with values in rings, is a sheaf on the small
étale site. -/
theorem isSheaf_structureRingPresheaf :
    Presheaf.IsSheaf (smallEtaleRingedSite B S hS F hF).J
      (ringPresheaf (structurePresheaf B S hS F)) :=
  (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O).property

/-- The structure presheaf of an algebraic space, with values in sets, is a sheaf on the small étale
site. -/
theorem isSheaf_structureRingPresheaf_forget :
    Presheaf.IsSheaf (smallEtaleRingedSite B S hS F hF).J
      (ringPresheaf (structurePresheaf B S hS F) ⋙ forget RingCat.{u}) :=
  DCAG.NoncommChangeOfRings.Silver.isSheaf_forget_of_isSheaf _
    (isSheaf_structureRingPresheaf B S hS F hF)

section Tensor

variable
  [((smallEtaleRingedSite B S hS F hF).J).WEqualsLocallyBijective
    AddCommGrpCat.{max u m n}]
  [HasWeakSheafify ((smallEtaleRingedSite B S hS F hF).J) AddCommGrpCat.{max u m n}]

/-- The tensor product `M ⊗ N` over `𝒪_F` of two `𝒪_F`-modules on an algebraic space: the sheaf
associated with the presheaf `U ↦ M(U) ⊗ N(U)` over `𝒪_F(U)`. It has the universal property of
Stacks 06WN (2), by `DCAG.Modules.existsUnique_hom_ulift`. -/
noncomputable def tensorModule (M : Modules.{u, m} B S hS F hF)
    (N : Modules.{u, n} B S hS F hF) : Modules.{u, max u m n} B S hS F hF :=
  letI := SheafOfModules.isLocallyInjective_id_structure
    (R := DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)
  letI := SheafOfModules.isLocallySurjective_id_structure
    (R := DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)
  (PresheafOfModules.sheafification
      (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O).obj)).obj
    ((PresheafOfModules.tensorObj M.val N.val).uliftSections.{u})

/-- The tensor product of two quasi-coherent `𝒪_F`-modules on an algebraic space is quasi-coherent
(Stacks 03M1 (5)). -/
@[stacks 03M1 "(5) tensor products"]
theorem isQuasicoherentOnSite_tensorModule (M : Modules.{u, m} B S hS F hF)
    (N : Modules.{u, n} B S hS F hF) (hM : M.IsQuasicoherentOnSite)
    (hN : N.IsQuasicoherentOnSite) :
    (tensorModule B S hS F hF M N).IsQuasicoherentOnSite :=
  DCAG.Modules.isQuasicoherentOnSite_sheafificationTensorObjUlift
    (isSheaf_structureRingPresheaf B S hS F hF)
    (isSheaf_structureRingPresheaf_forget B S hS F hF) M N hM hN

end Tensor

end AlgebraicGeometry.Space
