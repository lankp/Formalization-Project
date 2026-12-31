/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/InvertibleModuleTriviality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralSpace
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FiniteLocallyFreeCoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsCokernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsAlgebra
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import Mathlib.CategoryTheory.Limits.Final.Type
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandNoSliceSheafify
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerBridge
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOfModules.GradedSectionRing.Preadditive
public import Preliminaries.Topology.Noetherian.Defs
public import Preliminaries.Topology.Noetherian.LocallyConnected

/-!
# Endomorphisms of the structure sheaf of an algebraic space

## Main definitions

* `AlgebraicGeometry.Space.modulesRingSheaf`: `𝒪_F` as a sheaf of rings
* `AlgebraicGeometry.Space.unitEndRingEquivGlobalFunctions`: `End(𝒪_F) ≃ H⁰(F, 𝒪_F)`

## References

* [Stacks Project, Tag 0DMZ](https://stacks.math.columbia.edu/tag/0DMZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules (IsInvertible IsTrivial)
open DCAG.SheafOfModules.TensorPower (tensorPower tensorPowerSuccIso tensorPowerOneIso
  tensorPowerReindex)

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The sheaf of rings `𝒪_F` on the small étale site of an algebraic space `F`, in the form in which
invertible modules and their tensor powers are defined. -/
abbrev modulesRingSheaf : Sheaf (SmallEtale.topology B S hS F) RingCat.{u} :=
  DCAG.SheafOfModules.TensorSheafification.structureSheaf (structureSheaf B S hS F hF).obj
    (structureRingPresheaf_isSheaf B S hS F hF)

/-- The functor `- ⊗ L` on `𝒪_F`-modules is an equivalence, for an invertible module `L`. -/
instance isEquivalence_tensorRightFunctor (L : SheafOfModules.{u} (modulesRingSheaf B S hS F hF))
    [IsInvertible (structureSheaf B S hS F hF).obj (structureRingPresheaf_isSheaf B S hS F hF) L] :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
      ⟨(structureSheaf B S hS F hF).obj, Presheaf.isSheaf_of_isSheaf_comp _
        (structureSheaf B S hS F hF).obj (forget₂ CommRingCat RingCat)
        (structureRingPresheaf_isSheaf B S hS F hF)⟩).flip.obj L).IsEquivalence :=
  DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor _ _ L

/-! ### Endomorphisms of the structure sheaf -/

/-- The ring isomorphism `End(𝒪_F) ≃ H⁰(F, 𝒪_F)`, `f ↦ f(1)`. -/
noncomputable def unitEndRingEquivGlobalFunctions :
    End (SheafOfModules.unit (modulesRingSheaf B S hS F hF)) ≃+*
      globalFunctions B S hS F where
  toEquiv := End.homEquiv.trans (SheafOfModules.unit
    (modulesRingSheaf B S hS F hF)).unitHomEquiv
  map_mul' f g := by
    apply Subtype.ext
    funext U
    let fU : ((structureSheaf B S hS F hF).obj).obj U →ₗ[((structureSheaf B S hS F hF).obj).obj U]
      ((structureSheaf B S hS F hF).obj).obj U := (f.asHom.val.app U).hom
    let gU : ((structureSheaf B S hS F hF).obj).obj U →ₗ[((structureSheaf B S hS F hF).obj).obj U]
      ((structureSheaf B S hS F hF).obj).obj U := (g.asHom.val.app U).hom
    change fU (gU 1) = fU 1 * gU 1
    have h := fU.map_smul (gU 1) (1 : ((structureSheaf B S hS F hF).obj).obj U)
    simp only [smul_eq_mul, mul_one] at h
    rw [h, mul_comm]
  map_add' _ _ := rfl

end AlgebraicGeometry.Space
