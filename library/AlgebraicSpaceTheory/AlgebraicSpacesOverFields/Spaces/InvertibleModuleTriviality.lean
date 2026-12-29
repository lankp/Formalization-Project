/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/InvertibleModuleTriviality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandNoSliceSheafify
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandSheafify
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerBridge
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsAlgebra
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralSpace
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentQuasicoherence
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FiniteLocallyFreeCoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointTopologyEtaleOpen
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace

/-!
# Triviality of an invertible module with nonzero sections in degrees `1` and `-1`

Let `F` be an integral algebraic space whose ring `H⁰(F, 𝒪_F)` of global regular functions is a
field, and let `L` be an invertible `𝒪_F`-module.  If both `H⁰(F, L)` and `H⁰(F, L^{⊗ -1})` are
nonzero then `L ≅ 𝒪_F`.

## Main results

* `AlgebraicGeometry.Space.unitEndRingEquivGlobalFunctions`: the endomorphism ring of `𝒪_F` is
  `H⁰(F, 𝒪_F)`.

## Implementation notes

Stacks 0DMZ is stated for a proper integral algebraic space over a field, and uses properness
through Tag 0DMY, that the global regular functions then form a field.  The theorem here is
stated over an arbitrary base for any integral space whose global regular functions form a
field; Stacks 0DMZ itself is
`AlgebraicGeometry.Space.isTrivial_of_nontrivial_sections_of_isProper`, which derives the field
property from properness by
`AlgebraicGeometry.Space.isField_globalFunctions_of_isProper_of_isIntegralSpace`.

## References

* [Stacks Project, Tag 0DMZ](https://stacks.math.columbia.edu/tag/0DMZ)
* [Stacks Project, Tag 0DMY](https://stacks.math.columbia.edu/tag/0DMY)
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

/-- The sheaf of rings `𝒪_F` on the small étale site of an algebraic space `F`, in the spelling
by which the tensor product of `𝒪_F`-modules is indexed.  It is
`AlgebraicGeometry.RingedSite.ringSheaf` of the small étale ringed site, by
`AlgebraicGeometry.Space.ringSheaf_eq_structureSheaf`, and is stated this way so that the
invertibility and tensor-power API — whose instances are keyed on this spelling — applies
without unfolding `AlgebraicGeometry.Space.smallEtaleRingedSite`. -/
abbrev modulesRingSheaf : Sheaf (SmallEtale.topology B S hS F) RingCat.{u} :=
  DCAG.SheafOfModules.TensorSheafification.structureSheaf (structureSheaf B S hS F hF).obj
    (structureRingPresheaf_isSheaf B S hS F hF)

/-- Right tensoring by an invertible `𝒪_F`-module is an equivalence of the category of
`𝒪_F`-modules, which is the hypothesis under which its integer tensor powers are defined.

This is `DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor`, restated at the
small étale site of `F`: instance search does not apply the general form here, because the
ring-sheaf argument of `DCAG.SheafOfModules.Tensor.sheafTensor` does not unify at instance
transparency. -/
instance isEquivalence_tensorRightFunctor (L : SheafOfModules.{u} (modulesRingSheaf B S hS F hF))
    [IsInvertible (structureSheaf B S hS F hF).obj (structureRingPresheaf_isSheaf B S hS F hF) L] :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
      ⟨(structureSheaf B S hS F hF).obj, Presheaf.isSheaf_of_isSheaf_comp _
        (structureSheaf B S hS F hF).obj (forget₂ CommRingCat RingCat)
        (structureRingPresheaf_isSheaf B S hS F hF)⟩).flip.obj L).IsEquivalence :=
  DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor _ _ L

/-! ### Endomorphisms of the structure sheaf -/

/-- The endomorphism ring of `𝒪_F`, viewed as a module over itself, is the ring
`H⁰(F, 𝒪_F)` of global regular functions: an endomorphism is determined by the image of `1`,
and composition becomes multiplication. -/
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

end
