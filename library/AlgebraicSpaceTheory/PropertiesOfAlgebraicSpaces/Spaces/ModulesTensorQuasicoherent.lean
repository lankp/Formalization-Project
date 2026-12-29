/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulesTensorQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentTensorProduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackQuasicoherence

/-!
# Quasi-coherence is stable under the tensor product of `𝒪_F`-modules

Let `F` be an algebraic space. The tensor product of two quasi-coherent `𝒪_F`-modules, formed by
`AlgebraicGeometry.Space.modulesMonoidalCategory`, is quasi-coherent (Stacks 03M1(5)).
Consequently, for a morphism `f : X ⟶ Y` of algebraic spaces, a quasi-coherent `𝒪_X`-module `M` and
a quasi-coherent `𝒪_Y`-module `N`, the module `M ⊗ f^*N` is quasi-coherent.

## Main definitions

* `AlgebraicGeometry.Space.tensorModuleIso`: the isomorphism between
  `AlgebraicGeometry.Space.tensorModule B S hS F hF M N` and `M ⊗ N`, at a single module universe.

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnSite_tensorObj`: Stacks 03M1(5), for the
  single-universe tensor product of `𝒪_F`-modules: the tensor product of two quasi-coherent
  `𝒪_F`-modules is quasi-coherent.

## Implementation notes

`AlgebraicGeometry.Space.modulesMonoidalCategory` is a local instance, activated here with
`attribute [local instance]`.

`DCAG.SheafOfModules.isQuasicoherentOnSite_tensorSheaf` does not apply directly: its module
universe is `max u v w`, where `u, v` are the object and morphism universes of the ambient site,
and on the small étale site of an algebraic space over `Scheme.{u}` these are `u + 1` and `u`,
while the module universe of the structure sheaf is `u`. Quasi-coherence of `M ⊗ N` is instead
transported from `AlgebraicGeometry.Space.isQuasicoherentOnSite_tensorModule` across
`AlgebraicGeometry.Space.tensorModuleIso`.

## References

* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
* [Stacks Project, Tag 03GA](https://stacks.math.columbia.edu/tag/03GA)
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] modulesMonoidalCategory

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Tensor

variable (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The tensor product `AlgebraicGeometry.Space.tensorModule B S hS F hF M N`, at a single module
universe `u`, is isomorphic to the tensor product `M ⊗ N` of
`AlgebraicGeometry.Space.modulesMonoidalCategory`.

It is the sheafification of `PresheafOfModules.uliftSectionsSelfIso` on the objectwise tensor
product `M.val ⊗ N.val`, followed by the inverses of
`DCAG.SheafOfModules.Tensor.sheafTensorObjIso` and
`AlgebraicGeometry.Space.modulesTensorObjIso`. -/
noncomputable def tensorModuleIso (M N : Modules.{u, u} B S hS F hF) :
    tensorModule B S hS F hF M N ≅ M ⊗ N :=
  letI := SheafOfModules.isLocallyInjective_id_structure
    (R := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))
  letI := SheafOfModules.isLocallySurjective_id_structure
    (R := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))
  ((PresheafOfModules.sheafification
      (𝟙 ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O)).obj)).mapIso
        (PresheafOfModules.uliftSectionsSelfIso (PresheafOfModules.tensorObj M.val N.val))) ≪≫
    (DCAG.SheafOfModules.Tensor.sheafTensorObjIso (structureSheaf B S hS F hF) M N).symm ≪≫
    (modulesTensorObjIso B S hS F hF M N).symm

/-- **Stacks 03M1(5).** The tensor product of two quasi-coherent `𝒪_F`-modules on an algebraic
space `F`, formed by `AlgebraicGeometry.Space.modulesMonoidalCategory`, is quasi-coherent. -/
theorem isQuasicoherentOnSite_tensorObj (M N : Modules.{u, u} B S hS F hF)
    [M.IsQuasicoherentOnSite] [N.IsQuasicoherentOnSite] :
    (M ⊗ N).IsQuasicoherentOnSite :=
  SheafOfModules.IsQuasicoherentOnSite.of_iso (tensorModuleIso B S hS F hF M N)
    (isQuasicoherentOnSite_tensorModule B S hS F hF M N inferInstance inferInstance)

end Tensor

end AlgebraicGeometry.Space

end
