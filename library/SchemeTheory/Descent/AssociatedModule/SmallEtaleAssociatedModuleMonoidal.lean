/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleAssociatedModuleMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensor
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleCounit
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleExactAssociatedModule

/-!
# Tensor products and the associated module on the small étale site

Let `S` be a scheme of a big étale site. The associated module of a tensor product of `𝒪_S`-modules
is the tensor product of the associated modules. The restriction to the small Zariski site of a
tensor product of quasi-coherent modules on the small étale site is the tensor product of the
restrictions.

## Main definitions

* `AlgebraicGeometry.SmallEtale.associatedModuleTensorIso`: the isomorphism `(𝓕 ⊗ 𝓖)^a ≅ 𝓕^a ⊗ 𝓖^a`.
* `AlgebraicGeometry.SmallEtale.restrictModuleTensorIso`: the isomorphism
  `(𝓜 ⊗ 𝓝)|_{S_Zar} ≅ 𝓜|_{S_Zar} ⊗ 𝓝|_{S_Zar}` for quasi-coherent `𝓜` and `𝓝`.

## Main results

* `AlgebraicGeometry.SmallEtale.isQuasicoherent_tensorSheaf_of_isQuasicoherent`: the tensor product
  of quasi-coherent `𝒪_S`-modules is quasi-coherent.

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01CE](https://stacks.math.columbia.edu/tag/01CE)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The associated module of the tensor product of two `𝒪_S`-modules is the tensor product of
their associated modules. -/
def associatedModuleTensorIso (M N : S.Modules) :
    (associatedModule B S hS).obj (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      S.zariskiRingedSite.toRingedTopos.O).obj M).obj N) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u} ((smallEtaleRingedSite B S
        hS).toRingedTopos.O)).obj ((associatedModule B S hS).obj M)).obj ((associatedModule B S
        hS).obj N) :=
  (assocIso B S hS).symm.app _ ≪≫
    (DCAG.SheafOfModules.pullbackTensorIso
      (toZariskiAbstractRingedToposHom B S hS).toRingedToposModulesHom).app (M, N) ≪≫
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u} ((smallEtaleRingedSite B S
      hS).toRingedTopos.O)).mapIso ((assocIso B S hS).app M)).app _ ≪≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u} ((smallEtaleRingedSite B S
        hS).toRingedTopos.O)).obj _).mapIso ((assocIso B S hS).app N))

/-- The tensor product of two quasi-coherent `𝒪_S`-modules is quasi-coherent. -/
theorem isQuasicoherent_tensorSheaf_of_isQuasicoherent (M N : S.Modules)
    (hM : SheafOfModules.IsQuasicoherent M) (hN : SheafOfModules.IsQuasicoherent N) :
    SheafOfModules.IsQuasicoherent (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      S.zariskiRingedSite.toRingedTopos.O).obj M).obj N) :=
  @AlgebraicGeometry.tensorSheaf_isQuasicoherent S.toRingedSpace M N hM hN

/-- The restriction to the small Zariski site of the tensor product of two quasi-coherent modules
on the small étale site is the tensor product of their restrictions. -/
def restrictModuleTensorIso (M N : SheafOfModules.{u} (structureSheaf B S hS))
    (hM : M.IsQuasicoherentOnSite) (hN : N.IsQuasicoherentOnSite) :
    (restrictModule B S hS).obj (((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      ((smallEtaleRingedSite B S hS).toRingedTopos.O)).obj M).obj N) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        S.zariskiRingedSite.toRingedTopos.O).obj ((restrictModule B S hS).obj M)).obj
        ((restrictModule B S hS).obj N) := by
  have hM₀ : SheafOfModules.IsQuasicoherent ((restrictModule B S hS).obj M) :=
    isQuasicoherent_restrictModule B S hS M hM
  have hN₀ : SheafOfModules.IsQuasicoherent ((restrictModule B S hS).obj N) :=
    isQuasicoherent_restrictModule B S hS N hN
  have cM : (associatedModule B S hS).obj ((restrictModule B S hS).obj M) ≅ M :=
    @asIso _ _ _ _ _ (isIso_counit B S hS M hM hM₀)
  have cN : (associatedModule B S hS).obj ((restrictModule B S hS).obj N) ≅ N :=
    @asIso _ _ _ _ _ (isIso_counit B S hS N hN hN₀)
  have eu : ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    S.zariskiRingedSite.toRingedTopos.O).obj ((restrictModule B S hS).obj M)).obj
    ((restrictModule B S hS).obj N) ≅
      (restrictModule B S hS).obj ((associatedModule B S hS).obj
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          S.zariskiRingedSite.toRingedTopos.O).obj ((restrictModule B S hS).obj M)).obj
          ((restrictModule B S hS).obj N))) :=
    @asIso _ _ _ _ _ (unitIsoOnQuasicoherent B S hS
      ⟨((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        S.zariskiRingedSite.toRingedTopos.O).obj ((restrictModule B S hS).obj M)).obj
        ((restrictModule B S hS).obj N),
        isQuasicoherent_tensorSheaf_of_isQuasicoherent S _ _ hM₀ hN₀⟩)
  exact (restrictModule B S hS).mapIso
      ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u} ((smallEtaleRingedSite B S
        hS).toRingedTopos.O)).mapIso cM.symm).app _ ≪≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u} ((smallEtaleRingedSite B S
        hS).toRingedTopos.O)).obj _).mapIso cN.symm) ≪≫
        (associatedModuleTensorIso B S hS _ _).symm) ≪≫ eu.symm

end AlgebraicGeometry.SmallEtale

end
