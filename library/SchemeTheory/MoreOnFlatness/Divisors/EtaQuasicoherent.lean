/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/EtaQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.EtaSheaf
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic
public import Preliminaries.SheavesOfModules.ResolutionsAndBounds.BiproductQuasicoherent
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import SchemeTheory.Schemes.QcohLimits.Basic
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# Ideal sheaves of effective Cartier divisors and fibre products of quasi-coherent modules

## Main definitions

* `DCAG.Divisors.Eta.idealSheaf`: the ideal sheaf of a closed subscheme as a sheaf of modules, with
  its inclusion `DCAG.Divisors.Eta.idealSheafι` into the structure sheaf.

## Main results

* `DCAG.Divisors.Eta.isInvertible_idealSheaf`: the ideal sheaf of an effective Cartier divisor is
  invertible.
* `DCAG.Divisors.Eta.isQuasicoherent_pullback`: a fibre product of quasi-coherent modules is
  quasi-coherent.

## References

* [Stacks Project, Tag 0F8M](https://stacks.math.columbia.edu/tag/0F8M)
* [Stacks Project, Tag 01CE](https://stacks.math.columbia.edu/tag/01CE)
* [Stacks Project, Tag 01BF](https://stacks.math.columbia.edu/tag/01BF)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open DCAG.SheafOfModules.TensorSheafification
open DCAG.SheafOfModules.Invertible (tensorProductIso
  tensorProductAssociator tensorProductRightUnitor tensorProductBraiding)

universe u

namespace DCAG.Divisors.Eta

variable {X : Scheme.{u}}

local notation "Oₚ" => X.toRingedSpace.sheaf.obj
local notation "Oₓ" => (DCAG.SheafOfModules.Tensor.ringSheaf
  (CategoryTheory.ObjectProperty.FullSubcategory.mk X.toRingedSpace.presheaf
    X.toRingedSpace.IsSheaf))

/-- The ideal sheaf of a closed subscheme `D` of `X`, as a sheaf of `𝒪_X`-modules: the kernel of
`𝒪_X ⟶ i_* 𝒪_D`. -/
noncomputable abbrev idealSheaf (D : X.IdealSheafData) : SheafOfModules.{u} Oₓ :=
  DCAG.ClosedImmersion.idealSheaf D.subschemeι.toLRSHom.toShHom

/-- The inclusion of the ideal sheaf of a closed subscheme into `𝒪_X`. -/
noncomputable abbrev idealSheafι (D : X.IdealSheafData) :
    idealSheaf D ⟶ SheafOfModules.unit Oₓ :=
  kernel.ι (SheafOfModules.unitToPushforwardObjUnit
    (RingedSpaceModuleAdjunction.structureSheafHom D.subschemeι.toLRSHom.toShHom))

/-- The inclusion of the ideal sheaf into `𝒪_X` is a monomorphism. -/
instance mono_idealSheafι (D : X.IdealSheafData) : Mono (idealSheafι D) :=
  inferInstanceAs (Mono (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
    (RingedSpaceModuleAdjunction.structureSheafHom D.subschemeι.toLRSHom.toShHom))))

/-- The ideal sheaf of an effective Cartier divisor is invertible. -/
instance isInvertible_idealSheaf (D : X.IdealSheafData)
    [hD : DCAG.Divisors.IsEffectiveCartierDivisor D] :
    DCAG.SheafOfModules.IsInvertible Oₚ (Oₓ).property (idealSheaf D) := hD

/-- A fibre product of quasi-coherent sheaves of modules is quasi-coherent. -/
theorem isQuasicoherent_pullback {A B C : SheafOfModules.{u} Oₓ} (f : A ⟶ C) (g : B ⟶ C)
    (hA : A.IsQuasicoherent) (hB : B.IsQuasicoherent) (hC : C.IsQuasicoherent) :
    (pullback f g).IsQuasicoherent := by
  have hAB : (A ⊞ B).IsQuasicoherent := AlgebraicGeometry.directSum_isQuasicoherent Oₓ A B
  let d : (A ⊞ B) ⟶ C := biprod.desc f (-g)
  have hker : (kernel d).IsQuasicoherent :=
    @DCAG.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel X _ _ d hAB hC
  have e : pullback f g ≅ kernel d :=
    (Abelian.PullbackToBiproductIsKernel.isLimitPullbackToBiproduct f g).conePointUniqueUpToIso
      (limit.isLimit _)
  exact (SheafOfModules.isQuasicoherent Oₓ).prop_of_iso e.symm hker

/-- The tensor product with an invertible module is an equivalence of categories. -/
instance isEquivalence_tensorRightFunctor (I : SheafOfModules.{u} Oₓ)
    [hI : DCAG.SheafOfModules.IsInvertible Oₚ (Oₓ).property I] :
    (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨Oₚ, Presheaf.isSheaf_of_isSheaf_comp _ (Oₚ) (forget₂ CommRingCat RingCat)
        ((Oₓ).property)⟩).flip.obj (I))).IsEquivalence :=
  have : DCAG.SheafOfModules.IsInvertible Oₚ (Oₓ).property I := hI
  DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor Oₚ (Oₓ).property I

end DCAG.Divisors.Eta
