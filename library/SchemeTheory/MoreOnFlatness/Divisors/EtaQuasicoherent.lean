/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/EtaQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.EtaSheaf
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic
public import Preliminaries.SheavesOfModules.ResolutionsAndBounds.BiproductQuasicoherent
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.Schemes.QcohLimits.Basic
import Preliminaries.Tags.StacksAttribute

/-!
# Quasi-coherence of the Berthelot–Ogus décalage

Let `X` be a scheme, let `D ⊆ X` be an effective Cartier divisor with ideal sheaf `I ⊆ 𝒪_X`, and
let `F^•` be a complex of quasi-coherent `𝒪_X`-modules whose terms are `I`-torsion free. The
décalage `η_I F^•` has degree-`n` term the fibre product of `I^n F^n` and `I^{n+1} F^{n+1}` over
`I^n F^{n+1}`. Each of the three corners is quasi-coherent — this is where the invertibility of
`I` enters, since the exponent runs over all of `ℤ` and a negative power is a twist by the
tensor inverse of `I` — and a fibre product of quasi-coherent modules is quasi-coherent, being a
kernel of a map out of a direct sum.

## Implementation notes

The décalage is `DCAG.IdealTorsion.Eta.etaObj`; nothing about it is redefined here. "A complex
of quasi-coherent modules" is `∀ n, (F.X n).IsQuasicoherent`, there being no bundled category of
quasi-coherent modules.

The ideal powers are the integer iterates `DCAG.IdealTorsion.Eta.idealPowerTerm` of the
autoequivalence `- ⊗ I`. Quasi-coherence of `I^n F` is proved by induction in both directions
from `n = 0`, the step up being `idealPowerSuccIso` together with Tag 01CE, and the step down
being `idealPowerPredIso`, which uses the associativity and right unit constraints of the sheaf
tensor product to untwist by a tensor inverse of `I`. That inverse exists by Tag 0B8K and is
itself invertible, hence quasi-coherent, by the converse clause of Tag 0B8M.

Several spellings of the sheaf of rings of `X` are in play:
`DCAG.SheafOfModules.Tensor.ringSheaf ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩`,
which the tensor-power calculus and the décalage use; `structureSheafRing X.toRingedSpace`, which
the ringed-space statements of Tags 01CE and 0B8M use; and `X.ringCatSheaf`, which indexes
Mathlib's `X.Modules` and hence the kernel statement of this file. These are the same sheaf of
rings, but identifying them unfolds `CategoryTheory.sheafCompose`, which does not unfold at the
transparency at which instances are synthesized. Every statement below is therefore phrased in
the first spelling — the spelling the décalage itself carries — and each appeal to a result in
another spelling passes its hypotheses explicitly, where the check runs at default transparency;
that is why `isQuasicoherent_kernel` is applied with its quasi-coherence arguments written out.
`Mono (idealSheafι D)` is supplied by hand for the same reason.

## References

* [Stacks Project, Tag 0F8M](https://stacks.math.columbia.edu/tag/0F8M)
* [Stacks Project, Tag 01CE](https://stacks.math.columbia.edu/tag/01CE)
* [Stacks Project, Tag 01BF](https://stacks.math.columbia.edu/tag/01BF)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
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

/-- The ideal sheaf of a closed subscheme `D ⊆ X`, as a sheaf of `𝒪_X`-modules: the kernel of
`𝒪_X ⟶ i_* 𝒪_D`. -/
noncomputable abbrev idealSheaf (D : X.IdealSheafData) : SheafOfModules.{u} Oₓ :=
  DCAG.ClosedImmersion.idealSheaf D.subschemeι.toLRSHom.toShHom

/-- The inclusion `I_D ⟶ 𝒪_X` of the ideal sheaf of a closed subscheme. -/
noncomputable abbrev idealSheafι (D : X.IdealSheafData) :
    idealSheaf D ⟶ SheafOfModules.unit Oₓ :=
  kernel.ι (SheafOfModules.unitToPushforwardObjUnit
    (RingedSpaceModuleAdjunction.structureSheafHom D.subschemeι.toLRSHom.toShHom))

/-- The inclusion of an ideal sheaf into the structure sheaf is a monomorphism, being a kernel
inclusion. -/
instance mono_idealSheafι (D : X.IdealSheafData) : Mono (idealSheafι D) :=
  inferInstanceAs (Mono (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
    (RingedSpaceModuleAdjunction.structureSheafHom D.subschemeι.toLRSHom.toShHom))))

/-- The ideal sheaf of an effective Cartier divisor is invertible, in the spelling of
[Stacks, Tag 01CS] that the tensor-power calculus uses. -/
instance isInvertible_idealSheaf (D : X.IdealSheafData)
    [hD : DCAG.Divisors.IsEffectiveCartierDivisor D] :
    DCAG.SheafOfModules.IsInvertible Oₚ (Oₓ).property (idealSheaf D) :=
  DCAG.SheafOfModules.IsInvertible.ofAlgebraicGeometry Oₚ (Oₓ).property (idealSheaf D) hD

/-- A fibre product of quasi-coherent sheaves of modules is quasi-coherent: it is the kernel of
the map `A ⊕ B ⟶ C` with components `f` and `-g`, the direct sum is quasi-coherent by
[Stacks, Tag 01BF], and a kernel of a morphism of quasi-coherent modules is quasi-coherent. -/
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

/-- Tensoring on the right by an invertible sheaf of modules is an autoequivalence, in the
spelling of invertibility that an ideal sheaf carries. -/
instance isEquivalence_tensorRightFunctor (I : SheafOfModules.{u} Oₓ)
    [hI : DCAG.SheafOfModules.IsInvertible Oₚ (Oₓ).property I] :
    (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨Oₚ, Presheaf.isSheaf_of_isSheaf_comp _ (Oₚ) (forget₂ CommRingCat RingCat)
        ((Oₓ).property)⟩).flip.obj (I))).IsEquivalence :=
  have : AlgebraicGeometry.SheafOfModules.IsInvertible Oₚ (Oₓ).property I :=
    DCAG.SheafOfModules.IsInvertible.toAlgebraicGeometry Oₚ (Oₓ).property I hI
  DCAG.SheafOfModules.Invertible.tensorRightFunctor_isEquivalence Oₚ (Oₓ).property I

end DCAG.Divisors.Eta

end
