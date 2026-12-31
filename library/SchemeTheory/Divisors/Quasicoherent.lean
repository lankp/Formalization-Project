/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/StrictTransform/Quasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import SchemeTheory.Divisors.AlgebraicGeometry.StrictTransform.Basic
public import SchemeTheory.Divisors.ExceptionalCartier
public import SchemeTheory.Divisors.LocallyPrincipalAffineComplement
public import SchemeTheory.PropertiesOfSchemes.Divisors.SupportedSections.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme

/-!
# Strict transforms of quasi-coherent modules

Let `f : X ⟶ S` and `b : S' ⟶ S` be morphisms of schemes and `E` an ideal sheaf on `S'` such that
the inclusion of the complement of its support is quasi-compact. The strict transform of a
quasi-coherent module on `X` is quasi-coherent. The condition holds for the exceptional divisor of a
blowup.

## Main results

* `DCAG.StrictTransform.isQuasicoherent_sheaf`
* `DCAG.StrictTransform.quasiCompact_ι_compl_support_exceptionalIdeal`

## References

* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
* [Stacks Project, Tag 02OS](https://stacks.math.columbia.edu/tag/02OS)
* [Stacks Project, Tag 07ZP](https://stacks.math.columbia.edu/tag/07ZP)
* [Stacks Project, Tag 07ZU](https://stacks.math.columbia.edu/tag/07ZU)
* [Stacks Project, Tag 080D](https://stacks.math.columbia.edu/tag/080D)
* [Stacks Project, Tag 080I](https://stacks.math.columbia.edu/tag/080I)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace DCAG.StrictTransform

/-- An open whose inclusion is quasi-compact is retrocompact. -/
theorem isRetrocompact_of_quasiCompact_ι {T : Scheme.{u}} (V : T.Opens)
    [QuasiCompact V.ι] : IsRetrocompact (V : Set T) :=
  IsRetrocompact_iff_isSpectralMap_subtypeVal.mpr
    (AlgebraicGeometry.quasiCompact_iff_isSpectralMap.mp ‹_›)

variable {X S S' : Scheme.{u}} (f : X ⟶ S) (b : S' ⟶ S) (E : S'.IdealSheafData)

/-- The inverse image of the support of `E` in `X ×_S S'` is closed. -/
theorem isClosed_exceptionalPreimage : IsClosed (exceptionalPreimage f b E) :=
  E.support.2.preimage (pullback.snd f b).base.hom.2

/-- If its inclusion is quasi-compact, then the complement of the inverse image of the support of
`E` is retrocompact. -/
theorem isRetrocompact_compl_exceptionalPreimage
    [QuasiCompact (exceptionalComplement f b E).ι] :
    IsRetrocompact (exceptionalPreimage f b E)ᶜ := by
  rw [exceptionalPreimage_eq_compl, compl_compl]
  exact isRetrocompact_of_quasiCompact_ι _

/-- The sections of a quasi-coherent module with support in the inverse image of the support of `E`
form a quasi-coherent module. -/
instance isQuasicoherent_supportedSectionsObj
    [QuasiCompact (exceptionalComplement f b E).ι] (G : (baseChange f b).Modules)
    [G.IsQuasicoherent] :
    (Scheme.Modules.supportedSectionsObj (exceptionalPreimage f b E) G).IsQuasicoherent :=
  AlgebraicGeometry.supportedSectionsSubmodule_isQuasicoherent _
    (isClosed_exceptionalPreimage f b E) (isRetrocompact_compl_exceptionalPreimage f b E) G

/-- The strict transform of a quasi-coherent module is quasi-coherent. -/
instance isQuasicoherent_sheaf [QuasiCompact (exceptionalComplement f b E).ι]
    (F : X.Modules) [F.IsQuasicoherent] : (sheaf f b E F).IsQuasicoherent :=
  DCAG.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_cokernel
    (Scheme.Modules.supportedSectionsι (exceptionalPreimage f b E)
      ((Scheme.Modules.pullback (pullback.fst f b)).obj F))

section Blowup

variable {Y : Scheme.{u}} (g : X ⟶ Y) (I : Y.IdealSheafData)

/-- The inclusion of the complement of the exceptional divisor of a blowup is quasi-compact. -/
instance quasiCompact_ι_compl_support_exceptionalIdeal :
    QuasiCompact (Scheme.Opens.ι (AlgebraicGeometry.exceptionalIdeal I).support.compl) := by
  have := DCAG.Divisors.isAffineHom_compl_of_isEffectiveCartierDivisor
    (AlgebraicGeometry.exceptionalIdeal I)
    (DCAG.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I)
  infer_instance

end Blowup

end DCAG.StrictTransform

end
