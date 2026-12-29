/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/Completion/Quasicoherent/HigherDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.Quasicoherent.IdealPowerMultiple
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.Quasicoherent.ReesGradedModule
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImageQcqs.Qcqs

/-!
# Quasi-coherence of the graded sum of the higher direct images of the ideal-power multiples

Let `f : X ⟶ Y` be a morphism of schemes, `F` a quasi-coherent `𝒪_X`-module and `I` a
quasi-coherent sheaf of ideals on `Y`. [Stacks, Tag 02O9] considers, for a cohomological degree
`p`, the graded module
`M = ⨁_{n ≥ 0} R ᵖ f_* (I ⁿ F)`
over the Rees algebra `A = ⨁_{n ≥ 0} I ⁿ`, and asserts that it is quasi-coherent and of finite
type. This file proves the quasi-coherence, for `f` quasi-compact and quasi-separated, `F`
quasi-coherent and every degree `p : ℤ`.

## Main results

* `DCAG.Algebraization.isQuasicoherent_higherDirectImage_idealPowerMultiple` — the same for a
  single summand, registered as an instance.

## References

* [Stacks Project, Tag 02O9](https://stacks.math.columbia.edu/tag/02O9)
* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
* [Stacks Project, Tag 02O7](https://stacks.math.columbia.edu/tag/02O7)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.Algebraization

/-- The subsheaf `I ⁿ F` of a quasi-coherent sheaf of modules is quasi-coherent. -/
public instance isQuasicoherent_idealPowerMultiple {X : Scheme.{u}} (I : X.IdealSheafData)
    (n : ℕ) (F : X.Modules) [F.IsQuasicoherent] :
    (idealPowerMultiple I n F).toSheafOfModules.IsQuasicoherent :=
  idealPowerMultiple_isQuasicoherent I n F

/-- **Stacks Project, Tag 02O9**, one summand. For a quasi-compact and quasi-separated
morphism `f : X ⟶ Y`, a quasi-coherent `𝒪_X`-module `F` and a quasi-coherent sheaf of ideals
`I` on `Y`, the higher direct image `R ᵖ f_* (I ⁿ F)` is quasi-coherent. -/
public instance isQuasicoherent_higherDirectImage_idealPowerMultiple {X Y : Scheme.{u}}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] (F : X.Modules) [F.IsQuasicoherent]
    (I : Y.IdealSheafData) (n : ℕ) (p : ℤ) :
    (((Scheme.Modules.pushforward f).rightDerivedPlus p).obj
      (idealPowerMultiple (I.comap f) n F).toSheafOfModules).IsQuasicoherent :=
  DCAG.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_higherDirectImage f
    (idealPowerMultiple (I.comap f) n F).toSheafOfModules p

end DCAG.Algebraization

end

end
