/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperQcoh/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Quasicoherent
public import SchemeTheory.CohomologyOfSchemes.QcohInduction.Basic

/-!
# Quasi-coherence of higher direct images

## Main results

* `DCAG.AlgebraicGeometry.ProperQuasicoherent.isQuasicoherent_rightDerived`: the higher direct
  images of a quasi-coherent module along a quasi-compact quasi-separated morphism are
  quasi-coherent.
* `DCAG.AlgebraicGeometry.ProperQuasicoherent.isQuasicoherent_rightDerived_of_isProper`: the case of
  a proper morphism.

## References

* [Stacks Project, Tag 0EX4](https://stacks.math.columbia.edu/tag/0EX4)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.AlgebraicGeometry.ProperQuasicoherent

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (F : X.Modules) (i : ℕ)

/-- For `f : X ⟶ Y` quasi-compact and quasi-separated and `F` quasi-coherent, `R ⁱ f_* F` is
quasi-coherent for every `i : ℕ`. -/
instance isQuasicoherent_rightDerived [QuasiCompact f] [QuasiSeparated f] [F.IsQuasicoherent] :
    (((Scheme.Modules.pushforward f).rightDerived i).obj F).IsQuasicoherent :=
  (DCAG.AlgebraicGeometry.ProperHigherDirectImageQcoh.isQuasicoherent_rightDerived_iff f F i).mpr
    (HigherDirectImageQcoh.isQuasicoherent_higherDirectImage f F (i : ℤ))

/-- For a proper morphism `f : X ⟶ Y` of schemes and a quasi-coherent `𝒪_X`-module `F`, the higher
direct image `R ⁱ f_* F` is quasi-coherent for every `i : ℕ`. -/
@[stacks 0EX4 "quasi-coherence"]
instance isQuasicoherent_rightDerived_of_isProper [IsProper f] [F.IsQuasicoherent] :
    (((Scheme.Modules.pushforward f).rightDerived i).obj F).IsQuasicoherent :=
  isQuasicoherent_rightDerived f F i

end DCAG.AlgebraicGeometry.ProperQuasicoherent
