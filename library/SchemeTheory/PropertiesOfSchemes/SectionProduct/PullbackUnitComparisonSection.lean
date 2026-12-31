/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionProduct/PullbackUnitComparisonSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackUnitTransport
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCoherence
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistTensorPow
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Preliminaries.HomologicalAlgebra.Homology.ShortComplex.ShortExact
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleBraidingSelf
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOfModules.Ample.DescentStep
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import Mathlib.Data.Int.Init
public import Preliminaries.SheavesOfModules.Ample.AmpleCriteria
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalInduced
public import SchemeTheory.Varieties.ProjectiveSpace.HyperplaneTwistSequence
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.PullbackUnitSection

/-!
# The section produced by the structure-sheaf comparison is the geometric restriction

Let `j : Y' ⟶ Y` be a morphism of schemes and `s` a global section of an `𝒪_Y`-module `M`. The
pullback of `s` as an element of `Γ(M, ⊤)` is `AlgebraicGeometry.pullbackGlobalSections`. Reading
`s` instead as a morphism out of `SheafOfModules.unit`, pulling it back along `j` and composing
with the structure-sheaf comparison `j^*𝒪_Y ≅ 𝒪_{Y'}` gives a global section of `j^*M`. This file
proves that the two agree over the top open.

## Main results

* `DCAG.PullbackUnitComparisonSection.pullbackGlobalSections_eq_pullbackSectionHom` and
  `DCAG.PullbackUnitComparisonSection.pullbackGlobalSections_eq_pullbackUnit`:
  `AlgebraicGeometry.pullbackGlobalSections` is `AlgebraicGeometry.pullbackSectionHom` at the top
  open, and is the unit of the adjunction `j^* ⊣ j_*` there.
* `DCAG.PullbackUnitComparisonSection.pullbackGlobalSections_unitHomEquiv`: the geometric
  restriction of `s` along `j` is the value over the top open of the global section of `j^*M`
  corresponding to `ε⁻¹ ≫ j^*(s)` under `SheafOfModules.unitHomEquiv`, with `ε` the
  structure-sheaf comparison.

## Implementation notes

`DCAG.PullbackTensorCoherence.pullbackUnitComparison` is
`DCAG.PullbackAlgebra.unitComparison` with source and target spelled through the unit object
`𝟙_`. Where the surrounding type forces the `SheafOfModules.unit` reading, instance search for
`IsIso (pullbackUnitComparison f)` fails, so statements are given with
`(DCAG.PullbackAlgebra.pullbackUnitIso _).inv`, and the `inv` spelling names the instance
explicitly.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 08A7](https://stacks.math.columbia.edu/tag/08A7)
-/

@[expose] public noncomputable section

open CategoryTheory Category MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry
open RingedSpaceModuleAdjunction DCAG.RingedSpace DCAG.PullbackTensorCoherence
open DCAG.AlgebraicGeometry.ProjTwistTensorPow (twistOver)

open DCAG.RelativeVeryAmple (tensorModulesMapIso pullbackTensorModulesIso)

universe u

namespace DCAG.PullbackUnitComparisonSection

/-! ### Pulling a global section back -/

section Scheme

variable {Y Y' : Scheme.{u}} (j : Y' ⟶ Y)

/-- `AlgebraicGeometry.pullbackGlobalSections` is `AlgebraicGeometry.pullbackSectionHom` at the
top open. -/
theorem pullbackGlobalSections_eq_pullbackSectionHom (M : Y.Modules)
    (h : (⊤ : Y'.Opens) ≤ j ⁻¹ᵁ (⊤ : Y.Opens)) :
    pullbackGlobalSections j M = pullbackSectionHom j M ⊤ ⊤ h :=
  congrArg
    (fun φ => ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M).app ⊤ ≫
      ((Scheme.Modules.pullback j).obj M).presheaf.map φ)
    (Subsingleton.elim _ _)

/-- Pulling a global section back is the unit of the adjunction `j^* ⊣ j_*` at the top open. -/
theorem pullbackGlobalSections_eq_pullbackUnit (M : Y.Modules) (x : Γ(M, ⊤)) :
    pullbackGlobalSections j M x = pullbackUnit j.toLRSHom.toShHom M (op ⊤) x :=
  (congrFun (congrArg (fun φ => (ConcreteCategory.hom φ : _ → _))
      (pullbackGlobalSections_eq_pullbackSectionHom j M (by simp))) x).trans
    (DCAG.PullbackUnitSection.pullbackSectionHom_top_eq j M (by simp) x)

/-- Let `s` be a global section of an `𝒪_Y`-module `M`, read as a morphism
`M.unitHomEquiv.symm s` out of `SheafOfModules.unit`. Pulling that morphism back along `j` and
precomposing with the inverse of the structure-sheaf comparison gives a global section of `j^*M`
whose value over the top open is `AlgebraicGeometry.pullbackGlobalSections` of the value of `s`
over the top open. -/
theorem pullbackGlobalSections_unitHomEquiv (M : Y.Modules) (s : M.sections) :
    pullbackGlobalSections j M (s.eval (op ⊤)) =
      (((Scheme.Modules.pullback j).obj M).unitHomEquiv
          ((DCAG.PullbackAlgebra.pullbackUnitIso j.toLRSHom.toShHom).inv ≫
            (Scheme.Modules.pullback j).map (M.unitHomEquiv.symm s))).eval (op ⊤) :=
  (pullbackGlobalSections_eq_pullbackUnit j M _).trans
    (DCAG.PullbackAlgebra.transportSection_val_top j.toLRSHom.toShHom M s).symm

end Scheme

end DCAG.PullbackUnitComparisonSection

end
