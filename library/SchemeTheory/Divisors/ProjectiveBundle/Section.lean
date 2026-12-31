/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/Section.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import SchemeTheory.ConstructionsOfSchemes.BlowUpSeparatedInput.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBundle.Basic
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.Divisors.ReesAlgebra.BlowUp
public import SchemeTheory.MorphismsOfSchemes.Closure.SchemeTheoreticallyDense
import Preliminaries.Tags.StacksAttribute

/-!
# A section of a projective bundle is a closed immersion

Let `F` be a quasi-coherent module on a scheme `X`. The projection `π : 𝐏(F) ⟶ X` is separated, so a
section of `π` is a closed immersion.

## Main results

* `DCAG.RelativeProj.isSeparated_projectiveBundleToBase`
* `DCAG.RelativeProj.isClosedImmersion_of_section_projectiveBundleToBase`

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01O2](https://stacks.math.columbia.edu/tag/01O2)
* [Stacks Project, Tag 01KT](https://stacks.math.columbia.edu/tag/01KT)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.RelativeProj

/-- The projection `π : 𝐏(F) ⟶ X` of a projective bundle is separated. -/
instance isSeparated_projectiveBundleToBase (X : Scheme.{u}) (F : X.Modules)
    [F.IsQuasicoherent] : IsSeparated (projectiveBundleToBase X F) :=
  Situation.isSeparated_relativeProjToBase _

/-- A section of the projection of a projective bundle is a closed immersion. -/
@[stacks 0B3V "closed immersion"]
theorem isClosedImmersion_of_section_projectiveBundleToBase (X : Scheme.{u}) (F : X.Modules)
    [F.IsQuasicoherent] (σ : X ⟶ projectiveBundle X F)
    (hσ : σ ≫ projectiveBundleToBase X F = 𝟙 X) : IsClosedImmersion σ :=
  have : IsClosedImmersion (σ ≫ projectiveBundleToBase X F) := hσ ▸ inferInstance
  IsClosedImmersion.of_comp σ (projectiveBundleToBase X F)

end DCAG.RelativeProj

end
