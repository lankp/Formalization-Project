/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeCoherentFiniteness/SupportedDevissage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AlgebraicGeometry.Cohomology.UniformVanishing.Basic
public import SchemeTheory.Varieties.Defs.Dimension.Zero
public import SchemeTheory.Varieties.EulerChar.CohomologyComparison
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.FullSupport.Basic
public import SchemeTheory.MoreOnFlatness.Devissage.OneStep.FreeMap
public import SchemeTheory.CohomologyOfSchemes.CurveTensorEulerUnit.IntegralDevissage
public import SchemeTheory.Varieties.ComponentDegreeReduction.Basic
public import SchemeTheory.Varieties.ComponentMultiplicity.Reduced
public import SchemeTheory.PropertiesOfSchemes.UnitStalk
public import Preliminaries.CohomologyOfSheaves.Vanishing.SpectralSpaces

/-!
# The support of the direct image of an ideal along a closed immersion

## Main results

* `AlgebraicGeometry.TopDegreeFiniteness.supp_pushforward_submodule_eq_range`: the direct image of a
  nonzero quasi-coherent ideal on an integral closed subscheme is supported exactly on that
  subscheme.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.TopDegreeFiniteness

/-! ### The dévissage restricted to modules supported in a fixed set -/

/-- **The direct image of a nonzero quasi-coherent ideal on an integral closed subscheme is
supported exactly on that subscheme.** The ideal has full support on the integral scheme
([`DCAG.AlgebraicGeometry.FullSupport.supp_eq_univ_of_not_isZero`]) and the support of
a direct image along a closed immersion is the image of the support. -/
theorem supp_pushforward_submodule_eq_range {X Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] [IsIntegral Z] (H : (SheafOfModules.unit Z.ringCatSheaf).Submodule)
    (hH : H.toSheafOfModules.IsQuasicoherent) (hne : ¬ IsZero H.toSheafOfModules) :
    SheafOfModules.supp ((Scheme.Modules.pushforward i).obj H.toSheafOfModules) =
      Set.range i.base := by
  refine (AlgebraicGeometry.supp_pushforward_of_isClosedImmersion i H.toSheafOfModules).trans ?_
  rw [DCAG.AlgebraicGeometry.FullSupport.supp_eq_univ_of_not_isZero H hH hne,
    Set.image_univ]

end AlgebraicGeometry.TopDegreeFiniteness

end
