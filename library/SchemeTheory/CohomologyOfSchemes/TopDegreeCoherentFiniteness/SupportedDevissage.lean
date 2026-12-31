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
# Coherent modules supported on a closed subset, and maps that are isomorphisms generically

This file collects the dévissage tools that the induction on the dimension in the proof of
[Stacks, Tag 0A3M] runs on.

* The criterion of [Stacks, Tag 01YG] restricted to the coherent modules supported inside a fixed
  set `T`: a property stable under extensions which holds on the zero module and on the direct
  images of nonzero quasi-coherent ideals along the integral closed subschemes contained in `T`
  holds on every coherent module supported in `T`.
* Grothendieck's vanishing for such modules: on a scheme of finite type over a field, the
  cohomology of a coherent module supported in a closed set of dimension at most `d` vanishes in
  every degree above `d` ([Stacks, Tag 02UZ] on the integral closed subschemes of that set).
* Two finiteness transfers along a morphism `φ : ℱ ⟶ 𝒢` of modules, which only see the
  kernel and the cokernel of `φ` through finiteness of their cohomology in the neighbouring
  degrees. Applied to a map which is an isomorphism at the generic point of an integral scheme,
  the kernel and the cokernel are supported in smaller dimension and these are the two steps
  "arguing as before using our induction hypothesis" of the source's proof.
* The support of the middle term of a short exact sequence, read through stalk lengths
  (`AlgebraicGeometry.length_stalk_add_of_shortExact`), which is how those generic isomorphisms
  are recognised.

## References

* [Stacks Project, Tag 0A3M](https://stacks.math.columbia.edu/tag/0A3M)
* [Stacks Project, Tag 01YG](https://stacks.math.columbia.edu/tag/01YG)
* [Stacks Project, Tag 02UZ](https://stacks.math.columbia.edu/tag/02UZ)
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
