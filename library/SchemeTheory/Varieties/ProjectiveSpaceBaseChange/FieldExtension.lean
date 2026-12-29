/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpaceBaseChange/FieldExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import SchemeTheory.Divisors.ProjIdealSheaf.Basic
public import Preliminaries.CohomologyOfSheaves.ProjectiveCohomology.CechVanishing
public import SchemeTheory.CohomologyOfSchemes.ProjectiveSpaceBaseChange.CechComparison
public import SchemeTheory.Varieties.ProjectiveSpaceBaseChange.Twist
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic
public import Preliminaries.SheavesOfModules.TensorCoherence.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme

/-!
# Flat base change for the cohomology of projective space, and regularity over a field extension

For a faithfully flat ring map `A ⟶ B` and a quasi-coherent module `ℱ` on `ℙⁿ_A`, the cohomology
`Hᵖ(ℙⁿ_A, ℱ)` vanishes if and only if `Hᵖ(ℙⁿ_B, g^*ℱ)` does, in **every** degree `p`. This is the
vanishing consequence of [Stacks, Tag 02KH] part (2) for projective space, and it is what
[Stacks, Tag 08A4] is: a coherent sheaf on `ℙⁿ_k` is `m`-regular exactly when its pullback to
`ℙⁿ_K` is, for `k ⊆ K` an extension of fields.

Both cohomologies are computed by the Čech complex of the `n + 1`
standard charts (`DCAG.Cohomology.CechVanishing.isZero_Hgroup_iff_isZero_cechHomology`, the
charts having affine intersections); the Čech complex upstairs is the base change along
`A ⟶ B` of the Čech complex downstairs
(`DCAG.ProjectiveCohomology.cechBaseChangeIsoChart`, which uses no flatness); extension of
scalars along a flat ring map commutes with homology; and a faithfully flat extension of scalars
reflects vanishing.

## Implementation notes

The base change in `DCAG.ProjectiveCohomology.cechBaseChangeIsoChart` is along
`Γ(Spec A, ⊤) ⟶ Γ(Spec B, ⊤)`, not along `Γ(ℙⁿ_A, ⊤) ⟶ Γ(ℙⁿ_B, ⊤)`, so the flatness needed is
that of `φ` itself, transported along `AlgebraicGeometry.Scheme.ΓSpecIso`. Flatness makes
extension of scalars commute with homology, and faithfulness reflects vanishing.

More general forms of `isZero_restrictScalars_iff` (over `Ring`) and of `isZero_extendScalars_iff`
(for `algebraMap A B`) are in `Preliminaries.MoreOnAlgebra.TorAmplitude.FaithfullyFlat`; the map
this
file feeds the latter is `(q.appLE ⊤ ⊤).hom`, which is not an `algebraMap`.

## References

* [Stacks Project, Tag 01XD](https://stacks.math.columbia.edu/tag/01XD)
* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
* [Stacks Project, Tag 08A3](https://stacks.math.columbia.edu/tag/08A3)
* [Stacks Project, Tag 08A4](https://stacks.math.columbia.edu/tag/08A4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open DCAG.Cohomology.CechSheaf (SectionRing cechComplex)
open DCAG.Cohomology.CechAcyclic (preservesHomology_restrictScalars)
open DCAG.AlgebraicGeometry.SectionsBaseChange (le_preimage_top)

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace DCAG.ProjectiveCohomology

/-! ### Vanishing under change of rings -/

/-- Restriction of scalars reflects and preserves vanishing. -/
public theorem isZero_restrictScalars_iff {R S : Type u} [CommRing R] [CommRing S] (ψ : R →+* S)
    (M : ModuleCat.{u} S) :
    IsZero ((ModuleCat.restrictScalars.{u} ψ).obj M) ↔ IsZero M := by
  simp only [ModuleCat.isZero_iff_subsingleton]
  rfl

/-- **A faithfully flat extension of scalars reflects vanishing.** -/
public theorem isZero_extendScalars_iff {R S : Type u} [CommRing R] [CommRing S] (ψ : R →+* S)
    (hff : ψ.FaithfullyFlat) (M : ModuleCat.{u} R) :
    IsZero ((ModuleCat.extendScalars.{u, u, u} ψ).obj M) ↔ IsZero M := by
  let _ := ψ.toAlgebra
  have : Module.FaithfullyFlat R S := hff
  rw [ModuleCat.isZero_iff_subsingleton, ModuleCat.isZero_iff_subsingleton]
  exact Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right R S

end DCAG.ProjectiveCohomology

end
