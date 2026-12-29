/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/IdealPowerHomColimit/Restriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel
public import SchemeTheory.PropertiesOfSchemes.LocalCohomology.CanonicalSectionsMap

/-!
# The ideal-power filtration away from the closed subscheme it cuts out

Let `X` be a scheme, `I` a quasi-coherent sheaf of ideals on `X` given by its affine-local ideal
data, `M` a sheaf of modules on `X`, and `V ⊆ X` an open disjoint from the closed set `V(I)`.
Over such a `V` the ideal is the unit ideal, so every section of `M` already lies in the
subsheaf `I ^ n • M`: the inclusion `I ^ n • M ⟶ M` restricts to an isomorphism over `V`.

This is the identification under which the two morphism assertions of [Stacks, Tag 01YB] are
stated. That tag compares `colim_n Hom(I ^ n • G, F)` with `Hom_{𝒪_V}(G|_V, F|_V)` for
`V = X \ V(I)`, and the comparison map sends a representative `φ : I ^ n • G ⟶ F` to its
restriction to `V` *read through this isomorphism*; without it the restriction of `φ` is a
morphism out of `(I ^ n • G)|_V` rather than out of `G|_V`.

No tag attribute is placed here. Tag 01YB is the comparison isomorphism itself together with
its restriction and evaluation properties; what is below is the identification its statement
presupposes, and it is to be re-pointed at that tag's covering set when 01YB lands.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.ideal_eq_top_of_disjoint_support`: on an affine open
  missing the support of `I`, the ideal of `I` is the unit ideal.

## Implementation notes

The ideal data `I : X.IdealSheafData` records an ideal `I.ideal U ⊆ Γ(X, U)` for each affine
open `U`, and `I.support` is the closed set it cuts out. On an affine open `U` disjoint from
that support the zero locus of `I.ideal U` in `Spec Γ(X, U)` is empty, so `I.ideal U = ⊤` by
`PrimeSpectrum.zeroLocus_empty_iff_eq_top`; the translation between the zero locus and the
support goes through `AlgebraicGeometry.IsAffineOpen.fromSpec_image_zeroLocus` and
`AlgebraicGeometry.Scheme.IdealSheafData.coe_support_inter`.

`idealPowerMultiple` is a *least* subsheaf rather than an affine-local image, so membership in
it over a general open is established by the sheaf condition on
`PresheafOfModules.Submodule`: a section lies in the subsheaf as soon as it does locally, and
locally — on an affine open refining the given one — the defining lower bound
`idealPowerMultiple_le_iff` applies with `I.ideal U ^ n = ⊤`.

Isomorphy of the restricted inclusion is checked on the underlying presheaves of abelian
groups, where the component at an open is the inclusion of a submodule which the previous
paragraph shows to be everything, and is then reflected back along
`AlgebraicGeometry.Scheme.Modules.toPresheaf`.

## References

* [Stacks Project, Tag 01YB](https://stacks.math.columbia.edu/tag/01YB)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.AlgebraicGeometry.IdealPower
open DCAG.LocalCohomology
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- On an affine open disjoint from the support of a quasi-coherent sheaf of ideals, the ideal
is the unit ideal: its zero locus in the spectrum of the sections is empty. -/
public lemma ideal_eq_top_of_disjoint_support (I : X.IdealSheafData) (U : X.affineOpens)
    (hU : Disjoint (U.1 : Set X) (I.support : Set X)) : I.ideal U = ⊤ := by
  apply PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp
  apply (Set.image_eq_empty (f := U.2.fromSpec)).mp
  rw [U.2.fromSpec_image_zeroLocus, ← I.coe_support_inter]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  exact fun h => Set.disjoint_left.mp hU h.2 h.1

end AlgebraicGeometry.Scheme.IdealSheafData

end
