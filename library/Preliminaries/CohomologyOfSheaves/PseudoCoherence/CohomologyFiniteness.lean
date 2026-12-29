/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PseudoCoherence/CohomologyFiniteness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.FiniteFreeRepresentation
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.LocalApproximation
public import Preliminaries.Tags.StacksAttribute

/-!
# Local tools for the finiteness of the top cohomology sheaves of a pseudo-coherent complex

Let `K` be an `m`-pseudo-coherent object of the derived category of `𝒪_X`-modules on a ringed
space `X`. Stacks 08DN says that `H^m(K)` is of finite type when the cohomology of `K` vanishes
above degree `m`, and that `H^{m+1}(K)` is finitely presented when it vanishes above degree
`m + 1`; those two statements are
`AlgebraicGeometry.RingedSpace.isFiniteType_homology_of_isPseudoCoherentFrom` (in
`library/Preliminaries/CohomologyOfSheaves/ImmersionIndependence.lean`) and
`AlgebraicGeometry.RingedSpace.isFinitePresentation_homology_of_isPseudoCoherentFrom` (in
`StacksFrontier/AlgebraicGeometry/PseudoCoherent/FinitePresentationNextCohomology.lean`).

This file collects the tools for the cokernel presentation of a top cohomology sheaf. Given a
local strictly perfect approximation `α : P ⟶ C|_U` of a complex `C` representing `K`, with `P`
concentrated in degrees `≤ r` where `r` is the top possibly nonzero degree
(`AlgebraicGeometry.RingedSpace.exists_strictlyPerfect_approximation_boundedAbove`), `P` has no
term in degree `r + 1`, so its degree-`r` cohomology is the cokernel of `P^{r-1} ⟶ P^r` and `α`
identifies it with `H^r(K)|_U`. For finite type one only needs that `P^r`, a direct summand of a
finite free module, surjects onto it; for finite presentation one uses that `P^{r-1}` is a direct
summand of a finite free module too, so that `H^r(K)|_U` is the cokernel of a map of finite free
modules.

## Main results

* `AlgebraicGeometry.RingedSpace.exists_retract_free`: a direct summand of a finite free module
  is a retract of a free module on a finite index type.

## Implementation notes

`StrictlyPerfect.finiteFree` is a biproduct indexed by `Fin n`, while Mathlib's free sheaf of
modules is a coproduct indexed by a type in the ring universe;
`AlgebraicGeometry.RingedSpace.finiteFreeIsoFree` is the comparison, and it is what turns a
retract of a finite free module into generating sections.

Finite type and finite presentation of a sheaf of modules are expressed by data indexed by a
covering of the terminal object. The covering provided here, `coversTop_of_mem`, is indexed by
the points of `X`, each point contributing the neighbourhood the local approximation produces;
this is also how the source phrases the local condition. The local data lives on the slice site
over that neighbourhood, so it is produced on the restricted ringed space and transported along
the equivalence `PseudoCoherence.sheafOfModulesEquivRestrict` between modules over the slice
sheaf of rings on an open subspace and modules on the restricted ringed space.

## References

* [Stacks Project, Lemma 20.46.12 (08DN)](https://stacks.math.columbia.edu/tag/08DN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

attribute [local instance] AlgebraicGeometry.RingedSpace.overToRestricted_additive
  AlgebraicGeometry.RingedSpace.overToRestricted_isEquivalence

namespace AlgebraicGeometry.RingedSpace

universe u d

variable {X : RingedSpace.{u, u}}

/-- A direct summand of a finite free `𝒪_X`-module is a retract of a free sheaf of modules on a
finite index type. -/
theorem exists_retract_free {M : OXMod.{u, u} X} (hM : IsDirectSummandOfFiniteFree M) :
    ∃ n : ℕ, Nonempty (Retract M
      (SheafOfModules.free (R := structureSheafOfRings X) (ULift.{u} (Fin n)))) := by
  obtain ⟨n, ⟨ρ⟩⟩ := (isDirectSummandOfFiniteFree_iff_retract M).mp hM
  exact ⟨n, ⟨ρ.trans (finiteFreeIsoFree X n).retract⟩⟩

end AlgebraicGeometry.RingedSpace

end
