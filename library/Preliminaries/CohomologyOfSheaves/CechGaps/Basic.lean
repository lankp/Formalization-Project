/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechGaps/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.CechGaps.ShortExact
public import Preliminaries.CohomologyOfSheaves.SectionsExact.Discharge
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Vanishing of higher cohomology from Čech acyclicity of injectives

Let `Bas` be a set of opens of `X` and `Cov` a set of open coverings whose Čech intersections lie
in `Bas`. Suppose that injective `𝒪_X`-modules are Čech acyclic for `Cov`
(`CechAcyclicInjectives`), and that in every short exact sequence of `𝒪_X`-modules whose first
term is Čech acyclic for `Cov` the last map is surjective on sections over every open in `Bas`.
Then `Hⁿ(U, F) = 0` for every `U ∈ Bas`, every `n > 0` and every `𝒪_X`-module `F` that is Čech
acyclic for `Cov`.

## References

* [Stacks Project, Tag 01EW](https://stacks.math.columbia.edu/tag/01EW)
* [Stacks Project, Tag 01EV](https://stacks.math.columbia.edu/tag/01EV)
* [Stacks Project, Tag 01EU](https://stacks.math.columbia.edu/tag/01EU)
* [Stacks Project, Tag 01EP](https://stacks.math.columbia.edu/tag/01EP)
* [Stacks Project, Tag 01EM](https://stacks.math.columbia.edu/tag/01EM)
* [Stacks Project, Tag 01EL](https://stacks.math.columbia.edu/tag/01EL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.CohomologyVanishing

universe u u₂

namespace DCAG.CechGaps

variable {X : Type u} [TopologicalSpace X]
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u₂})

/-- The underlying presheaf of abelian groups of a sheaf of `𝒪_X`-modules. -/
noncomputable abbrev presheafOf : SheafOfModules.{u} R ⥤ ((Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) :=
  SheafOfModules.toSheaf R ⋙ sheafToPresheaf _ _

/-- `cechFunctor R V` is an additive functor. -/
instance cechFunctorAdditive (V : OpenCover X) : (cechFunctor.{u, u} R V).Additive := by
  unfold cechFunctor
  infer_instance

end DCAG.CechGaps
