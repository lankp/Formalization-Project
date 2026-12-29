/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/CohomologyOfInverseLimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.SitesAndSheaves.LocallyBijective
public import Preliminaries.ModulesOnSites.Colimits
public import Preliminaries.SitesAndSheaves.WeaklyContractible
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.RlimBasic
import Preliminaries.Tags.StacksAttribute

/-!
# Cohomology of an inverse limit of complexes on a ringed site

Let `X` be a ringed site and let `(ℱ_n)` be an inverse system of complexes of modules on `X`,
indexed by `ℕ`. Stacks 08CT says that if, on each object of a generating family `B` of the
site, the sections of the system have vanishing `R¹ lim` in degrees `m - 2` and `m - 1` and
in degree `m - 1` cohomology, and if degree-`m` cohomology of the sections is eventually
constant from some stage `n₀` on, then degree-`m` cohomology commutes with the termwise
inverse limit and the limit of the cohomology sheaves is already reached at stage `n₀`.

## Implementation notes

The generating family is a set `B` of objects of the site satisfying
`GrothendieckTopology.HasEnoughObjects`, which is the covering condition the source uses.
Vanishing of `R¹ lim` is `IsZero` applied to `Rlim.firstDerivedLimit`, and eventual
constancy of cohomology is invertibility of the canonical transition maps. Both conclusions
are stated about the canonical maps — the limit cone and the projection.

The sheaf of rings of a ringed site is `AlgebraicGeometry.RingedSite.ringSheaf`, the
structure sheaf with commutativity forgotten. The universe of module sections is independent
of the universes of the site and of the structure sheaf.

## References

* [Stacks Project, Tag 08CT](https://stacks.math.columbia.edu/tag/08CT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.Cohomology.InverseLimits

universe w v u t

section Sections

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Taking sections of a sheaf of modules over an object of the site and forgetting the
module structure is additive. -/
public instance sections_additive (R : Sheaf J RingCat.{w}) (U : C) :
    (SheafOfModules.evaluation R (op U) ⋙
      forget₂ (ModuleCat.{t} (R.obj.obj (op U))) Ab.{t}).Additive where
  map_add := rfl

end Sections

attribute [local instance] HasDerivedCategory.standard

noncomputable local instance : HasDerivedCategory Ab.{t} := HasDerivedCategory.standard _

noncomputable local instance : HasDerivedCategory Rlim.InvSystemAb.{t} :=
  HasDerivedCategory.standard _

noncomputable local instance : (lim : Rlim.InvSystemAb.{t} ⥤ Ab.{t}).Additive :=
  Functor.additive_of_preserves_binary_products _

end DCAG.Cohomology.InverseLimits

end
