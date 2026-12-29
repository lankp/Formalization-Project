/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/PseudoCoherent/BoundedLocalApproximations.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
public import Preliminaries.CohomologyOfSheaves.BoundedApproximation
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
public import Mathlib.Algebra.Homology.QuasiIso
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.ConeOfAMorphism
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherentObjects

/-!
# Bounded local strictly perfect approximations on a ringed site

Let `(C, O)` be a ringed site and let `K` be an `m`-pseudo-coherent object of `D(O)` whose
cohomology vanishes in degrees `> a`, with `m ≤ a`. This file proves that `K` is represented
by a complex `E` such that every object `U` of `C` carries a covering family over each member
`V` of which `E|_V` receives a map from a strictly perfect complex *with no terms above degree
`a`* which is an isomorphism on cohomology in degrees `> m` and an epimorphism in degree `m`.

This is the shrinking step that the Stacks proof of Tag 08DN performs inline — "the map
`E^{n-1} ⟶ E^n` is surjective as `H^n(E) = 0`; we can locally find a section of this
surjection and write `E^{n-1} = E' ⊕ E^n` " — carried out on a site and run as a downward
induction over the finitely many degrees between `a` and the top nonzero degree. The ringed
space analogue is
`StrictlyPerfect.exists_local_isStrictlyPerfect_approximation_boundedAbove` of
`library/Preliminaries/DerivedCategories/StrictlyPerfectApproximationLocal.lean`; neither statement
specialises to the other inside Lean, one being about a point-indexed cover of a `RingedSpace`
and the other about covering sieves of a site. The two *predicates* do agree where both are
defined — `StrictlyPerfect.IsStrictlyPerfect` on a ringed space and the `IsStrictlyPerfect` of
Stacks 08FL at that space's structure sheaf of rings are equivalent, by
`AlgebraicGeometry.RingedSpace.PseudoCoherence.isStrictlyPerfect_iff` — so that difference of
vocabulary is not the reason.

## Implementation notes

**Where the local lifting comes from.** The one non-formal input is that a map out of a direct
summand of a finite free module lifts through an epimorphism after passing to a covering
family. It is taken here as
`DCAG.SheafOfModules.LocalCokernel.exists_local_lift`, whose conclusion is already phrased
over a *single* slice `C/W` through `SheafOfModules.overMap`. The alternative,
`AlgebraicGeometry.RingedSite.exists_coveringSieve_lift` (Stacks 08FN), produces its lift over
the iterated slice `(C/V)/W` and is stated only at equal site universes, so using it would
have required both a universe generalization and the iterated-slice identification
`DCAG.SheafOfModules.InternalHom.sliceModulesEquiv`. Neither is needed.

**Why the restriction functors compose.** The shrinking induction produces one covering sieve
per degree and composes the finitely many refinements with `Sieve.bind`, which turns the
arrow `W ⟶ V` of the composite sieve into a factorization `g₂ ≫ g₁`. The statement proved at
each step is about `(P|_{g₁})|_{g₂}` and the statement needed is about `P|_{g₂ ≫ g₁}`; the
bridge is `overMapComp`, the sheaf-of-modules form of `CategoryTheory.Over.mapComp`. Its
construction goes through Mathlib's `SheafOfModules.pushforwardComp` and
`pushforwardCongr₂`: the two pushforward functors are definitionally equal, and the
comparison of the structure maps of the sheaves of rings is the identity on sections.

**Two spellings of one complex.** `restrictComplexAlong R g P` and
`((SheafOfModules.overMap R g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P` are the same
term, but `((P.sc j).map (SheafOfModules.overMap R g)).cycles` and
`(restrictComplexAlong R g P).cycles j` are only definitionally equal, and a `rw` does not
cross between them. `restrictCyclesAlongIso` therefore repackages Mathlib's
`ShortComplex.mapCyclesIso` with its source spelled in the second form, and the two places
below where a morphism has to be re-ascribed before being composed go through
`obtain ⟨_, _⟩ : ∃ _, _`. No `erw` and no `set_option` is used.

**Reuse rather than restatement.** `AlgebraicGeometry.RingedSpace.isIso_homologyMap_map` and
`epi_homologyMap_map` of
`library/Preliminaries/CohomologyOfSheaves/BoundedApproximation.lean` are stated for an
arbitrary exact additive functor between abelian categories, so they apply verbatim here
despite their ringed-space namespace; that is why this file imports a ringed-space module. For
the same reason no analogue of `StrictlyPerfect.Truncation.retractCyclesOfSection` is
declared: the retract is built inline inside
`isDirectSummandOfFiniteFree_cycles_of_section`, whose conclusion is the summand statement the
three existing ringed-space copies are only ever used for, and the surjectivity of
`P^k ⟶ Z^{k+1}(P)` is obtained from the vanishing of `H^{k+1}` by
`Preadditive.epi_of_isZero_cokernel'` applied directly to
`HomologicalComplex.homologyIsCokernel`.

## References

* [Stacks Project, Tag 08DN](https://stacks.math.columbia.edu/tag/08DN)
* [Stacks Project, Tag 08FL](https://stacks.math.columbia.edu/tag/08FL)
* [Stacks Project, Tag 08FT](https://stacks.math.columbia.edu/tag/08FT)
* [Stacks Project, Tag 0H98](https://stacks.math.columbia.edu/tag/0H98)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v d

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{0})
  [∀ V : C, HasSheafify (J.over V) AddCommGrpCat.{0}]
  [∀ V : C, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{0}]

/-- Restriction of sheaves of modules along an arrow of the site preserves finite colimits. -/
local instance preservesFiniteColimitsOverMap {U V : C} (g : V ⟶ U) :
    PreservesFiniteColimits (SheafOfModules.overMap.{0} R g) :=
  LocalCokernel.overMap_preservesFiniteColimits g

/-- Restriction of sheaves of modules along an arrow of the site preserves finite limits. -/
local instance preservesFiniteLimitsOverMap {U V : C} (g : V ⟶ U) :
    PreservesFiniteLimits (SheafOfModules.overMap.{0} R g) :=
  LocalCokernel.overMap_preservesFiniteLimits g

end DCAG.SheafOfModules

/-! ### Pseudo-coherence, and the bounded-above local approximation -/

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, v, 0})
variable [HasSheafify X.J AddCommGrpCat.{0}]
variable [X.J.WEqualsLocallyBijective AddCommGrpCat.{0}]
variable [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{0}]
variable [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{0}]

/-- Restriction to a slice of the site preserves finite limits. -/
local instance preservesFiniteLimitsOverFunctor (U : X.C) :
    PreservesFiniteLimits
      (SheafOfModules.overFunctor.{0} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U) :=
  DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits U

/-- Restriction to a slice of the site preserves finite colimits. -/
local instance preservesFiniteColimitsOverFunctor (U : X.C) :
    PreservesFiniteColimits
      (SheafOfModules.overFunctor.{0} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U) :=
  DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits U

/-- Restriction along an arrow of the site preserves finite limits. -/
local instance preservesFiniteLimitsOverMap' {U V : X.C} (g : V ⟶ U) :
    PreservesFiniteLimits
      (SheafOfModules.overMap.{0} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) g) :=
  DCAG.SheafOfModules.LocalCokernel.overMap_preservesFiniteLimits g

/-- Restriction along an arrow of the site preserves finite colimits. -/
local instance preservesFiniteColimitsOverMap' {U V : X.C} (g : V ⟶ U) :
    PreservesFiniteColimits
      (SheafOfModules.overMap.{0} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) g) :=
  DCAG.SheafOfModules.LocalCokernel.overMap_preservesFiniteColimits g

end AlgebraicGeometry.RingedSite

end
