/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/MayerVietoris/UnboundedTriangle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.RestrictionCoverShortExact
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Preliminaries.ModulesOnSites.Sheaf.GrothendieckAbelian
import Preliminaries.Tags.StacksAttribute

/-!
# The unbounded Mayer--Vietoris triangle for a cover by two opens

Let `X` be a topological space, `O` a sheaf of rings on `X`, and `X = U ∪ V` a cover by two
opens.  This file produces, functorially in an object of the unbounded derived category
`D(O)`, the distinguished triangle

`E ⟶ Rj_{U,*}E|_U ⊕ Rj_{V,*}E|_V ⟶ Rj_{U∩V,*}E|_{U∩V} ⟶ E[1]`.

## Main results

The Mayer--Vietoris theorem itself is **not** in this file yet; see the section "What remains"
below for the one missing ingredient and the measurement that identifies it.

## Implementation notes

The sheaf-level input is
`Preliminaries.CohomologyOfSheaves.MayerVietoris.RestrictionCoverShortExact`:
the Mayer--Vietoris short complex of endofunctors of `Mod(O)` is short exact at every
*injective* sheaf of modules.
Since `restrictPush` is only left exact, this is the exactness that is available, and it is
exactly the hypothesis the K-injective route consumes: a K-injective resolution chosen
functorially (Tag 079P) has injective terms, so applying the three functors to it degreewise
gives a short exact sequence of cochain complexes, hence a distinguished triangle in `D(O)`,
which is then transported to the chosen right derived functors.

Rather than fixing models for the derived functors, the statement quantifies over arbitrary
functors equipped with their `IsRightDerivedFunctor` data, and characterizes the maps of the
triangle by their composites with the supplied comparison maps.

Three elaboration points are worth recording because the obvious spellings
fail.

* `IsRightDerivedFunctor`'s localization functor `L` is implicit and recovered from the unit
  `α : F ⟶ L ⋙ RF`.  With `RF` the identity functor and `α = 𝟙 Qh` the constraint
  `L ⋙ 𝟭 =?= Qh` needs structure eta, so the instance argument `[L.IsLocalization W]` is
  searched while `L` is still a metavariable and the search fails.  Writing
  `(L := DerivedCategory.Qh)` out fixes it.
* `IsGrothendieckAbelian (SheafOfModules O)` must be in scope — not merely derivable — before
  the `DerivedCategory.Qh.IsLocalization` instance can be found at all: without the
  `GrothendieckAbelian` import the search does not fail fast but runs out of heartbeats inside
  `isDefEq`.
* `DerivedCategory.Q.obj K` and `DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj K)`
  are only *definitionally* equal, so composites that mix them are not type-correct at
  `instances` transparency and `rw`/`simp` cannot act on them.  Every such square below is
  therefore closed in term mode, by `calc` steps that are `Category.assoc`, `congrArg`, or a
  named naturality hypothesis.  This is the same technique, and for the same reason, as in
  the `j_!` companion of Stacks Tag 08BU, in
  `Preliminaries.CohomologyOfSheaves.ExtensionByZero.MayerVietorisTriangle`.

The morphism property is written out as
`HomotopyCategory.quasiIso (SheafOfModules.{u} O) (ComplexShape.up ℤ)` at every occurrence
rather than abbreviated, so that a single spelling reaches every instance.

## References

* [Stacks Project, Tag 08BV](https://stacks.math.columbia.edu/tag/08BV)
* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
* [Stacks Project, Tag 01EB](https://stacks.math.columbia.edu/tag/01EB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open CategoryTheory.Pretriangulated
open ExtensionByZeroModules

universe u

namespace DCAG.Cohomology.RestrictionCover

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-! ### The identity functor as a right derived functor -/

/-- The identity functor on `D(O)` is the right derived functor of `Qh` along the identity.
The localization functor `L` is written out: it is implicit in `IsRightDerivedFunctor` and
recovered from the unit, and `L ⋙ 𝟭 =?= Qh` leaves it a metavariable when the instance
argument `[L.IsLocalization _]` is searched. -/
public instance identityRightDerivedUnit :
    (CategoryTheory.Functor.id (DerivedCategory (SheafOfModules.{u} O))).IsRightDerivedFunctor
      (L := DerivedCategory.Qh)
      (𝟙 (DerivedCategory.Qh (C := SheafOfModules.{u} O)))
      (HomotopyCategory.quasiIso (SheafOfModules.{u} O) (ComplexShape.up ℤ)) :=
  Functor.isRightDerivedFunctor_of_inverts _ _ (Iso.refl _)

/-! ### The middle term as a biproduct -/

/-- First projection out of the middle term. -/
public def restrictionCoverFst (U V : Opens X) :
    restrictionCoverMiddle O U V ⟶ restrictPush O U where
  app _ := biprod.fst
  naturality _ _ _ := by simp [restrictionCoverMiddle]

/-- Second projection out of the middle term. -/
public def restrictionCoverSnd (U V : Opens X) :
    restrictionCoverMiddle O U V ⟶ restrictPush O V where
  app _ := biprod.snd
  naturality _ _ _ := by simp [restrictionCoverMiddle]

/-- First inclusion into the middle term. -/
public def restrictionCoverInl (U V : Opens X) :
    restrictPush O U ⟶ restrictionCoverMiddle O U V where
  app _ := biprod.inl
  naturality _ _ _ := by simp [restrictionCoverMiddle]

/-- Second inclusion into the middle term. -/
public def restrictionCoverInr (U V : Opens X) :
    restrictPush O V ⟶ restrictionCoverMiddle O U V where
  app _ := biprod.inr
  naturality _ _ _ := by simp [restrictionCoverMiddle]

/-- `DerivedCategory.Q` preserves binary biproducts.  Seated here as an instance rather than
supplied by a `letI` inside the definition below: a `letI`-bound instance in a definition body
leaves a `let` in the term, which stops `simp` from unfolding that definition at all, so the
projection lemmas for the resulting isomorphism never fire. -/
public instance derivedQPreservesBinaryBiproducts :
    PreservesBinaryBiproducts (DerivedCategory.Q (C := SheafOfModules.{u} O)) :=
  preservesBinaryBiproducts_of_preservesBinaryProducts _

/-! ### What remains

`resolutionCoverMiddleIso`, the comparison isomorphism
`R ⋙ (restrictionCoverMiddle O U V).mapHomologicalComplex ⋙ Q ≅ Q ⋙ derivedCoverMiddle O RU RV`,
is not built here, and neither is the Mayer--Vietoris theorem that consumes it.  The component
isomorphism `coverMiddleComponentIso` above exists; what is missing is its naturality in the
complex.  The obstruction: the `HasBinaryBiproduct` instance that `biprod.hom_ext`
synthesizes for the target `(derivedCoverMiddle O RU RV).obj (Q.obj L)` is a different term from
the one carried by the `biprod.lift` in `coverMiddleComponentIso`, so in those goals
`biprod.lift_fst` does not fire at all, `rw [Iso.trans_hom]` reports that `(?α ≪≫ ?β).hom` does
not occur in a target that displays exactly that, and the defeq between the two spellings of the
comparison runs past 200000 heartbeats inside `isDefEq`.  The abstract lemmas
`biprod_lift_comp_map`, `comp_biprod_lift` and `biprod_lift_congr` above are uniform in their
instances and are the intended ingredients; what is still needed is a functor-level
identification of `Q ⋙ derivedCoverMiddle O RU RV` as the biproduct of `Q ⋙ RU` and `Q ⋙ RV`,
from which naturality follows without any pointwise `biprod` matching.
-/

end DCAG.Cohomology.RestrictionCover
