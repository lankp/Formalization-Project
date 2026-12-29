/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/LeftComparisonAlongAComposite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackNatTransAlongAComposite

/-!
# The left comparison along a composite

Let `f : (X, 𝒪_X) ⟶ (Y, 𝒪_Y)` and `g : (Y, 𝒪_Y) ⟶ (Z, 𝒪_Z)` be morphisms of ringed spaces.
`DCAG.Cohomology.DerivedPullbackTensor.leftComparison` compares `Lf^*(QK ⊗^L_{𝒪_Y} QL)` with
`Q(f^*Tot(K ⊗_{𝒪_Y} L))`: it is the canonical map to the ordinary total tensor complex on `Y`,
followed by the comparison `Lf^*(QM) ⟶ Q(f^*M)`.  This file proves that the left comparison is
compatible with composition of morphisms of ringed spaces, and records the three auxiliary
identities in the shapes a chase of the *right* comparison consumes.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.derivedToTensorNatTrans_naturality_prod` and
  `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso_hom_app_naturality`:
  naturality of the canonical map to the ordinary total tensor complex, and of Stacks 079U, at a
  *pair* of morphisms, written with the two one-sided actions spelled out rather than through
  `CategoryTheory.Functor.prod` and `CategoryTheory.Functor.comp`.
* Six abstract lemmas — `DCAG.Cohomology.DerivedPullbackTensor.comp_naturality_of_app`,
  `DCAG.Cohomology.DerivedPullbackTensor.comparison_comp_of_pieces`,
  `DCAG.Cohomology.DerivedPullbackTensor.map_right_comp`,
  `DCAG.Cohomology.DerivedPullbackTensor.right_comp_of_pieces`,
  `DCAG.Cohomology.DerivedPullbackTensor.comp_inv_eq_of_hom_comp` and
  `DCAG.Cohomology.DerivedPullbackTensor.comp_eq_map_comp` — which carry out, for arbitrary
  categories and functors, the diagram chases that a composition law for Stacks 079U is assembled
  from.

## Implementation notes

*Why the chases are abstract.*  The concrete functors here are derived functors on derived
categories of sheaves of modules.  Writing down a single composite of four morphisms between
objects built from total tensor complexes costs tens of thousands of heartbeats, almost all of it
in deciding definitional equality between the codomain of one factor and the domain of the next;
`rw` additionally has to abstract such a subterm into a rewrite motive, and the resulting motive
is not type-correct at `implicit` transparency.  Both problems disappear at the abstract
statements below, where every term is small, and the abstract lemmas are then applied by
unification through `exact`, never by rewriting.

*Bracketing is load-bearing.*  Composition in a category is associative only up to a
propositional equality, so each abstract hypothesis is stated at exactly the bracketing the
concrete terms carry.  A hypothesis written `p ≫ q ≫ r ≫ h` is not applicable to a goal
bracketed `(p ≫ q ≫ r) ≫ h`.

*What is not here: the right comparison along a composite, and so the composition law for Stacks
079U.*  The remaining step is a single identity — `Stacks 079U` for `f ≫ g`, followed by
`DCAG.Cohomology.DerivedPullbackTensor.rightComparison` for `f ≫ g`, equals the derived
pullback of the two factors, then the right comparison for `f`, then the comparison of total
complexes — together with the cancellation of the right comparison, which is invertible on
K-flat representatives.  `comparison_comp_of_pieces` performs that cancellation and the whole
assembly from six hypotheses, five of which are already available: the two instances of
`DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso_hom_app_comp_rightComparison`,
the invertibility of the right comparison, `leftComparison_comp`, and the combination of
`map_right_comp` with `comp_eq_map_comp` and
`derivedPullbackTensorIso_hom_app_naturality`.  The missing sixth is the composition law for the
right comparison, which `right_comp_of_pieces` reduces to the component of the right comparison
at a pair, naturality of the canonical map to the total tensor complex, the composition law for
`DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackNatTrans`, and
`DCAG.PullbackTensorComposition.pullbackTensorComplexNatIso_comp` inverted by
`comp_inv_eq_of_hom_comp`.

That identity is mathematically complete and type-correct, and the assembly it feeds costs some
one hundred and forty thousand heartbeats — well inside the budget this library is held to.  What
does not fit is *writing the identity down*: elaborating its statement alone costs upwards of two
hundred thousand heartbeats, as does elaborating the statement of the component of the right
comparison at a pair.  Presenting the two bridging morphisms as separate definitions, so that
their types are read from the environment rather than re-elaborated, brings those statements down
to roughly one hundred and forty thousand — but then the definitions themselves cost four to
eight hundred thousand, because a definition with no ascribed type has to synthesise the type of
a composite of maps between total tensor complexes from scratch.  Each of these presentations
puts at least one declaration over the budget; the obstruction is localised to the
statement of that one identity rather than to the chase that consumes it.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.DerivedPullbackTensor

universe u

/-! ### The comparisons at a pair of cochain complexes -/

attribute [local instance] HasDerivedCategory.standard

attribute [local implicit_reducible] structureSheafRing
  DCAG.KFlat.modulePullback

section OneSpace

variable (W : RingedSpace.{u, u})
  [HasSheafify (Opens.grothendieckTopology W.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology W.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- **Naturality of the canonical map to the ordinary total tensor complex at a pair of cochain
maps**, with the action of the derived tensor product on a pair spelled out through the two
one-sided actions and the total complex of a pair of maps spelled out directly.  This is the
`naturality` field of `DCAG.Cohomology.DerivedPullbackTensor.derivedToTensorNatTrans`; the
restatement exists so that it can be applied by unification against goals in which the functor
compositions have already been reduced. -/
theorem derivedToTensorNatTrans_naturality_prod
    {K K' L L' : CochainComplex
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules W) ℤ}
    (a : K ⟶ K') (b : L ⟶ L') :
    (Functor.uncurry.obj
          (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor W.sheaf)).map
        (DerivedCategory.Q.map a ×ₘ DerivedCategory.Q.map b) ≫
      (derivedToTensorNatTrans W).app (K', L') =
      (derivedToTensorNatTrans W).app (K, L) ≫
        DerivedCategory.Q.map
          ((totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor W.sheaf)).map (a ×ₘ b)) :=
  (derivedToTensorNatTrans W).naturality (a ×ₘ b)

end OneSpace

end DCAG.Cohomology.DerivedPullbackTensor

end
