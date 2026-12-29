/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackExistence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPullback.AcyclicityOfDegreewisePullback
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackOfRingedTopoi
public import Preliminaries.ModulesOnSites.FlatMorphisms.PullbackPreservesFlatness
public import Preliminaries.Tags.StacksAttribute

/-!
# The derived pullback along a morphism of ringed topoi exists and is exact

Let `f : (Sh(C), O) ⟶ (Sh(C'), O')` be a morphism of ringed topoi.  Tag 06YY asserts that there
is an exact functor of triangulated categories

`Lf^* : D(O') ⟶ D(O)`

with `Lf^* K^• = f^* K^•` for every K-flat complex `K^•` of `O'`-modules with flat terms, and in
particular for every bounded above complex of flat `O'`-modules.

`library/Preliminaries/CohomologyOnSites/DerivedPullback/DerivedPullbackOfRingedTopoi.lean`
proves all of this *relative to* the hypothesis
`DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.PullbackInvertsQuasiIso f IsKFlat` —
that degreewise pullback carries a quasi-isomorphism between K-flat complexes with flat terms to
an isomorphism of `D(O)`.  **This file discharges that hypothesis**, so Tag 06YY holds with no
input beyond `f` being a morphism of ringed topoi.

## How the hypothesis is discharged

The source gets it from the factorization `f^* = (f^{-1}-) ⊗_{f^{-1}O'} O` together with
Tags 0G7E and 06YT.  The route that closes in this tree is the other one the source offers,
through the splicing of the cycles sequences: the hypothesis reduces, by
`DCAG.Sheaves.RingedToposDerivedPullback`'s
`pullbackInvertsQuasiIso_isKFlat_of_pullbackPreservesShortExact`, to Tag 0G6R — that pullback
keeps a short exact sequence with flat third term short exact — and Tag 0G6R reduces in turn to
Tag 05VD for the abstract module pullback, which is
`AlgebraicGeometry.RingedToposSiteHom.pullbackPreservesShortExact` of
`library/Preliminaries/ModulesOnSites/FlatMorphisms/PullbackPreservesFlatness.lean`.  The
flatness of the cycles that Tag 0G6R consumes there is Tag 0G7C, which is unconditional.

## Main results

* `pullbackInvertsQuasiIso_isKFlat`: **the hypothesis carried by every ringed-topos derived
  pullback result in this tree, discharged.**
* `isIso_derivedPullbackComparison_app_kFlat` and
  `isIso_derivedPullbackComparison_app_boundedAbove`: **the two computation assertions of
  Tag 06YY**, likewise.

## Implementation notes

*What `hmos` is, and why it is not an added hypothesis.*
`AlgebraicGeometry.RingedToposSiteHom` asks only that the underlying functor `f.u` be
*continuous*; left exactness of `f^{-1}` is not a field of it.  A morphism of ringed topoi in the
source's sense has that exactness, and `f.u.IsMorphismOfSites Y.J X.J` is exactly what supplies
it — it is what makes `f` a morphism of ringed *topoi* at all, as
`AlgebraicGeometry.RingedToposSiteHom.toToposHom` records.  The same hypothesis is carried by the
Tag 05VD, Tag 0G6R and Tag 04JC statements of this chain for the same reason.

*The instance argument.*  The clauses below that mention `Lf^*` by name are stated in the binder
context of `DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullback`, which takes
`HasLeftDerivedFunctor` as an instance argument — the functor cannot be written down without it.
That argument is **not** a residual hypothesis: it is a `Prop` class, it is discharged for every
morphism of ringed topoi by `hasLeftDerivedFunctor_pullbackOnHomotopy` below, and by proof
irrelevance `derivedPullback f` is the same functor whichever witness is supplied.

*Why this is a separate module and not an extension of the Tag 06YY file.*  The reduction to
Tag 0G6R lives in
`library/Preliminaries/CohomologyOnSites/DerivedPullback/AcyclicityOfDegreewisePullback.lean`
, which imports
`library/Preliminaries/CohomologyOnSites/DerivedPushforward/AdjunctionAcyclicityInput.lean`,
which imports the Tag 06YY file for `isKFlat_mappingCone`.  Adding the discharge to the Tag 06YY
file itself would therefore close an import cycle.  Nothing is restated: each clause below is one
application of the corresponding conditional result, with the discharged hypothesis supplied.

## References

* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
* [Stacks Project, Tag 0G6R](https://stacks.math.columbia.edu/tag/0G6R)
* [Stacks Project, Tag 0G7C](https://stacks.math.columbia.edu/tag/0G7C)
* [Stacks Project, Tag 05VD](https://stacks.math.columbia.edu/tag/05VD)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction
open DCAG.Sheaves.RingedToposDerivedPullback

namespace DCAG.Cohomology.DerivedPullbackOnRingedTopoi

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X Y : RingedTopos.{u, u, u}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify Y.J AddCommGrpCat.{u}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (f : RingedToposSiteHom X Y) (hmos : f.u.IsMorphismOfSites Y.J X.J)

include hmos in
/-- **Degreewise pullback inverts the quasi-isomorphisms between K-flat complexes with flat
terms.**  This is the hypothesis that the ringed-topos derived pullback and the derived
adjunction of Tag 07A6 were carrying as a parameter, and it holds along every morphism of ringed
topoi.

It reduces to Tag 0G6R by the splicing argument of
`DCAG.Sheaves.RingedToposDerivedPullback.acyclic_pullbackComplex_of_kFlat_of_acyclic`, and
Tag 0G6R is now unconditional. -/
theorem pullbackInvertsQuasiIso_isKFlat : PullbackInvertsQuasiIso f (IsKFlat (Y := Y)) :=
  pullbackInvertsQuasiIso_isKFlat_of_pullbackPreservesShortExact f
    (RingedToposSiteHom.pullbackPreservesShortExact f) hmos

variable [(pullbackOnHomotopy f).HasLeftDerivedFunctor
  (HomotopyCategory.quasiIso
    (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) (ComplexShape.up ℤ))]

include hmos in
/-- **Tag 06YY, the computation on bounded above complexes of flat modules.**  A bounded above
complex of flat `O'`-modules is K-flat by Tag 06YQ, so its derived pullback is computed by
degreewise pullback. -/
@[stacks 06YY "computation on bounded above flat complexes"]
theorem isIso_derivedPullbackComparison_app_boundedAbove
    (K : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) ℤ)
    (hbound : ∃ n : ℤ, K.IsStrictlyLE n)
    (hflat : ∀ i : ℤ, SheafOfModules.IsFlat.{u, u, u, u} (O := Y.O) (K.X i)) :
    IsIso ((derivedPullbackComparison f).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)) :=
  isIso_derivedPullbackComparison_app_of_boundedAbove_of_flat f
    (pullbackInvertsQuasiIso_isKFlat f hmos) K hbound hflat

end DCAG.Cohomology.DerivedPullbackOnRingedTopoi

end
