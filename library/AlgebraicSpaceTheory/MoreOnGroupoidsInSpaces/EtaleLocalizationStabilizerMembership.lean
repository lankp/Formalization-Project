/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/EtaleLocalizationStabilizerMembership.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.EtaleLocalizationStrongSplitting
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.Splittings
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.EtaleLocalizationArrowContainment.StrongSplitting
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.EtaleLocalizationStabilizerPart
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import SchemeTheory.EtaleCohomology.GlobalSectionsClosed.InverseImage
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.AffineQuotientPoints
public import SchemeTheory.GroupoidSchemes.Stabilizer.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The stabilizer-supported membership criterion for Stacks 0DTC

Stacks 0DTC is Stacks 03FM with the strong splitting situation of Stacks 04RL replaced by the
splitting situation of Stacks 0DTB and *strongly split* replaced by *split*.  Both proofs run on
an open `Z_u` of the scheme-theoretic fibre `F_u = R ×_{s, U} Spec κ(u)` which is finite over
`κ(u)`, and they differ in which open that is: for Stacks 04RL it is the piece supported on the
arrows with both endpoints at `u`
(`AlgebraicGeometry.Space.StrongSplittingSituation.exists_fiberOpens_stabilizer`), while for
Stacks 0DTB it is the piece supported on the arrows underlying the points of the stabilizer group
scheme over `u` (`AlgebraicGeometry.Space.SplittingSituation.exists_fiberOpens_stabilizer`),
which is in general a proper subset of the former.

This file supplies, for the second open, the two inputs that
`StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/EtaleLocalizationArrowContainment.lean` and
`library/AlgebraicSpaceTheory/MoreOnGroupoidsInSpaces/EtaleLocalizationSplittingExistence.lean` have
only for the first.

The first is the **membership criterion**.  It is proved here in a form that does not mention
either support condition: a section of the ambient fibre product `Spec κ(u) ×_{u, U, s} R` over a
scheme of the site factors through the open subspace which an open `W` of `F_u` cuts out exactly
when every point of the test scheme is carried by the arrow to a point of `W`, read in `R`
(`AlgebraicGeometry.Space.exists_lift_fibreOpenPair_iff`).  Specializing the support gives back
the criterion of Stacks 04RL and, for the first time, the criterion for Stacks 0DTB
(`AlgebraicGeometry.Space.exists_lift_stabilizerFibrePair_iff`).

The second is that the **stabilizer-supported open contains the unit**.  In the strong splitting
situation this is immediate, because the unit arrow has target `u` and the open is supported on
the arrows with target `u`.  For the stabilizer-supported open it is not, and the identification
of the unit of the finite part with the Yoneda image of the identity `e : U ⟶ R` of the groupoid
scheme — `DCAG.Groupoids.GroupoidScheme.unit_hom_eq_yoneda_map_identity` of
`StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/EtaleLocalizationQuasiSplittingPoint.lean` — is
*not* what settles it.  What settles it is that the unit is a **section**: its source and its
target are both the base point, so `AlgebraicGeometry.exists_stabilizer_lift` factors it through
the stabilizer group scheme on the nose, and the pointwise condition follows.  Only `unit_source`
and `AlgebraicGeometry.Space.FinitePartUniversalOpen.unit_comp_target` are used, exactly as in
the strong case.

With both inputs in hand the étale neighbourhood and the point of Stacks 0DTC are produced:
`DCAG.Groupoids.GroupoidScheme.exists_etale_point_of_splittingSituation` is the exact analogue,
in Situation 0DTB, of `AlgebraicGeometry.Space.exists_etale_point_of_strongSplittingSituation`,
and it proves **three of the four assertions of Stacks 0DTC**.  The fourth, that `R|_{U'}` is
split over `u'`, is not proved here; it is proved in
`StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/EtaleLocalizationStabilizerContainment.lean`,
and the implementation notes below say what that file had to do.

## Implementation notes

### The membership criterion

`AlgebraicGeometry.Space.exists_lift_fibrePair_iff` of
`StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/EtaleLocalizationArrowContainment.lean` uses its
support hypothesis `hW` exactly once, in its last line.  Everything before that line is the
descent of the membership question through Yoneda to the site and then to schemes, where it
becomes a containment of set-theoretic images.  That part is transcribed here unchanged, with
the final step left as the containment itself; the statement proved is therefore the same
theorem with the support condition abstracted, and the two specializations are three-line
consequences.

Membership is a purely topological condition because `Z_u` is an *open* subscheme of the fibre,
which is why the criterion is a pointwise one.

Injectivity of the inclusion of the fibre is taken from the homeomorphism
`AlgebraicGeometry.Scheme.Hom.fiberHomeo` onto the set-theoretic preimage, as in
`AlgebraicGeometry.Space.StrongSplittingSituation.exists_fiberOpens_stabilizer`, rather than from
an embedding instance.

### Why the chain to the point is retranscribed

`AlgebraicGeometry.Space.etaleLocalFibrePoint` and the seven declarations leading to it take the
support hypothesis `hW` of Situation 04RL as an argument, and use it only to produce the
set-theoretic containment `AlgebraicGeometry.Space.unitFibreSection_range_le`.  A different
hypothesis cannot be substituted into a declaration that names `hW` in its type, so the chain
`unitOpenLift`, `unitOpenSection`, `containsSection_fibreFiniteOpenSubspace`,
`mem_finitePartWithSection`, `etaleLocalFibrePoint`, `objectProjection_fibrePoint`,
`lies_over_fibrePoint` is repeated here with the suffix `Stabilizer`, the proofs transcribed
unchanged and only the containment replaced.

### What is not reached here: the splitting condition of Stacks 0DTC

What remains after this file is the `contains_stabilizer` field of
`AlgebraicGeometry.GroupoidInAlgebraicSpaces.Splitting`: every point of the stabilizer of
`R|_{U'}` over `u'` lies in `Z_univ`.  The arrow containment of Stacks 03FM is obtained in
`EtaleLocalizationArrowContainment.lean` from
`AlgebraicGeometry.Space.FinitePartUniversalOpen.exists_toRestriction_eq`, which needs a predicate
`P` on arrows that cuts out the open subspaces named by the relevant sections of `U'`
(`AlgebraicGeometry.Space.FinitePartUniversalOpen.CutsOut`) and **depends on an arrow only through
its target**.  For Situation 0DTB the predicate the criterion above forces is membership in the
set-theoretic image of `AlgebraicGeometry.stabilizerArrow` over `u`, and that predicate is *not*
target-invariant: the image of `stabilizerArrow` is the preimage under `(t, s)` of the image of
the diagonal of `U`, and a point of `U ×_S U` whose two projections are both `u` need not lie on
the diagonal.  So `AlgebraicGeometry.Space.FinitePartUniversalOpen.target_eq_of_cutsOut` does not
apply, and no choice of target-invariant predicate cuts out the stabilizer-supported open.

`AlgebraicGeometry.Space.mem_fiberOpen_iff_target_of_isReduced` says the obstruction disappears on
*reduced* test objects, where the two predicates agree and the target-invariant one is available.
`StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/EtaleLocalizationStabilizerContainment.lean`
exploits that: it replaces `CutsOut` by the two-argument
`AlgebraicGeometry.Space.FinitePartUniversalOpen.CutsOutRel`, which may see the section of `U'`
as well as the arrow, and reads membership on the spectra of the residue fields of the test
object, which are reduced.  No extensionality principle for
`AlgebraicGeometry.Space.FiniteOpenSubspace` on reduced sections is needed, and
`DCAG.Groupoids.GroupoidScheme.exists_split_of_splittingSituation` there proves all four
assertions of Stacks 0DTC in Situation 0DTB.

*No attribute is attached in this file*; the Stacks 0DTC attribute sits on that theorem.

## References

* [Stacks Project, Tag 03FM](https://stacks.math.columbia.edu/tag/03FM)
* [Stacks Project, Tag 04RL](https://stacks.math.columbia.edu/tag/04RL)
* [Stacks Project, Tag 04RU](https://stacks.math.columbia.edu/tag/04RU)
* [Stacks Project, Tag 0DTB](https://stacks.math.columbia.edu/tag/0DTB)
* [Stacks Project, Tag 0DTC](https://stacks.math.columbia.edu/tag/0DTC)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

open GroupoidInAlgebraicSpaces

/-- Pullbacks of presheaves on the big fppf site over `S`, given directly: instance search for
them times out under Lean v4.35.0. -/
local instance (priority := high) hasPullbacks_presheaf_etaleLocalizationStabilizerMembership
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S} :
    HasPullbacks ((BigFppfOver C S hS)ᵒᵖ ⥤ Type u) :=
  Limits.functorCategoryHasLimitsOfShape

local instance (priority := high) hasPullback_presheaf_etaleLocalizationStabilizerMembership
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {X Y Z : (BigFppfOver C S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  hasPullbacks_presheaf_etaleLocalizationStabilizerMembership.has_limit _

variable {S : Scheme.{u}} (G : DCAG.Groupoids.GroupoidScheme S)
  (C : BigFppfSite.{u}) (hS : C.Contains S) (hU : C.Contains G.objects.left)
  (hR : C.Contains G.arrows.left) (u : G.objects.left)
  (hK : C.Contains (Spec (G.objects.left.residueField u)))
  (hP : C.Contains (pullback G.source G.target).left)
  (W : (G.source.left.fiber u).Opens)
  (hWfin : AlgebraicGeometry.IsFinite (W.ι ≫ G.source.left.fiberToSpecResidueField u))

/-- The inclusion of a scheme-theoretic fibre is injective, being the composition of the
homeomorphism onto the set-theoretic preimage with the inclusion of that preimage. -/
theorem injective_fiberι : Function.Injective (G.source.left.fiberι u) := fun _a _b h =>
  (G.source.left.fiberHomeo u).injective (Subtype.ext h)

end AlgebraicGeometry.Space

end
