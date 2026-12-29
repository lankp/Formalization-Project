/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/ZariskiSiteFirstCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.Points
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.DegreeOneFlasqueVanishing
public import Preliminaries.Injectives.Sheaves.Cohomology.Leray.LowDegreeSequence
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.Topology.Sheaves.AddCommGrpCat
public import Mathlib.Topology.Sheaves.LocallySurjective
public import SchemeTheory.AlgebraicCurves.GlueingSquishing.GlueingPicardSequence
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.DualNumber
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Limits
public import Mathlib.Topology.Sheaves.Skyscraper
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Derivation.Basic
public import SchemeTheory.PicardSchemesOfCurves.GaloisDescent.Pullback
public import SchemeTheory.Varieties.PicSurjectiveFinite.Basic
public import SchemeTheory.Varieties.ProperGeomConnected.Basic
public import Preliminaries.CohomologyOfSheaves.Torsors.GeneratorsOfARankOneModule
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Topology.Sheaves.Forget
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import Preliminaries.SheavesOfModules.ReflexiveHull.LocalKernelPresentation
public import Preliminaries.CohomologyOnSites.Torsors.PicardGroupOfARingedSite
public import Preliminaries.SitesAndSheaves.Point.OpensPointFiberStalk

/-!
# First cohomology of the units on the Zariski site of a scheme

The site of opens of a scheme, carrying the structure sheaf, is a locally ringed site: the fibre
of the structure sheaf at the point of that site attached to a point of the space is the local
ring there. Feeding this to the identification of first cohomology of the units with the Picard
group of a locally ringed site gives `H¹_{Zar}(X, 𝐆_m) = Pic(X)`, normalized on every line
bundle by its torsor of local generators.

## Main results

* `DCAG.Picard.ZariskiSite.schemeRingedSite_isLocallyRinged`: the ringed site of opens of a
  scheme is locally ringed.
* `DCAG.Picard.ZariskiSite.zariskiH1UnitsAddEquivPicardGroup`: the identification
  `H¹_{Zar}(X, 𝐆_m) = Pic(X)`.
* `DCAG.Picard.ZariskiSite.zariskiH1UnitsAddEquivPicardGroup_symm_classOf`: it sends the class
  of an invertible module to the cohomology class of its torsor of generators, which fixes the
  identification rather than only asserting that one exists.

## Implementation notes

The ringed site used is `DCAG.AlgebraicGeometry.ReflexiveModules.schemeRingedSite`, the only
ringed site built from a scheme whose three universes agree, which is what the development of
Tag 040E is stated for. The ringed sites of the big and small sites of schemes are
`AlgebraicGeometry.RingedSite.{u + 1, u, u}` and so are out of its reach.

Local ringedness is read off the stalks through
`AlgebraicGeometry.RingedSite.isLocallyRinged_of_local_stalks`. The conservative family of
points is Mathlib's family attached to the points of the space, whose membership predicate is an
equality of points, so the stalk computation is needed only at those points and no comparison of
site points enters.

The sheafification and `Ext` instances for abelian sheaves on the site of opens are found by
instance search, so the identification is unconditional: unlike on the big sites of schemes, no
`HasSheafify` or `HasExt` hypothesis has to be carried.

The identification of Tag 03P8 with the cohomology of the other topologies is not here. Four of
the six identifications of that tag — the comparisons of `H¹_{fppf}`, `H¹_{syntomic}`,
`H¹_{smooth}` and `H¹_{étale}` with `H¹_{Zar}` — need `Pic(𝒪_τ) = Pic(X)`, which is
Tag 03DX.  Its essential-surjectivity half is available at `τ = fppf`,
`AlgebraicGeometry.BigFppfOver.quasicoherentIsEssImageAssociatedModule'` (in
`StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.EffectiveGlueAgreementTransport`), so the
`H¹_{fppf}` comparison is not blocked on it; at the syntomic, smooth and étale topologies it is
still open, carried as the hypothesis
`AlgebraicGeometry.BigFppfOver.BaseQuasicoherentIsEssImageAssociatedModule τ` (in
`StacksFrontier.AlgebraicGeometry.EtaleCohomology.QuasiCoherentSmallEtaleBigSite`).

## References

* [Stacks Project, Tag 03P8](https://stacks.math.columbia.edu/tag/03P8)
* [Stacks Project, Tag 040E](https://stacks.math.columbia.edu/tag/040E)
* [Stacks Project, Tag 04EU](https://stacks.math.columbia.edu/tag/04EU)
* [Stacks Project, Tag 09NU](https://stacks.math.columbia.edu/tag/09NU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace DCAG.Picard.ZariskiSite

open DCAG.AlgebraicGeometry.ReflexiveModules (schemeRingedSite)

/-- The fibre of the structure sheaf of a scheme at the point of the site of its opens attached
to a point of the space is the local ring of the scheme there. -/
theorem isLocalRing_presheafFiber_structurePresheaf (X : Scheme.{u}) (x : ↥X) :
    IsLocalRing ↥(((Opens.pointGrothendieckTopology x).presheafFiber
      (A := CommRingCat.{u})).obj (schemeRingedSite X).O.obj) := by
  have h : IsLocalRing ↥(X.presheaf.stalk x) := inferInstance
  exact (Opens.pointFiberStalkIso x X.presheaf).commRingCatIsoToRingEquiv.symm.isLocalRing

/-- **The ringed site of opens of a scheme is locally ringed.** Every point of the site is
attached to a point of the space, where the stalk of the structure sheaf is a local ring. -/
theorem schemeRingedSite_isLocallyRinged (X : Scheme.{u}) :
    RingedSite.IsLocallyRinged (schemeRingedSite X) := by
  refine RingedSite.isLocallyRinged_of_local_stalks (schemeRingedSite X)
    (Opens.pointsGrothendieckTopology ↥X)
    (Opens.isConservativeFamilyOfPoints_pointsGrothendieckTopology ↥X) ?_
  intro p hp
  obtain ⟨x, rfl⟩ := (ObjectProperty.ofObj_iff _ p).1 hp
  exact isLocalRing_presheafFiber_structurePresheaf X x

variable (X : Scheme.{u})

/-- The abelian group structure on the Picard group of the ringed site of opens of a scheme,
named because instance search does not find it through the universe constraints of a ringed
site. -/
local instance zariskiPicardGroupAddCommGroup :
    AddCommGroup (DCAG.SheafOfModules.Picard.PicardGroup (schemeRingedSite X).O.obj
      (DCAG.SheafOfModules.Tensor.ringSheaf (schemeRingedSite X).O).2) :=
  DCAG.SheafOfModules.Picard.instAddCommGroupPicardGroup (schemeRingedSite X).O.obj
    (DCAG.SheafOfModules.Tensor.ringSheaf (schemeRingedSite X).O).2

end DCAG.Picard.ZariskiSite

/-! ### The identification of the Picard group with the cohomology of the units of the space

The last identification of Tag 03P8, `Pic(X) = H¹(X, 𝒪_X^*)`, is the identification of Tag 09NU
over the Picard group of a scheme, which the library already carries. The tag is recorded on it
here. -/

end
