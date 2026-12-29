/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/CoherentInternalHomOnSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: corrected; reduced to the declarations that this library needs; names of modules.
It was changed by Pat Lank in 2026; results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.CoherentExtensionOnSite
public import Preliminaries.ModulesOnSites.Topologies.CoherentKernelOnSite
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentFromCoherence
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceFiniteFamilies
public import Preliminaries.ModulesOnSites.Sheaf.UniverseLift
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InternalHomFreeBaseCase
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomRestriction
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Coherence of the internal Hom on a ringed site

Let `X` be a ringed site and let `F`, `G` be sheaves of `𝒪_X`-modules.
[Stacks, Tag 01CQ](https://stacks.math.columbia.edu/tag/01CQ) asserts, for a ringed *space*,
that `𝓗om_{𝒪_X}(F, G)` is locally the kernel of a map between finite direct sums of copies of
`G`, and consequently that it is coherent as soon as `F` is of finite presentation and `G` is
coherent.  This file proves the coherence assertion on an arbitrary ringed site.

The kernel description is already available there:
`StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.FinitePresentationKernel` proves that
internal Hom against `G` carries a finite coproduct in its first variable to a product and a
cokernel to a kernel, that `𝓗om(𝒪, G) ≅ G`, that a universe lift of the sections of both
arguments changes nothing, and Stacks 0E8H.  What is added here is the *coherence* conclusion,
and what it needs beyond that file is one closure property of coherence that was missing at the
module universe of the internal Hom — finite products — together with the two transfers of
coherence along a universe lift of the sections.

The proof is the source's.  Coherence is local on the site (Stacks 03DN), the internal Hom
commutes with restriction to a slice (Stacks 0E8H), and a coherent sheaf of modules has a finite
global presentation on each member of a family covering the final object; on such a member the
internal Hom out of the presented module is the kernel of a map between finite products of
copies of the target, and kernels and finite products of coherent modules are coherent
(Stacks 01BY(3)).

## Main results

* `DCAG.SheafOfModules.isCoherentOnSite_uliftForPresentation` and
  `DCAG.SheafOfModules.isCoherentOnSite_of_moduleULift`: coherence is unchanged by a universe
  lift of the sections, in both directions.
* `AlgebraicGeometry.RingedSite.isCoherentOnSite_internalHomSheaf_cofan`,
  `..._of_presentation` and `..._of_hasFiniteGlobalPresentation`: **Stacks 01CQ(2) on a ringed
  site** for a module which is a finite coproduct of copies of the structure sheaf, which is
  presented by two such, and which has a finite global presentation.

## Implementation notes

**No `@[stacks 01CQ]` attribute is carried.**  That tag is about a ringed space, where both of
its assertions are proved — `DCAG.SheafOfModules.sheafHom_locallyKernelFiniteCoproduct` and
`DCAG.SheafOfModules.sheafHom_isCoherent` of
`Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomSlice`, and again through
`Preliminaries.SheavesOfModules.InternalHomCoherent.LocalKernel`.  What is new here is the
site-level statement, which is not what the tag says.

**Why finite products of coherent modules had to be proved again.**  The module universe of the
internal Hom of a ringed site with objects in `Type u`, morphisms in `Type v` and coefficient
rings in `CommRingCat.{w}` is `max u v m`, never `m`; so every closure property of coherence
used here has to hold at a module universe *above* the universe of the coefficient rings.
Kernels (`DCAG.SheafOfModules.isCoherentOnSite_kernel`), extensions
(`DCAG.SheafOfModules.isCoherentOnSite_middle`) and isomorphisms
(`DCAG.SheafOfModules.isCoherentOnSite_of_iso`) are all available there.  Finite **products**
were not: `DCAG.SheafOfModules.isCoherentOnSite_biprod` and
`DCAG.SheafOfModules.isCoherentOnSite_pi` are stated at the module universe of the coefficient
rings, and that pin is not an artefact of their binders — relaxing it in place was tried and
fails.  Their proof compares the relations among a finite family of sections of the product with
the relations among the first components, through a morphism *out of the relations presheaf and
into the second factor*; the relations presheaf takes values in modules over the coefficient
rings, so its target has to live in the ring universe.
`DCAG.SheafOfModules.isCoherentOnSite_of_bijective_pi` proves the finite-product case by a
route which needs no such comparison: it peels one factor off at a time and reads the remaining
factors as the kernel of the projection onto it, so the only inputs are
`DCAG.SheafOfModules.isCoherentOnSite_middle` and the sectionwise description of that kernel,
both at a free module universe.

**Why the product is given on sections.**
`DCAG.SheafOfModules.isCoherentOnSite_of_bijective_pi` asks for a jointly sectionwise
bijective family rather than for a limit cone, and
`AlgebraicGeometry.RingedSite.bijective_internalHomPre_pi_app` supplies that for the internal
Hom out of a finite coproduct.  `AlgebraicGeometry.RingedSite.isLimitInternalHomSheafFan` is the
same fact as a limit cone and is *not* a substitute: converting it into the sections statement
needs the sections of a categorical product of sheaves of modules to be the product of the
sections, which this tree does not have.  Only the converse direction is available
(`DCAG.SheafOfModules.isLimitFanOfBijectiveApp`), which is why the sections form is the one
proved here.

**The universe bookkeeping.**  Everything is at the module universe `max u v w`, which is where
`AlgebraicGeometry.RingedSite.internalHomSheafULiftUnitIso` and
`AlgebraicGeometry.RingedSite.internalHomSheafULiftIso` live and where
`SheafOfModules.HasFiniteGlobalPresentation` of a module at the ring universe `w` puts its
presenting modules; the lift levels of `SheafOfModules.uliftForPresentation` are matched exactly,
a `ULift` at a different level being a different type even when it lands in the same universe.
`SheafOfModules.exists_coversTop_hasFiniteGlobalPresentation`, which supplies the covering, is at
the module universe of the coefficient rings, so
`AlgebraicGeometry.RingedSite.isCoherentOnSite_internalHomSheaf` is stated there too.

Several applications below carry explicit universe arguments.  That is not decoration: the
module universe appears only inside a `max`, and Lean's universe unifier cannot solve
`max u v w ?t =?= max u v w m` for a metavariable `?t`.

## References

* [Stacks Project, Tag 01BY](https://stacks.math.columbia.edu/tag/01BY)
* [Stacks Project, Tag 01CQ](https://stacks.math.columbia.edu/tag/01CQ)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03EJ](https://stacks.math.columbia.edu/tag/03EJ)
* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
* [Stacks Project, Tag 0E8H](https://stacks.math.columbia.edu/tag/0E8H)
* [Stacks Project, Tag 0GMY](https://stacks.math.columbia.edu/tag/0GMY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w m t

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- Coherence transfers along a sectionwise additive equivalence over the identity of the rings. -/
private theorem isCoherentOnSite_of_sectionwiseAddEquiv {M : _root_.SheafOfModules.{m} R}
    {N : _root_.SheafOfModules.{t} R} (e : ∀ U, M.val.obj U ≃+ N.val.obj U)
    (he : ∀ U (a : R.obj.obj U) (x : M.val.obj U), e U (a • x) = a • e U x)
    (hn : ∀ {V W} (f : V ⟶ W) (x : M.val.obj V),
      e W (M.val.restrictₛₗ f x) = N.val.restrictₛₗ f (e V x))
    (h : _root_.SheafOfModules.IsCoherentOnSite M) : _root_.SheafOfModules.IsCoherentOnSite N := by
  refine .mk' ?_ fun U n s ↦ ?_
  · exact isFiniteType_of_sectionwiseEquiv (fun _ ↦ RingEquiv.refl _) e he hn h.isFiniteType
  · exact CoherentLift.relations_isFiniteType_of_sectionwiseEquiv (fun _ ↦ RingEquiv.refl _)
      (fun _ _ ↦ rfl) e he hn s (h.kernel_isFiniteType U n _)

/-- **Coherence descends along the universe lift of the sections of a sheaf of modules.**  This
is the converse direction of `DCAG.SheafOfModules.isCoherentOnSite_uliftForPresentation`, for
the lift `DCAG.SheafOfModules.moduleULift`; it is what carries coherence from the internal Hom
of a ringed site to its `m`-small model on an essentially `m`-small site. -/
theorem isCoherentOnSite_of_moduleULift {A : _root_.SheafOfModules.{m} R}
    (h : _root_.SheafOfModules.IsCoherentOnSite ((moduleULift.{t} R).obj A)) :
    _root_.SheafOfModules.IsCoherentOnSite A :=
  isCoherentOnSite_of_sectionwiseAddEquiv (fun _ ↦ AddEquiv.ulift)
    (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) h

end DCAG.SheafOfModules

end
