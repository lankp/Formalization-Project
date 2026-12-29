/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteDirectImageCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineHigherPushforwardVanishing
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentNoetherian
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Coherence
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleChart
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentQuasicoherence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Finite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleMorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardReduction
public import Preliminaries.ModulesOnSites.Topologies.CoherentKernelOnSite
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts

/-!
# The direct images of a coherent module along a finite morphism of algebraic spaces

Let `f : X ⟶ Y` be a finite morphism of algebraic spaces over a scheme `S` with `Y` locally
Noetherian, and let `F` be a coherent `𝒪_X`-module.  Stacks 07UH asserts that `R^p f_*F = 0`
for `p > 0` and that `f_*F` is coherent.  This file reduces each assertion to one named
hypothesis holding the case of an étale chart of `Y`, which is the step the source's proof
delegates to the case of schemes (Cohomology of Schemes, Lemma 01Y6).  Stacks 07UH itself, with
no hypothesis beyond the source's, is
`AlgebraicGeometry.Space.isZero_rightDerived_and_isCoherent_modulePushforward_of_isFinite` in
`StacksFrontier/AlgebraicGeometry/Spaces/FiniteDirectImageCoherentVanishing.lean`.

The coherence criterion that the direct image is measured against is proved here without any
hypothesis: on a locally Noetherian algebraic space a module is coherent exactly when it is
quasi-coherent and of finite type, which is Stacks 07UB (1) ⇔ (2).

## Main results

* `AlgebraicGeometry.Space.isCoherent_iff_isQuasicoherentOnSite_and_isFiniteType`: **Stacks
  07UB, conditions (1) and (2)** — a module on a locally Noetherian algebraic space is coherent
  if and only if it is quasi-coherent and of finite type.
* `AlgebraicGeometry.Space.isLocallyNoetherian_chart` and
  `AlgebraicGeometry.Space.hasEtaleLocalProperty_isLocallyNoetherian_chart`: **Stacks 03E8 at
  local Noetherianity** — every étale chart of a locally Noetherian algebraic space is locally
  Noetherian, as a scheme and as an algebraic space.

## Implementation notes

**The coherence criterion is unconditional.**  `AlgebraicGeometry.Space.CoherentNoetherian`
proves Stacks 07UB (1) ⇔ (2) over the hypothesis
`AlgebraicGeometry.Space.IsCartesianOnAffineCharts`, and records that the tree does not derive
it from quasi-coherence.  It does:
`AlgebraicGeometry.Space.isCartesianOnAffineCharts_of_isQuasicoherentOnSite` proves that a
quasi-coherent `𝒪_F`-module is cartesian on affine charts, and in the reverse direction of the
criterion quasi-coherence is a hypothesis, so the base change property is free there.  The
module universe is the universe `u` of the structure rings, which is where that input lives.

**The chart of the coherence assertion is the caller's.**  Local Noetherianity of an *arbitrary*
étale chart is Stacks 03E8, which needs the étale locality of the property; that is
`AlgebraicGeometry.isLocallyNoetherian_isLocal_etale`, so the chart over which coherence is
tested need not be the atlas that the hypothesis on `Y` supplies and may in particular be taken
affine, which is what discharging the chart case would want.

**What the two chart hypotheses are, and why they are the same mathematics.**  For the
vanishing assertion the hypothesis is
`AlgebraicGeometry.Space.ChartwiseIsZeroHigherDirectImage`: the higher direct images of the
chart base changes of `f` vanish.  For the coherence assertion it is `hchart`: coherence of the
localized direct image of Stacks 04CF at one étale chart of `Y` surjective on points.  Both are
the étale-site form of Stacks 01Y6, whose Zariski form is proved — the vanishing half as
`DCAG.AlgebraicGeometry.FiniteDirectImageCoherent.isZero_higherDirectImage_of_isFinite` and
the coherence half as
`DCAG.AlgebraicGeometry.FiniteDirectImageCoherent.isCoherent_pushforward_of_isFinite` — for
`AlgebraicGeometry.Scheme.Modules`, that is on the Zariski site.  Both hypotheses are now
discharged elsewhere: the vanishing one by
`AlgebraicGeometry.Space.chartwiseIsZeroHigherDirectImage_of_isAffineHom` for `F`
quasi-coherent and degree positive, and the coherence assertion is proved outright by
`AlgebraicGeometry.Space.isCoherent_modulePushforward_of_isFinite'` (through Stacks 04NZ and
Stacks 02O6), so neither declaration below carries the Stacks attribute.

**Neither assertion needs all of the source's hypotheses.**  The vanishing reduction uses
finiteness of `f` only through affineness, and uses neither local Noetherianity of `Y`, nor
coherence of `F`, nor `p > 0`; the degree runs over `ℕ` in the injective-resolution convention
of `CategoryTheory.Functor.rightDerived`, as in Stacks 071Z.  The coherence reduction consumes
no property of `F` at all.  Both statements are therefore more general than the clause they
carry, and the source's clause is the special case.

**The two local priority raises** are the ones
`CohomologyOfAlgebraicSpaces/Spaces/AffineHigherPushforwardVanishing.lean` documents: with the
module-universe-`max u v r w` instances of
`library/Preliminaries/CohomologyOnSites/Modules/CohomologyOfModules.lean` in the import
closure, search for `Abelian` and `EnoughInjectives` on the modules at module universe `u`
commits to them and then fails on the universe constraint.

## References

* [Stacks Project, Tag 07UH](https://stacks.math.columbia.edu/tag/07UH)
* [Stacks Project, Tag 07UB](https://stacks.math.columbia.edu/tag/07UB)
* [Stacks Project, Tag 01Y6](https://stacks.math.columbia.edu/tag/01Y6)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 073H](https://stacks.math.columbia.edu/tag/073H)
* [Stacks Project, Tag 04CF](https://stacks.math.columbia.edu/tag/04CF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 5000] CategoryTheory.IsGrothendieckAbelian.enoughInjectives

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The coherence criterion on a locally Noetherian algebraic space -/

variable (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- **Stacks 07UB, conditions (1) and (2).**  A module on a locally Noetherian algebraic space
is coherent if and only if it is quasi-coherent and of finite type.

The base change property of the sections over the affine charts, which the conditional form in
`AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentNoetherian` carries, is Descent,
Proposition
03DX (2) and follows from quasi-coherence, which is a hypothesis in the direction that needs
it. -/
@[stacks 07UB "conditions (1) and (2)"]
theorem isCoherent_iff_isQuasicoherentOnSite_and_isFiniteType
    [Fact (HasEtaleLocalProperty B S hS F (fun V : Scheme.{u} => IsLocallyNoetherian V))]
    (M : Modules.{u, u} B S hS F hF) :
    IsCoherent B S hS F hF M ↔
      (M.IsQuasicoherentOnSite ∧
        PresheafOfModules.IsFiniteType (smallEtaleRingedSite B S hS F hF).J M.val) := by
  refine ⟨fun h => ⟨h.toIsQuasicoherentOnSite, h.toIsCoherentOnSite.isFiniteType⟩, fun h => ?_⟩
  exact (isCoherent_iff_isQuasicoherent_and_isFiniteType_of_isCartesian_of_isLocallyNoetherian
    B S hS F hF M
    (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF M h.1)).2 h

/-! ### The higher direct images along a finite morphism -/

variable {X Y : AlgebraicSpaces B S hS}

/-! ### Local Noetherianity of an arbitrary étale chart -/

/-- **Stacks 03E8 at local Noetherianity.**  Every étale chart of a locally Noetherian
algebraic space has locally Noetherian underlying scheme.

Local Noetherianity is étale-local by `AlgebraicGeometry.isLocallyNoetherian_isLocal_etale`, so
`AlgebraicGeometry.Space.exists_atlas_iff_forall_etale` upgrades the atlas condition of
Stacks 03E6 to a statement about every étale chart. -/
theorem isLocallyNoetherian_chart
    (hY : HasEtaleLocalProperty B S hS Y.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (V : SmallEtale B S hS Y.1) :
    IsLocallyNoetherian
      ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj V)) :=
  (exists_atlas_iff_forall_etale B S hS Y.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T)
    Y.2).1 hY V.1.left V.1.hom V.2

end AlgebraicGeometry.Space

end
