/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/WeaklyAssociatedInjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardExactSequence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportGeometricStalkCriterion
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedMinimalSupport
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ShortExactQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.GeometricPoints
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import Preliminaries.MoreOnAlgebra.ExtendScalars.IndependentUniverses
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociated
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedVanishing
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Divisors.MorphismWeaklyAssociated.SpaceEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FibreProduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothLocalAtSource
public import SchemeTheory.Descent.SmoothFpqcLocalAtTarget
public import Preliminaries.SetTheory.Affine
public import SchemeTheory.MoreOnMorphisms.Smooth.LiftTorsor
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartLocality
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricPointEtaleLift
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import SchemeTheory.MorphismsOfSchemes.Descent.EtaleLocal.FiniteTypeLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import SchemeTheory.EtaleCohomology.StalkEquivalence.FieldFiber
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.BaseChange
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBounded
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedBaseChange
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Quot.CurvesPlusStrictlyFull
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfae
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FlatFieldCover
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleMorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackQuasicoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportChartZariski
public import Mathlib.Data.List.TFAE
public import Preliminaries.CommutativeAlgebra.Category.CommAlgCat.FilteredColimits
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.EtalePullback
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselizationColimit
public import Preliminaries.CommutativeAlgebra.Etale.FilteredColimit.Basic
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjective
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.Annihilator.FlatBaseChange
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociatedFieldExtension
public import SchemeTheory.Divisors.Flatness.WeaklyAssociated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricStalkBaseChange
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.RingHom.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartStalkTensorIsomorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartZariskiStalkOrdinary
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatEtaleLocalRing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.FlatBaseChange
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatTensorProduct

/-!
# Injectivity of a map of modules detected at the weakly associated points

Let `X` be an algebraic space over a scheme `S` of a big fppf site and let `φ : F → G` be a map
of quasi-coherent `𝒪_X`-modules.  Stacks 0CUR asserts that `φ` is injective as soon as every
point `x` of `X` satisfies at least one of the two conditions

1. the induced map `F_x̄ → G_x̄` on the stalk at a geometric point above `x` is injective, or
2. `x` is not a weakly associated point of `F`.

The argument of the source is followed.  The weakly associated points of `Ker(φ)` are empty,
and a quasi-coherent module with no weakly associated point vanishes.  The first half is proved
here: at a point satisfying (1) the geometric stalk of `Ker(φ)` at the given geometric point
vanishes, so the point does not even lie in the support of `Ker(φ)` (Stacks 07TZ, for the
quasi-coherent module `Ker(φ)`), which contains the weakly associated points by Stacks 0CTY; at a
point satisfying (2) it is enough that `Ker(φ)` is a subsheaf of `F`, which is Stacks 0CTZ.
Quasi-coherence of `Ker(φ)` is the kernel clause of Stacks 03M1(3),
`AlgebraicGeometry.Space.isQuasicoherentOnSite_kernel_of_quasicoherent`.  The second half itself
is the substantive direction of Stacks 0CU0,
`AlgebraicGeometry.Space.isZero_of_weaklyAssociatedPoints_eq_empty`.

Condition (1) speaks of the map `F_x̄ → G_x̄`, the functoriality of the stalk in the module.  It
is constructed below, on the underlying additive groups, both for the stalk at a point of an
arbitrary site and for the geometric stalk of a module on an algebraic space.

## Main definitions

* `DCAG.liftedSectionMap` is a morphism of sheaves of modules read on the underlying
  presheaves of abelian groups, with the sections raised to the universe of the stalk.
* `DCAG.moduleStalkLargeAddMap` is the map of stalks at a point of a site induced by a
  morphism of sheaves of modules, on the underlying additive groups.
* `AlgebraicGeometry.Space.geometricModuleStalkMap` is the map `F_x̄ → G_x̄` of geometric stalks
  induced by a morphism of `𝒪_X`-modules, on the underlying additive groups.

## Main results

* `DCAG.moduleStalkLargeAddMap_germ` and
  `AlgebraicGeometry.Space.geometricModuleStalkMap_germ`: the induced map sends the germ of a
  section to the germ of its image.  This characterises it, germs being jointly surjective.

## Implementation notes

The vanishing step uses the direction `WeakAss(K) = ∅ → K = 0` of Stacks 0CU0 for the
quasi-coherent module `K = Ker(φ)`.  The support analogue,
`AlgebraicGeometry.Space.isZero_of_supportOfSheaf_eq_empty`, would not do: a point satisfying
condition (2) is removed from `WeakAss(Ker(φ))` but not from the support of `Ker(φ)`.

Quasi-coherence of `F` and of `G` is assumed, as in the source, and quasi-coherence of `Ker(φ)`,
which the argument needs, is *not* assumed: it is the kernel clause of Stacks 03M1(3) at
this module universe, `AlgebraicGeometry.Space.isQuasicoherentOnSite_kernel_of_quasicoherent` in
`AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardExactSequence`.
Quasi-coherence is
`SheafOfModules.IsQuasicoherentOnSite`, the universe-flexible form of Stacks 03DL(6).  It is used
twice: in Stacks 07TZ, which lets the single geometric point of condition (1) detect the support of
`Ker(φ)`, and in the vanishing step.  Stacks 0CTZ, which gives `WeakAss(Ker(φ)) ⊆ WeakAss(F)`,
holds for an arbitrary `𝒪_X`-module.

The module universe of the main theorem is the universe `u` of the schemes.  That is not a
choice: the kernel of `φ` and the short exact sequence `0 → Ker(φ) → F → F/Ker(φ) → 0` need the
abelian structure of `AlgebraicGeometry.Space.Modules`, which is available only there, as
`AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ShortExactQuasicoherent` records.  The
three
stalk-functoriality declarations are stated at a free module universe.

That abelian structure is supplied to the main theorem as a local instance,
`AlgebraicGeometry.Space.smallEtaleModulesAbelian`, rather than left to instance search.  The
search is unusable in a file importing
`StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentKernelsAndCokernels`, which 03M1(3) brings in:
the two sheafification instances it declares for every universe of module sections containing the
objects of the site have a universe parameter occurring only inside a `max`, so matching them
against a goal at the universe of the schemes leaves an unsolvable universe constraint postponed
rather than failing, and the postponed constraint is reported as an error.  The local instance is
the very term the search returns when those two are absent, so it changes nothing.

Condition (1) asks, as the source does, for *one* geometric point `x̄` above `x` at which
`F_x̄ → G_x̄` is injective.  For the quasi-coherent module `Ker(φ)` the stalk at that single
geometric point decides whether `x` lies in the support, by Stacks 07TZ,
`AlgebraicGeometry.Space.mem_supportOfSheaf_iff_nontrivial_geometricModuleStalk_of_liesOver`.

The induced map of stalks is recorded only on the underlying additive groups.  It is the map of
`𝒪_{X, x̄}`-modules of the source, but injectivity — the only thing asked of it — does not see
the scalars, and the semilinearity bookkeeping of
`AlgebraicGeometry.Space.geometricModuleStalkAddEquiv` is not needed for it.

## References

* [Stacks Project, Lemma 71.2.11 (Tag 0CUR)](https://stacks.math.columbia.edu/tag/0CUR)
* [Stacks Project, Tag 0CU0](https://stacks.math.columbia.edu/tag/0CU0)
* [Stacks Project, Tag 0CTY](https://stacks.math.columbia.edu/tag/0CTY)
* [Stacks Project, Tag 0CTZ](https://stacks.math.columbia.edu/tag/0CTZ)
* [Stacks Project, Tag 04KA](https://stacks.math.columbia.edu/tag/04KA)
* [Stacks Project, Tag 07TZ](https://stacks.math.columbia.edu/tag/07TZ)
* [Stacks Project, Tag 05VQ](https://stacks.math.columbia.edu/tag/05VQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u m v w t

attribute [local instance] FinallySmall.preservesColimitsOfShape_of_isFiltered

namespace DCAG

variable {C : Type t} [Category.{v} C] [LocallySmall.{w} C]
  {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  (p : J.Point.{w}) (O : Sheaf J CommRingCat.{w})

/-! ### The map of stalks at a point of a site -/

/-- A morphism of sheaves of modules over the ring sheaf of `O`, read on the underlying
presheaves of abelian groups with their sections raised to the universe in which the stalk
`DCAG.moduleStalkLarge` is formed. -/
noncomputable def liftedSectionMap {F₁ F₂ : SheafOfModules.{m} (commRingSheafToRingSheaf O)}
    (α : F₁ ⟶ F₂) : liftedSectionPresheaf.{m} O F₁ ⟶ liftedSectionPresheaf.{m} O F₂ :=
  Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map α.val) AddCommGrpCat.uliftFunctor.{w}

/-- The map of stalks at a point `p` of a site induced by a morphism of sheaves of modules, on
the underlying additive groups.

The stalk is a colimit of the lifted sections over a small final model of the neighbourhoods of
`p`; the induced map is the one between the colimits over all neighbourhoods, carried to the
final model along `DCAG.moduleStalkLargeFinalIso` on both sides. -/
noncomputable def moduleStalkLargeAddMap
    {F₁ F₂ : SheafOfModules.{m} (commRingSheafToRingSheaf O)} (α : F₁ ⟶ F₂) :
    moduleStalkLarge.{m} p O F₁ →+ moduleStalkLarge.{m} p O F₂ :=
  (moduleStalkLargeFinalIso.{m} p O F₂).inv.hom.comp
    ((p.presheafFiber.map (liftedSectionMap.{m} O α)).hom.comp
      (moduleStalkLargeFinalIso.{m} p O F₁).hom.hom)

/-- The induced map of stalks sends the germ of a section to the germ of its image.  Germs being
jointly surjective, this determines the map. -/
theorem moduleStalkLargeAddMap_germ
    {F₁ F₂ : SheafOfModules.{m} (commRingSheafToRingSheaf O)} (α : F₁ ⟶ F₂)
    (U : C) (x : p.fiber.obj U) (s : F₁.val.obj (op U)) :
    moduleStalkLargeAddMap.{m} p O α (moduleStalkLargeGerm p O F₁ U x s) =
      moduleStalkLargeGerm p O F₂ U x ((α.val.app (op U)).hom s) := by
  refine Eq.trans (congrArg (fun z => (moduleStalkLargeFinalIso.{m} p O F₂).inv
      (p.presheafFiber.map (liftedSectionMap.{m} O α) z))
    (Iso.inv_hom_id_apply (moduleStalkLargeFinalIso.{m} p O F₁)
      (p.toPresheafFiber U x (liftedSectionPresheaf.{m} O F₁) (ULift.up s)))) ?_
  exact congrArg (fun z => (moduleStalkLargeFinalIso.{m} p O F₂).inv z)
    (p.toPresheafFiber_naturality_apply (liftedSectionMap.{m} O α) U x (ULift.up s))

end DCAG

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : AlgebraicSpaces B S hS)

/-! ### The map of geometric stalks induced by a map of modules -/

variable (x : GeometricPoint B S hS X.1)

/-- The map `F_x̄ → G_x̄` of geometric stalks induced by a morphism `φ : F ⟶ G` of
`𝒪_X`-modules, on the underlying additive groups: the map of stalks at the point of the small
étale site determined by `x̄`, read through the extension of scalars
`AlgebraicGeometry.Space.geometricModuleStalkAddEquiv` which defines the geometric stalk. -/
noncomputable def geometricModuleStalkMap {F G : Modules.{u, m} B S hS X.1 X.2} (φ : F ⟶ G) :
    geometricModuleStalk B S hS X x F →+ geometricModuleStalk B S hS X x G :=
  (geometricModuleStalkAddEquiv B S hS X x G).toAddMonoidHom.comp
    ((DCAG.moduleStalkLargeAddMap (etaleSitePoint B S hS X.1 x X.2)
        (smallEtaleRingedTopos B S hS X).O φ).comp
      (geometricModuleStalkAddEquiv B S hS X x F).symm.toAddMonoidHom)

/-- The induced map of geometric stalks sends the germ of a section over a small étale
neighbourhood to the germ of its image.  Germs being jointly surjective, this determines the
map. -/
theorem geometricModuleStalkMap_germ {F G : Modules.{u, m} B S hS X.1 X.2} (φ : F ⟶ G)
    (N : SmallEtaleNeighborhood x) (s : F.val.obj (op N.chart)) :
    geometricModuleStalkMap B S hS X x φ (geometricModuleStalkGerm B S hS X x F N s) =
      geometricModuleStalkGerm B S hS X x G N ((φ.val.app (op N.chart)).hom s) := by
  exact congrArg (geometricModuleStalkAddEquiv B S hS X x G)
    ((congrArg _ ((geometricModuleStalkAddEquiv B S hS X x F).symm_apply_apply _)).trans
      (DCAG.moduleStalkLargeAddMap_germ (etaleSitePoint B S hS X.1 x X.2)
        (smallEtaleRingedTopos B S hS X).O φ N.chart ⟨N.point, N.point_comp⟩ s))

/-! ### Stacks 0CUR -/

/-- The abelian structure of the `𝒪_X`-modules with sections in the universe of the schemes,
written out instead of being found by instance search.

It is the term instance search returns, namely `SheafOfModules.instAbelian` fed the two
sheafification instances of
`AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian`, so nothing is
changed by using it; see the implementation notes for why the search itself is not used. -/
@[instance_reducible] public noncomputable def smallEtaleModulesAbelian :
    Abelian (Modules.{u, u} B S hS X.1 X.2) :=
  @SheafOfModules.instAbelian _ _ _ _ (smallEtaleRingedSite_hasSheafify B S hS X.1 X.2)
    (smallEtaleRingedSite_wEqualsLocallyBijective B S hS X.1 X.2)

end AlgebraicGeometry.Space

end
