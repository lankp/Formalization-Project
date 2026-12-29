/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/CoherentColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Small
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.LocallyNoetherian.Coherent
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjectColimit
public import SchemeTheory.CohomologyOfSchemes.ColimitsHigherDirect.HigherDirectImage
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import SchemeTheory.GroupoidSchemes.Pullback
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.AffineDegreeZero.Modules
public import SchemeTheory.GroupoidSchemes.FieldExtensionEvaluation
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.AffineBaseReduction
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.Descent.FlatBaseChangeComparison
public import SchemeTheory.MoreOnGroupoidSchemes.GroupoidInverse
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.CohomologyOfSchemes.RelativeCech.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Coskeletal
public import Mathlib.AlgebraicTopology.SimplicialSet.Coskeletal
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeLocality.GlobalSectionsAffineCase
public import Mathlib.AlgebraicGeometry.Scheme
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence2.AffineOpenHom
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Preliminaries.CohomologyOnSites.LocallyQuasiCompact.ZariskiSite
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Mathlib.Topology.Category.TopCat.Opens
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModules
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackGlobalPresentation
public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingImageAdjunction
public import Preliminaries.ModulesOnSites.LocallyRingedSites.MorphismsGeneral
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Topology.Sheaves.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.Functors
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
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Preliminaries.SitesAndSheaves.CoverLifting
public import SchemeTheory.Descent.AssociatedModule.GlobalGenerators
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentDenseSubsite
public import Preliminaries.ModulesOnSites.Sheaf.SiteEquivalenceTransport
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleEquiUniverseModel
public import SchemeTheory.Descent.RingUniverseLift
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentLocality
public import Preliminaries.Topology.Simplicial.SliceSite
public import SchemeTheory.Varieties.ClosedCoverGlue.Basic
public import Preliminaries.ModulesOnSites.Sheaf.PullbackEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingForget
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageComposition
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.Sites.Coverage
public import Preliminaries.SitesAndSheaves.Pretopology.SmallSubsite
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Preliminaries.SitesAndSheaves.MorphismOfSites
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismDefs
public import Mathlib.CategoryTheory.Bicategory.Modification.Lax
public import Mathlib.CategoryTheory.PUnit
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesCompIso
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sites.Cohomology.DerivedPushforward.PullbackAdjunction
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.Tactic.CategoryTheory.Slice
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposEquivalencePullback
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleRestriction
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite
public import Preliminaries.Topology.OpensMapFinal
public import Preliminaries.SitesAndSheaves.Simplicial.ZariskiSliceComponentModule
public import Preliminaries.SitesAndSheaves.SlicePost.Continuous
public import SchemeTheory.Descent.AssociatedModule.OpenRestriction
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSiteOfPresentation
public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
public import SchemeTheory.GroupoidSchemes.Stabilizer.OverPullbackLeft
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward

/-!
# Coherent approximation of a quasi-coherent module on a groupoid scheme

Let `(U, R, s, t, c)` be a groupoid scheme over `S` with `U` and `R` Noetherian and with `s`
and `t` flat, quasi-compact and quasi-separated, and let `(ℱ, β)` be a quasi-coherent module on
it.  Then `(ℱ, β)` is a filtered colimit of quasi-coherent modules on the groupoid scheme whose
underlying modules on `U` are coherent.

The construction is the one of the source.  On the Noetherian scheme `U` the module `ℱ` is the
filtered colimit of its coherent submodules `ℋ`, and for each of them the submodule
`ℱ_ℋ ⊆ ℱ` of sections whose image under `β ∘ t^*` lies in `t^* ℋ` is cut out as the fibre
product of the canonical morphism `u : ℱ ⟶ s_* t^* ℱ` with `s_* t^* ℋ ⟶ s_* t^* ℱ`.  Flatness
of `t` makes `t^* ℋ ⟶ t^* ℱ ≅ s^* ℱ` a monomorphism, so `ℱ_ℋ` is coherent by Tag 07TT; the
canonical isomorphism `α` of Tag 07TR restricts `β` to a descent morphism on `ℱ_ℋ`; and `s_*`
commutes with filtered colimits because `s` is quasi-compact and quasi-separated, so `ℱ` is the
colimit of the `ℱ_ℋ`.

## Main definitions

* `AlgebraicGeometry.GroupoidScheme.coinductionUnitHom` is the canonical morphism
  `u : ℱ ⟶ s_* t^* ℱ`, the unit of `s^* ⊣ s_*` followed by the direct image of `β⁻¹`.
* `AlgebraicGeometry.GroupoidScheme.approxObj` is the coherent approximation `ℱ_ℋ` attached to a
  submodule `ℋ ⊆ ℱ`, as a quasi-coherent module on the groupoid scheme.

## Main results

* `AlgebraicGeometry.GroupoidScheme.isCoherent_approxObj`: the coherent approximation is
  coherent.

## Implementation notes

The construction uses of the coinduced module `(s_* t^* 𝒢, α)` only the morphism `α` and its
naturality, together with the compatibility `β ≫ s^* u = t^* u ≫ α` of the canonical morphism
`u : ℱ ⟶ s_* t^* ℱ` with the descent morphisms.  The main theorem is therefore proved first with
that compatibility as a hypothesis, and the hypothesis is then discharged from Tag 0GNF, which
identifies `u` with the unit of the coinduction adjunction.  In particular neither the cocycle
condition nor the normalization along the identity section for `α` enters the argument, because
the descent morphism of `ℱ_ℋ` is obtained from `β` by restriction along a monomorphism, and both
conditions for a restricted descent morphism follow from those for `β`.

The diagram is indexed by the coherent submodules of `ℱ`, which form a category one universe
above the schemes; it is only essentially small, so colimits over it and their exactness are
transported from its small model.

## References

* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
* [Stacks Project, Tag 07TB](https://stacks.math.columbia.edu/tag/07TB)
* [Stacks Project, Tag 0GNF](https://stacks.math.columbia.edu/tag/0GNF)
* [Stacks Project, Tag 07TR](https://stacks.math.columbia.edu/tag/07TR)
* [Stacks Project, Tag 07TT](https://stacks.math.columbia.edu/tag/07TT)
* [Stacks Project, Tag 07TU](https://stacks.math.columbia.edu/tag/07TU)
* [Stacks Project, Tag 0GN6](https://stacks.math.columbia.edu/tag/0GN6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Groupoids
open DCAG.Groupoids.GroupoidScheme

universe v v₂ w w₂ u

namespace AlgebraicGeometry.GroupoidScheme

/-! ### Transport of coherence along an isomorphism -/

/-- Coherence of a module on a locally Noetherian scheme is invariant under isomorphism. -/
theorem isCoherent_of_iso {X : Scheme.{u}} [IsLocallyNoetherian X] {F H : X.Modules}
    (e : F ≅ H) (hF : F.IsCoherent) : H.IsCoherent := by
  refine ((DCAG.AlgebraicGeometry.CoherentTFAE.coherent_tfae X H).out 3 1).mp ?_
  exact (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso e
    (((DCAG.AlgebraicGeometry.CoherentTFAE.coherent_tfae X F).out 1 3).mp hF)

end AlgebraicGeometry.GroupoidScheme

end
