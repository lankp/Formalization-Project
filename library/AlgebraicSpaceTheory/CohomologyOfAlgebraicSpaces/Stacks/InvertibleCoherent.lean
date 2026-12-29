/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/InvertibleCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandNoSliceSheafify
public import Preliminaries.ModulesOnSites.Stacks.CoherentLocallyNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.EssentiallySmallSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Preliminaries.Categories.FibredOneMorphism
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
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
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Preliminaries.Categories.FiberedInGroupoids
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.Stacks.Sites.Stack.InheritedSite
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothMorphismProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.SpacesEtaleSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FibreProduct
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import Preliminaries.Categories.FiberedCategory.SliceAsElements
public import Preliminaries.Categories.FiberedInGroupoids.Representability.EquivalenceOverComp
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrict
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibre
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SectionFibre
public import Preliminaries.Categories.FiberedInGroupoids.DiscretePresheaf
public import Preliminaries.Categories.FiberedInGroupoids.OfPresheaf
public import Preliminaries.Stacks.FiberedCategory.Inertia
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseRestriction
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
public import Preliminaries.Categories.FiberedCategory.Strictification
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartFppfDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothFlat
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposLowerShriekUnit
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackLowerShriek
public import Preliminaries.SitesAndSheaves.Continuous
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Mathlib.CategoryTheory.Sites.Equivalence
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FlatFpqcLocality
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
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
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineRefinement
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Etale.Precoverage
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Stacks.TwoFibreProductAlgebraicStack
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.SubcategoryRingedTopos
public import Preliminaries.Categories.FiberedCategory.FibreProducts
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.Coverage
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothFpqcLocalAtTarget
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothSourceLocalityTransfer
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.AlgebraicSpaces.Stacks.PresheafRepresentability
public import Preliminaries.ModulesOnSites.RingedSite
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeRetract

/-!
# Invertible modules on a locally Noetherian algebraic stack are coherent (Stacks 0GR7)

Let `𝒳` be a locally Noetherian algebraic stack and let `M` be an invertible `𝒪_𝒳`-module
(`DCAG.SheafOfModules.IsInvertible`, Stacks 01CS): tensoring by `M` is an equivalence of the
category of `𝒪_𝒳`-modules on the big fppf site of `𝒳`.  Then `M` is coherent.

Coherence is read, as in `Preliminaries.ModulesOnSites.Stacks.CoherentLocallyNoetherian`, as
Stacks 0GR5(2): finite presentation on the fppf site of `𝒳` in the sense of Stacks 03DL(7).

## Main results

* `SheafOfModules.hasFiniteGlobalPresentation_of_isSplitMono_cofan` and
  `SheafOfModules.hasFiniteGlobalPresentation_of_isSplitMono_pi`: a split direct summand of a
  finite free sheaf of modules has a finite global presentation, the second for a finite product
  of copies of the structure sheaf.
* `SheafOfModules.isFinitePresentationOnSite_of_cover_isSplitMono_pi`: a sheaf of modules which
  on a covering of every object is a split direct summand of a finite product of copies of the
  structure sheaf is of finite presentation on the site.
* `DCAG.SheafOfModules.isFinitePresentationOnSite_of_isInvertible`: an invertible sheaf of
  modules on a site with sheafification is of finite presentation on that site.

## Implementation notes

Finite presentation on the site is the predicate of
`Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite`, not Mathlib's
`SheafOfModules.IsFinitePresentation`: there is no implication from the latter back to the
former, so the presentation is built directly.

The fppf site of an algebraic stack has its objects one universe above its schemes; the
sheafification instances it needs at the universe of the structure sheaf come from its essential
smallness, `AlgebraicGeometry.Stack.essentiallySmall_obj_algebraicStack`.

## References

* [Stacks Project, Tag 0GR7](https://stacks.math.columbia.edu/tag/0GR7)
* [Stacks Project, Tag 0GR5](https://stacks.math.columbia.edu/tag/0GR5)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 0B8N](https://stacks.math.columbia.edu/tag/0B8N)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w t

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- **A split direct summand of a finite free sheaf of modules has a finite global
presentation**, with as many relations as generators. -/
theorem hasFiniteGlobalPresentation_of_isSplitMono_cofan {n : ℕ} {M N : SheafOfModules.{w} R}
    (ι : ∀ _ : Fin n, SheafOfModules.unit R ⟶ N) (hN : IsColimit (Cofan.mk N ι))
    (s : M ⟶ N) (r : N ⟶ M) (hsr : s ≫ r = 𝟙 M) :
    M.HasFiniteGlobalPresentation := by
  let L : SheafOfModules.{w} R ⥤ SheafOfModules.{max u v w} R :=
    SheafOfModules.uliftForPresentationFunctor.{u, v, w, w, max u v w} (R := R)
  have hpb : PreservesBiproduct (fun _ : Fin n => SheafOfModules.unit R) L :=
    preservesBiproduct_of_preservesProduct L
  have hpc : PreservesColimit
      (Discrete.functor (fun _ : Fin n => SheafOfModules.unit R)) L :=
    preservesCoproduct_of_preservesBiproduct L
  have hcol : IsColimit (Cofan.mk (L.obj N) (fun i => L.map (ι i))) :=
    Cofan.isColimitMapCoconeEquiv _ _ (Cofan.mk N ι) (isColimitOfPreserves _ hN)
  have h : Retract (L.obj M) (L.obj N) :=
    ⟨L.map s, L.map r, by rw [← L.map_comp, hsr, L.map_id]⟩
  have hzero : (𝟙 (L.obj N) - h.r ≫ h.i) ≫ h.r = 0 := by simp [h.retract]
  exact ⟨n, n, L.obj N, L.obj N, fun i => L.map (ι i), fun i => L.map (ι i), ⟨hcol⟩, ⟨hcol⟩,
    𝟙 (L.obj N) - h.r ≫ h.i, h.r, hzero, ⟨h.isColimitCokernelCofork⟩⟩

/-- **A split subobject of a finite product of copies of the structure sheaf has a finite global
presentation.** -/
theorem hasFiniteGlobalPresentation_of_isSplitMono_pi
    [HasFiniteProducts (SheafOfModules.{w} R)] {M : SheafOfModules.{w} R} {n : ℕ}
    (s : M ⟶ ∏ᶜ (fun _ : Fin n => SheafOfModules.unit R)) (hs : IsSplitMono s) :
    M.HasFiniteGlobalPresentation := by
  have hbp : HasFiniteBiproducts (SheafOfModules.{w} R) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  let e : (∏ᶜ fun _ : Fin n => SheafOfModules.unit R) ≅
      (∐ fun _ : Fin n => SheafOfModules.unit R) :=
    (biproduct.isoProduct _).symm ≪≫ biproduct.isoCoproduct _
  refine hasFiniteGlobalPresentation_of_isSplitMono_cofan
    (Sigma.ι (fun _ : Fin n => SheafOfModules.unit R))
    (coproductIsCoproduct (fun _ : Fin n => SheafOfModules.unit R))
    (s ≫ e.hom) (e.inv ≫ retraction s) ?_
  rw [Category.assoc, ← Category.assoc e.hom, e.hom_inv_id, Category.id_comp]
  exact IsSplitMono.id s

/-- **A sheaf of modules which on a covering of every object is a split direct summand of a
finite product of copies of the structure sheaf is of finite presentation on the site**, in the
sense of Stacks 03DL(7). -/
theorem isFinitePresentationOnSite_of_cover_isSplitMono_pi
    [∀ V : C, HasFiniteProducts (SheafOfModules.{w} (R.over V))] (M : SheafOfModules.{w} R)
    (h : ∀ U : C, ∃ (I : Type (max u v)) (V : I → C) (f : ∀ i, V i ⟶ U),
      Sieve.ofArrows V f ∈ J U ∧
        ∀ i : I, ∃ n : ℕ,
          ∃ s : M.over (V i) ⟶ ∏ᶜ (fun _ : Fin n => SheafOfModules.unit (R.over (V i))),
            IsSplitMono s) :
    M.IsFinitePresentationOnSite where
  locally_hasFiniteGlobalPresentation U := by
    obtain ⟨I, V, f, hcov, hsplit⟩ := h U
    refine ⟨I, V, f, hcov, fun i => ?_⟩
    obtain ⟨n, s, hs⟩ := hsplit i
    exact hasFiniteGlobalPresentation_of_isSplitMono_pi s hs

end SheafOfModules

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {O : Cᵒᵖ ⥤ CommRingCat.{w}}

/-- **An invertible sheaf of modules on a site with sheafification is of finite presentation on
that site**, in the sense of Stacks 03DL(7). -/
theorem isFinitePresentationOnSite_of_isInvertible
    (hO : Presheaf.IsSheaf J (TensorSheafification.structureRingPresheaf O))
    (L : _root_.SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    (hL : IsInvertible O hO L) :
    L.IsFinitePresentationOnSite := by
  have := hL
  exact _root_.SheafOfModules.isFinitePresentationOnSite_of_cover_isSplitMono_pi L fun U =>
    exists_cover_isDirectSummand_finiteFree hO L U

end DCAG.SheafOfModules

end
