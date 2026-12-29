/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmoothAtInfinitesimalLifting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Artinian.Ring
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothLocalAtSource
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Preliminaries.SetTheory.Cutoff
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.RingTheory.Localization.Away.Basic
public import SchemeTheory.MoreOnMorphisms.Smooth.LiftTorsor
public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Preliminaries.MoreOnAlgebra.FinitePresentation.Transport
public import SchemeTheory.MoreOnMorphisms.Smooth.CotangentQuasicoherent
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentSheafQuasicoherent
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.Basic
public import Preliminaries.CommutativeAlgebra.CechAcyclicity
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.Unramified.Basic
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.AlgebraicGeometry.Restrict
public import SchemeTheory.MorphismsOfSchemes.Differentials.EtaleDescent
public import SchemeTheory.MorphismsOfSchemes.Etale.Basic
public import SchemeTheory.MorphismsOfSchemes.Unramified.Defs
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Abel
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
public import Mathlib.RingTheory.RingHom.Etale
public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import Mathlib.RingTheory.Kaehler.Basic
public import Preliminaries.SetTheory.Monomorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.CategoryTheory.MorphismProperty.Local
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import Preliminaries.Categories.Pullback
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RepresentableAtlasTest
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteProperties
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.MorphismProperty
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.Quotient
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Basic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Defs
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import Preliminaries.CommutativeAlgebra.Smooth.Syntomic
public import Preliminaries.CommutativeAlgebra.Syntomic.Morphisms
public import Preliminaries.CommutativeAlgebra.Etale.Lifting
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Extension.Presentation.Core
public import Preliminaries.CommutativeAlgebra.Syntomic.RelativeGlobalCompleteIntersection
public import SchemeTheory.MoreOnMorphisms.ThickeningMorphism.Stability
public import Preliminaries.SetTheory.FiniteType
public import SchemeTheory.TopologiesOnSchemes.ExtendingFunctorsSheaf.OpenSubobjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleChart
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.Bootstrap.Spaces.EtaleSheafSpaceCoverCriterion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import SchemeTheory.Descent.SmoothFpqcLocalAtTarget
public import Preliminaries.SetTheory.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartLocality
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import Mathlib.CategoryTheory.Subfunctor.Image
public import SchemeTheory.Descent.MorphismProperty.LocalFiniteness
public import SchemeTheory.MorphismsOfSchemes.Smooth.LocusBaseChange
public import SchemeTheory.MorphismsOfSchemes.SmoothMorphisms.Basic
public import SchemeTheory.MorphismsOfSchemes.Smooth.AtPoint
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Extension.Presentation.Submersive
public import Mathlib.RingTheory.RingHom.Flat
public import SchemeTheory.MorphismsOfSchemes.Differentials.Relative
public import SchemeTheory.MorphismsOfSchemes.Smooth.Defs
public import Preliminaries.Topology.Dimension.Krull
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPointOpen
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Groupoids.More.FinitePart.Smallness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsPullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Syntomic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Stalk

/-!
# Smoothness at a point of an algebraic space by infinitesimal lifting

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` which is locally of finite
type, with `Y` locally Noetherian, and let `x` be a point of `X`. Then `f` is smooth at `x`
exactly when every solid square

  `Spec B ⟶ X`, `Spec B' ⟶ Y`, over a surjection `B' ⟶ B` of local rings with square-zero
  kernel whose upper map sends the closed point of `Spec B` to `x`,

admits a dotted arrow `Spec B' ⟶ X`, and exactly when the same holds for the small extensions
of Stacks 02HS.

## Main results

* The equivalence of the three conditions, **Stacks 0APN**, is
  `AlgebraicGeometry.Space.tfae_isSmoothAt_liftsAt` in
  `StacksFrontier.AlgebraicGeometry.Spaces.SmoothAtLiftingCriterion`.

## Implementation notes

The spectra of the two test rings are presented as objects of the big fppf site together with
isomorphisms of their underlying schemes with those spectra, since the site contains only
schemes below its cutoff; a lifting problem is then a pair of sections of `X` and `Y` over
those objects. "The closed point goes to `x`" is recorded by a field-valued representative of a
point of the source test object whose underlying scheme point is the closed point, mapping to
`x` under `AlgebraicGeometry.Space.pointsMap`. Local Noetherianness of the target is the
étale-local scheme property of Stacks 03E6, `AlgebraicGeometry.Space.HasEtaleLocalProperty`.

Two of the three implications are unconditional. From the small-extension condition, a pointed
étale chart `h : U ⟶ V` at `x` whose target chart is Noetherian receives every lifting problem
for `h` along a residually trivial small extension: the problem is pushed into `X` along the
chart, solved there, and pulled back to `U` because the chart is formally étale (Stacks 0616 by
way of Tag 04AL), the pullback being compatible with the chart of `Y` because that chart is
formally étale too. Stacks 02HX then makes `h` smooth at the chart point, which is smoothness
of `f` at `x` by Stacks 04NC. The test spectra arising this way do lie in the site: the rings
are Artinian local with residue field the residue field of `U` at the chart point, so their
cardinality is bounded by `DCAG.Scheme.size_Spec_lt_of_mk_le_max`.

The implication from smoothness at `x` is where Stacks 04AM enters, through the formal
smoothness of a smooth morphism. Only one half of Tag 04AM is in this library,
`AlgebraicGeometry.Space.isSmooth_of_isLocallyOfFinitePresentation_of_formallySmooth`; its
step (II) is reduced here to the single statement
`AlgebraicGeometry.Space.FormallySmoothEtaleDescent`, the smooth analogue of
`AlgebraicGeometry.Space.formallyEtale_of_comp`. That reduction is all of
`AlgebraicGeometry.Space.formallySmooth_of_isSmooth`: on a surjective étale chart the induced
morphism of schemes is smooth, hence formally smooth by
`DCAG.Smooth.formallySmoothScheme_of_smooth`, hence the chart of `X` composed with `f` is
formally smooth, the chart of `Y` being formally étale; only the descent along the chart
remains. The descent itself is not proved. Lifts over an affine étale neighbourhood of a point
are `AlgebraicGeometry.Space.exists_etale_affine_local_lift`, so what is missing is only the
glueing, and unlike the formally étale case there is no uniqueness to glue with: the Stacks
Project trivializes the pseudo-torsor of local lifts instead, and the action of
`AlgebraicGeometry.Space.liftActionSheaf` on `AlgebraicGeometry.Space.liftsSubfunctor` which
would make it one is not constructed in this library.

## References

* [Stacks Project, Tag 02HS](https://stacks.math.columbia.edu/tag/02HS)
* [Stacks Project, Tag 02HX](https://stacks.math.columbia.edu/tag/02HX)
* [Stacks Project, Tag 03E6](https://stacks.math.columbia.edu/tag/03E6)
* [Stacks Project, Tag 04AL](https://stacks.math.columbia.edu/tag/04AL)
* [Stacks Project, Tag 04AM](https://stacks.math.columbia.edu/tag/04AM)
* [Stacks Project, Tag 04NC](https://stacks.math.columbia.edu/tag/04NC)
* [Stacks Project, Tag 0616](https://stacks.math.columbia.edu/tag/0616)
* [Stacks Project, Tag 0APN](https://stacks.math.columbia.edu/tag/0APN)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-! ### Spectra of Artinian local rings in the site -/

/-- A module of finite length over a local ring has cardinality at most the maximum of `ℵ₀`
and the cardinality of the residue field. -/
private theorem cardinalMk_le_max_residueField_of_isFiniteLength
    {R M : Type u} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
    (h : IsFiniteLength R M) :
    Cardinal.mk M ≤ max Cardinal.aleph0 (Cardinal.mk (IsLocalRing.ResidueField R)) := by
  let c : Cardinal := max Cardinal.aleph0 (Cardinal.mk (IsLocalRing.ResidueField R))
  induction h with
  | @of_subsingleton M _ _ hsub =>
      let : Subsingleton M := hsub
      have hinj : Function.Injective (fun _ : M => (ULift.up PUnit.unit : ULift.{u} PUnit)) :=
        fun _ _ _ => Subsingleton.elim _ _
      exact (Cardinal.mk_le_of_injective hinj).trans (by
        change Cardinal.mk (ULift.{u} PUnit) ≤ c
        exact le_trans (by simp) (le_max_left _ _))
  | @of_simple_quotient M _ _ N hsimple hN ih =>
      have hfactor : Cardinal.mk (M ⧸ N) ≤ c := by
        obtain ⟨I, hI, ⟨e⟩⟩ :=
          isSimpleModule_iff_quot_maximal.mp
            (show IsSimpleModule R (M ⧸ N) from inferInstance)
        have hIeq : I = IsLocalRing.maximalIdeal R :=
          (IsLocalRing.isMaximal_iff (R := R)).mp hI
        rw [hIeq] at e
        calc
          Cardinal.mk (M ⧸ N) = Cardinal.mk (R ⧸ IsLocalRing.maximalIdeal R) :=
            Cardinal.mk_congr e.toEquiv
          _ = Cardinal.mk (IsLocalRing.ResidueField R) := rfl
          _ ≤ c := le_max_right _ _
      have hNcard : Cardinal.mk N ≤ c := by simpa [c] using ih
      let rep : M ⧸ N → M := fun q => Classical.choose (Submodule.Quotient.mk_surjective N q)
      have hrep (q : M ⧸ N) : Submodule.Quotient.mk (rep q) = q :=
        Classical.choose_spec (Submodule.Quotient.mk_surjective N q)
      let g : (M ⧸ N) × N → M := fun z => rep z.1 + z.2
      have hg : Function.Surjective g := by
        intro m
        let q : M ⧸ N := Submodule.Quotient.mk m
        have hmN : m - rep q ∈ N := by
          apply (Submodule.Quotient.eq N).mp
          simpa [q] using (hrep q).symm
        refine ⟨(q, ⟨m - rep q, hmN⟩), ?_⟩
        simp [g]
      have hprod : Cardinal.mk ((M ⧸ N) × N) ≤ c := by
        calc
          Cardinal.mk ((M ⧸ N) × N) = Cardinal.mk (M ⧸ N) * Cardinal.mk N :=
            (by simpa only [Cardinal.lift_id] using Cardinal.mk_prod (M ⧸ N) N)
          _ ≤ max (max (Cardinal.mk (M ⧸ N)) (Cardinal.mk N)) Cardinal.aleph0 :=
            Cardinal.mul_le_max _ _
          _ ≤ c := by
            apply max_le
            · exact max_le hfactor hNcard
            · exact le_max_left _ _
      exact (Cardinal.mk_le_of_surjective hg).trans hprod

end AlgebraicGeometry.Space

end
