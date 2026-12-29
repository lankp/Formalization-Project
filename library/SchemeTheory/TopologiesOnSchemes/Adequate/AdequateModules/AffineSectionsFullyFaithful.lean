/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Adequate/AdequateModules/AffineSectionsFullyFaithful.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Preliminaries.ModulesOnSites.Sheaf.DenseSubsiteModules
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Category.CommAlgCat.CoconeOfRingCocone
public import Mathlib.Algebra.Algebra.Subalgebra.Directed
public import Mathlib.Algebra.Category.AlgCat.Basic
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import Preliminaries.CommutativeAlgebra.Category.CommAlgCat.FilteredColimits
public import Preliminaries.CommutativeAlgebra.Module.FinitePresentation.Factorization
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjective
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Decomposition
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Preadditive.Basic
public import SchemeTheory.TopologiesOnSchemes.BigSites.StandardCoveringSieves
public import Preliminaries.CommutativeAlgebra.SymmetricPower.Presentation
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Sites.Over
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Defs
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.EtaleCohomology.Topologies.StandardCoverings
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSiteOver
public import SchemeTheory.TopologiesOnSchemes.Syntomic.BigSiteOver
public import SchemeTheory.TopologiesOnSchemes.Zariski.BigSite
public import SchemeTheory.TopologiesOnSchemes.ZariskiTopology.Sites
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import Mathlib.AlgebraicGeometry.Sites.Pretopology
public import SchemeTheory.MorphismsOfSchemes.Syntomic.BaseChange
public import SchemeTheory.TopologiesOnSchemes.ExtendingFunctorsSheaf.OpenSubobjects
public import SchemeTheory.EtaleCohomology.Topologies.StandardRefinement
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import SchemeTheory.MorphismsOfSchemes.FiniteTypeClosedInFinitePresentation.Basic
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import SchemeTheory.TopologiesOnSchemes.Vtopology.CoveringExistence
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.AffineScheme
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.Unramified.LocalStructure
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
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Topology.Dimension.CounterexampleCodimension
public import SchemeTheory.MorphismsOfSchemes.Smooth.Defs
public import SchemeTheory.TopologiesOnSchemes.Syntomic.StandardRefinement
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import SchemeTheory.EtaleCohomology.Descent.Module.AmitsurAcyclic
public import Mathlib.Algebra.Category.CommAlgCat.Monoidal
public import Mathlib.AlgebraicGeometry.Sites.MorphismProperty
public import Mathlib.CategoryTheory.Sites.Coherent.RegularSheaves
public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.Coverage
public import Mathlib.CategoryTheory.Sites.Hypercover.SheafOfTypes
public import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic
public import Mathlib.CategoryTheory.Sites.EqualizerSheafCondition
public import Mathlib.CategoryTheory.Sites.SheafOfTypes
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Preliminaries.SetTheory.Cutoff
public import Preliminaries.SetTheory.Topologies.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Preliminaries.SitesAndSheaves.Hypercover.ZeroOver
public import Preliminaries.SitesAndSheaves.Pretopology.CombinatorialEquivalence
public import Preliminaries.SitesAndSheaves.Pretopology.EquivalenceComparison
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.CategoryTheory.Sites.Hypercover.Zero
public import SchemeTheory.TopologiesOnSchemes.Ph.ChowConsumption
public import SchemeTheory.MorphismsOfSchemes.ProperCoproduct
public import SchemeTheory.MorphismsOfSchemes.ProperComplementExtension
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace
public import SchemeTheory.LimitsOfSchemes.ChowQcqs.Basic
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import SchemeTheory.Schemes.Valuative.Specialization
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import SchemeTheory.LimitsOfSchemes.ProperFinitePresentationLimit
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import SchemeTheory.Descent.AssociatedModule.UnitQuasicoherent
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import Preliminaries.CohomologyOnSites.Cech.VanishingOnCofinalCoverings
public import Preliminaries.MoreOnAlgebra.CompositeCollapse
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Properties
public import Preliminaries.SetTheory.EssentiallySmall
public import Preliminaries.SetTheory.FiniteType
public import SchemeTheory.TopologiesOnSchemes.BigSites.ChangeOfBigSites
public import SchemeTheory.Descent.Topologies.StandardCoveringDisjointUnion
public import Preliminaries.CohomologyOnSites.Cech.ComplexAlongAFunctor
public import Preliminaries.CommutativeAlgebra.CohomologyPresheaf.SiteSectionsComparison
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Sites.SheafQuasiCompact
public import SchemeTheory.TopologiesOnSchemes.Etale.Limits
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.Comparison
public import SchemeTheory.TopologiesOnSchemes.Spaces.Coproduct
public import SchemeTheory.TopologiesOnSchemes.StandardCoveringSingletonReduction
public import Preliminaries.SitesAndSheaves.DisjointCoverSections
public import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom
public import SchemeTheory.TopologiesOnSchemes.SiteStructureSheaf
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import Mathlib.CategoryTheory.Limits.IsConnected
public import SchemeTheory.TopologiesOnSchemes.BigSites.CoveringRefinesSieve
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving
public import SchemeTheory.TopologiesOnSchemes.Support.SyntomicSiteRepresentatives
public import SchemeTheory.TopologiesOnSchemes.SyntomicTopology.Coverings
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismComp
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismDefs
public import SchemeTheory.TopologiesOnSchemes.AffineRefinement
public import SchemeTheory.TopologiesOnSchemes.BigSites.ZariskiPrecoverage
public import SchemeTheory.TopologiesOnSchemes.BigSites.ZariskiLimits
public import SchemeTheory.TopologiesOnSchemes.Zariski.StandardCovering
public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
public import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
public import SchemeTheory.TopologiesOnSchemes.Etale.BigSiteCoverings
public import SchemeTheory.TopologiesOnSchemes.Etale.SiteAxioms
public import SchemeTheory.TopologiesOnSchemes.Fppf.Equivalence
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSiteCoverings
public import SchemeTheory.TopologiesOnSchemes.Smooth.StandardRefinement
public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedSites
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoiRing

/-!
# The affine-section functor of a big site is fully faithful

Let `U = Spec A` be affine and let `B` be a chosen big `τ`-site over `U`. The affine-spectrum
functor `DCAG.Adequate.affineSpecOver` sends an `A`-algebra of the site to its spectrum,
regarded as an object of the site over `U`; the affine-section functor
`DCAG.Adequate.affineSectionsFunctor` is restriction of sections along it, followed by the
scalar identification `DCAG.Adequate.affineRingMap`. This file proves that the affine-section
functor is **fully faithful**.

This is the functor `j` of the proof of [Stacks, Tag 06ZS], and the source splits its full
faithfulness into [Stacks, Tag 021V] and its four analogues, the inclusion of sheaves of modules
into presheaves of modules, and the identification of presheaves of modules on `(Aff/U)_τ` with
module-valued functors on `Alg_A`. Here the three steps are:

* the affine-spectrum functor exhibits the `A`-algebras of the site as a **dense subsite** of the
  big site, which is Tag 021V and its four analogues transported along the anti-equivalence
  between affine schemes over `Spec A` and `A`-algebras;
* restriction of sheaves of modules along a dense subsite, twisted by an isomorphism of the
  sheaves of rings, is fully faithful — the Comparison Lemma for sheaves of modules of
  `DCAG.DenseSubsiteModules`, here at an independent module universe and for a scalar
  isomorphism rather than the identity;
* the affine-section functor **is** that restriction followed by the forgetful functor from
  sheaves of modules to presheaves of modules, which is fully faithful.

## Implementation notes

The general fully-faithfulness statement is proved here rather than in
`library/Preliminaries/ModulesOnSites/Sheaf/DenseSubsiteModules.lean` because the
statement there is at a *single* universe `w` serving both the sections of the sheaf of rings
and the sections of the modules, and for the identity morphism of sheaves of rings. Neither
specialization covers the affine-section functor: the sheaves of modules there are
`SheafOfModules.{m} B.structureSheaf` with `B.structureSheaf` a sheaf of rings in `RingCat.{u}`
and `m` independent of `u`, and the comparison of scalars is `DCAG.Adequate.affineRingMap`,
which is an isomorphism but not the identity. The proof is the same as there: restriction of
sheaves of modules and restriction of the underlying sheaves of abelian groups agree on the
nose, so faithfulness is inherited from Mathlib's
`CategoryTheory.Functor.IsDenseSubsite.faithful_sheafPushforwardContinuous`, and for fullness
the group-sheaf morphism produced by its `Full` companion has only to be shown linear, which is
checked after restricting along the cover of an object by the images of the functor. The one new
step is that linearity over the restricted sheaf of rings gives linearity over its image: a
scalar of the big site restricted to an object of the subsite is in the image of the scalar
isomorphism, so the linearity of the given morphism of modules applies to it.

The topology on the `A`-algebras of the site is `CategoryTheory.Functor.restrictedTopology`,
for which Mathlib supplies the dense-subsite instance from cover-density of a fully faithful
functor. The source instead describes `(Aff/U)_τ` by its own standard affine coverings; the two
agree because both are dense subsites of the same big site, but that identification is not
needed here and is not proved.

Full faithfulness of the affine-spectrum functor needs the base to be `Spec A` and the
structure morphism to be the identity. That is the only case the adequator uses, and the only
case in which it is true.

## References

* [Stacks Project, Tag 06ZS](https://stacks.math.columbia.edu/tag/06ZS)
* [Stacks Project, Tag 021V](https://stacks.math.columbia.edu/tag/021V)
* [Stacks Project, Tag 020W](https://stacks.math.columbia.edu/tag/020W)
* [Stacks Project, Tag 021E](https://stacks.math.columbia.edu/tag/021E)
* [Stacks Project, Tag 06VC](https://stacks.math.columbia.edu/tag/06VC)
* [Stacks Project, Tag 06VD](https://stacks.math.columbia.edu/tag/06VD)
* [Stacks Project, Tag 00XU](https://stacks.math.columbia.edu/tag/00XU)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite

universe u m u₁ v₁ u₂ v₂

namespace DCAG.DenseSubsiteModules

/-! ### Restriction of sheaves of modules along a dense subsite and a scalar isomorphism -/

section Pushforward

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
  (J : GrothendieckTopology C) (K : GrothendieckTopology C')
  (v : C ⥤ C') [v.IsDenseSubsite J K]
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  (φ : S ⟶ (v.sheafPushforwardContinuous RingCat.{u} J K).obj R)

/-- Restriction of sheaves of modules along `v` and `φ` is, on the underlying sheaves of
abelian groups, restriction along `v`: neither the precomposition with `v` nor the restriction
of scalars along `φ` changes the underlying abelian groups. -/
public lemma pushforward_comp_toSheaf :
    SheafOfModules.pushforward.{m} φ ⋙ SheafOfModules.toSheaf.{m} S =
      SheafOfModules.toSheaf.{m} R ⋙ v.sheafPushforwardContinuous AddCommGrpCat.{m} J K := rfl

/-- Restriction of sheaves of modules along a dense subsite and a morphism of sheaves of rings
is faithful: it is restriction of the underlying sheaves of abelian groups, which is faithful on
a dense subsite. -/
public instance faithful_pushforward : (SheafOfModules.pushforward.{m} φ).Faithful := by
  have := Functor.IsDenseSubsite.isCoverDense J K v
  have := Functor.IsDenseSubsite.isLocallyFull J K v
  have : (v.sheafPushforwardContinuous AddCommGrpCat.{m} J K).Faithful := inferInstance
  exact Functor.Faithful.of_comp_eq (pushforward_comp_toSheaf J K v φ)

/-- Restriction of sheaves of modules along a dense subsite and an *isomorphism* of sheaves of
rings is full. A morphism of the restrictions is in particular a morphism of the restricted
sheaves of abelian groups, so it extends to a morphism `g` of sheaves of abelian groups on the
big site; `g` is linear because linearity is local and holds on the images of `v`, where a
scalar is the image under the scalar isomorphism of a scalar of the subsite. -/
public instance full_pushforward [IsIso φ] : (SheafOfModules.pushforward.{m} φ).Full := by
  have := Functor.IsDenseSubsite.isCoverDense J K v
  have := Functor.IsDenseSubsite.isLocallyFull J K v
  have : (v.sheafPushforwardContinuous AddCommGrpCat.{m} J K).Full := inferInstance
  have : IsIso φ.hom := (sheafToPresheaf J RingCat.{u}).map_isIso φ
  constructor
  intro M N f
  obtain ⟨g, hg⟩ := (v.sheafPushforwardContinuous AddCommGrpCat.{m} J K).map_surjective
    (X := (SheafOfModules.toSheaf.{m} R).obj M) (Y := (SheafOfModules.toSheaf.{m} R).obj N)
    ((SheafOfModules.toSheaf.{m} S).map f)
  have key : ∀ (Y : C) (x : M.val.obj (op (v.obj Y))),
      g.hom.app (op (v.obj Y)) x = f.val.app (op Y) x := by
    intro Y x
    have e := congrArg (fun p => (sheafToPresheaf J AddCommGrpCat.{m}).map p) hg
    exact CategoryTheory.congr_fun (NatTrans.congr_app e (op Y)) x
  have main : ∀ (Y : C) (r : R.obj.obj (op (v.obj Y))) (x : M.val.obj (op (v.obj Y))),
      (show N.val.obj (op (v.obj Y)) from g.hom.app (op (v.obj Y)) (r • x)) =
        r • (show N.val.obj (op (v.obj Y)) from g.hom.app (op (v.obj Y)) x) := by
    intro Y r x
    obtain ⟨s, rfl⟩ : ∃ s : S.obj.obj (op Y), (φ.hom.app (op Y)).hom s = r :=
      ⟨(inv (φ.hom.app (op Y))).hom r,
        RingHom.congr_fun
          (congrArg RingCat.Hom.hom (IsIso.inv_hom_id (φ.hom.app (op Y)))) r⟩
    refine (key Y _).trans (Eq.trans ((f.val.app (op Y)).hom.map_smul s
      (show ((SheafOfModules.pushforward.{m} φ).obj M).val.obj (op Y) from x)) ?_)
    congr 1
    exact (key Y x).symm
  refine ⟨⟨PresheafOfModules.homMk g.hom ?_⟩, ?_⟩
  · rintro ⟨X⟩ r y
    refine Functor.IsCoverDense.ext (K := K) v
      ((sheafCompose K (forget AddCommGrpCat.{m})).obj
        ((SheafOfModules.toSheaf.{m} R).obj N)) X (fun {Y} hY ↦ ?_)
    have nat : ∀ (x : M.val.obj (op X)),
        N.val.map hY.op (g.hom.app (op X) x) =
          g.hom.app (op (v.obj Y)) (M.val.map hY.op x) := fun x ↦
      (CategoryTheory.congr_fun (g.hom.naturality hY.op) x).symm
    refine (nat (r • y)).trans
      (Eq.trans ?_ (N.val.map_smul hY.op r (g.hom.app (op X) y)).symm)
    rw [M.val.map_smul]
    refine (main Y _ _).trans ?_
    congr 1
    exact (nat y).symm
  · apply SheafOfModules.Hom.ext
    apply PresheafOfModules.hom_ext
    intro Y
    apply ModuleCat.hom_ext
    exact LinearMap.ext (fun x ↦ key Y.unop x)

end Pushforward

end DCAG.DenseSubsiteModules

end
