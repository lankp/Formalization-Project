/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/Localization/LocalizedRepresentableSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Comma.Presheaf.Basic
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.LocallyCartesianClosed.Over
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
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
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Preliminaries.ModulesOnSites.Localization.InverseImageComparison
public import Preliminaries.ModulesOnSites.LocalizationRingedSites.Morphism
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardRightExact
public import Preliminaries.ModulesOnSites.Sheaf.Relocalization
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsEpiFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingImageAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.InverseImage
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.ModuleTransport
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.RingTransport
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageComposition
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.AdjunctionForget
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.RingedToposComp
public import Preliminaries.ModulesOnSites.UnitsSheafInverseImage
public import Preliminaries.SitesAndSheaves.InfinitaryExtensive
public import Preliminaries.SitesAndSheaves.Localization.Relocalize
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Preliminaries.SitesAndSheaves.Localization.SheavesOverRepresentable
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Preliminaries.SitesAndSheaves.RelocalizationMorphism
public import Preliminaries.SitesAndSheaves.Sheaf.HasSheafComposeForgetRing
public import Preliminaries.SitesAndSheaves.SlicePost.Continuous
public import Preliminaries.SitesAndSheaves.SlicePost.MorphismOfSitesGeneral
public import Preliminaries.SitesAndSheaves.SlicePost.Pushforward
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoiRing
public import Preliminaries.Tags.StacksAttribute

/-!
# Adjunctions and 2-isomorphisms of morphisms of ringed topoi
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.RingedToposHom

universe u

namespace DCAG.CategoryTheory

open CategoryTheory

universe v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

/-- The isomorphism of right adjoints of an isomorphism `e` of left adjoints is the conjugate of
`e⁻¹`. -/
theorem rightAdjointUniq_ofNatIsoLeft_left_hom {L₁ L₂ : A ⥤ B} {R₁ R₂ : B ⥤ A}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (e : L₁ ≅ L₂) :
    (Adjunction.rightAdjointUniq (adj₁.ofNatIsoLeft e) adj₂).hom =
      conjugateEquiv adj₁ adj₂ e.inv := by
  ext F
  simp [Adjunction.rightAdjointUniq]

end DCAG.CategoryTheory

namespace AlgebraicGeometry.RingedToposHom

universe v₁ u₁ w₁ v₂ u₂ w₂

variable {A : RingedTopos.{v₁, u₁, w₁}} {B : RingedTopos.{v₂, u₂, w₂}}
  [A.J.HasSheafCompose (forget RingCat.{w₁})]
  [B.J.HasSheafCompose (forget RingCat.{w₂})]
  [A.J.HasSheafCompose (forget₂ CommRingCat.{w₁} RingCat.{w₁})]
  [B.J.HasSheafCompose (forget₂ CommRingCat.{w₂} RingCat.{w₂})]

/-- Two 2-isomorphisms with the same isomorphism of direct images are equal. -/
@[ext]
theorem TwoIso.ext {p q : RingedToposHom A B} {s s' : TwoIso p q} (h : s.e = s'.e) : s = s' := by
  cases s
  cases s'
  cases h
  rfl

/-- Two 2-isomorphisms with the same morphism of direct images are equal. -/
theorem TwoIso.ext_hom {p q : RingedToposHom A B} {s s' : TwoIso p q}
    (h : s.e.hom = s'.e.hom) : s = s' :=
  TwoIso.ext (Iso.ext h)

end AlgebraicGeometry.RingedToposHom
