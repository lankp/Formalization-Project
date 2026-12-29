/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/ProperBaseChange/GeometricFibreSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselizationComponentLift
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import SchemeTheory.EtaleCohomology.BaseChangeContinuous
public import Preliminaries.CohomologyOnSites.LocallyQuasiCompact.ZariskiSite
public import SchemeTheory.EtaleCohomology.GlobalSectionsClosed.InverseImage
public import SchemeTheory.EtaleCohomology.DerivedEtale
public import SchemeTheory.EtaleCohomology.LocalAcyclicity.VanishingCyclesFibre
public import SchemeTheory.ProEtaleCohomology.ProEtale.Site.GeometricPointStalk
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.LocallyInjective
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.Topology.Sheaves.Sheafify
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import SchemeTheory.MoreOnMorphisms.SteinFactorization.Proper
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.RingTheory.TensorProduct.Basic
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
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Mathlib.RingTheory.Ideal.Maps
public import Preliminaries.MoreOnAlgebra.Idempotents.Lifting
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Jacobson.Ideal
public import Preliminaries.MoreOnAlgebra.ZariskiPair
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Category.Cat.Colimit
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Tactic.LinearCombination
public import Preliminaries.CommutativeAlgebra.Matrix.CommSemiring
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.RingTheory.Jacobson.Radical
public import Preliminaries.CommutativeAlgebra.Etale.Lifting
public import Preliminaries.CommutativeAlgebra.Henselian.EtaleLifting.HenselianRetraction
public import Preliminaries.CommutativeAlgebra.Henselian.EtaleLifting.IndEtale
public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Topology.Connected.Basic
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.CategoryTheory.Adjunction.Mates
public import SchemeTheory.Descent.LocalProperties.Reduced
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Sites.Point.Comap
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.Topology.Maps.Basic
public import SchemeTheory.EtaleMorphismsOfSchemes.UnramifiedTopological.Sections
public import SchemeTheory.EtaleCohomology.ExtensionByZero.Basic
public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
public import SchemeTheory.MoreOnMorphisms.ConnectedComponentSection.FibreComparison
public import SchemeTheory.MoreOnMorphisms.GenericFibre.ShrinkingConsequences
public import SchemeTheory.MoreOnMorphisms.ResidueField
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import SchemeTheory.Varieties.Geometrically.ConnectedSeparableClosure
public import SchemeTheory.Varieties.Geometrically.QuasiCompactOpen
public import Preliminaries.Topology.Noetherian.LocallyConnected
public import SchemeTheory.Varieties.Geometrically.ConnectedSeparablyClosed
public import Preliminaries.SitesAndSheaves.LocallyBijective
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import SchemeTheory.Varieties.Geometrically.ConnectedAffine
public import Preliminaries.CommutativeAlgebra.GeometricallyConnected
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Types
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sections over a geometric fibre, and the comparison map of Stacks 0A3T

Let `f : X ⟶ S` be a morphism of schemes and `x : Spec Ω ⟶ S` a geometric point, `Ω` a
separably closed field. The fibre of `f` at `x` is `X_x = X ×_S Spec Ω`, and a sheaf of sets `F`
on `X_étale` restricts to `F_x = p⁻¹F` on `(X_x)_étale`, where `p : X_x ⟶ X`. The comparison
of the stalk `(f_*F)_x` with `Γ(X_x, F_x)` is the base change map `x⁻¹f_*F ⟶ q_*p⁻¹F` of the
cartesian square read on global sections over `Spec Ω`, and this file supplies the two
identifications that turn that map into one between the stalk and the sections over the fibre.

Over the spectrum of a separably closed field the étale neighbourhoods of the canonical point
have an initial object, namely the final object of the site with its identity lift, so the
stalk at that point is evaluation there, which is global sections. Separately, base change
along any morphism carries a final object of the small étale site to a final object, so the
global sections of a direct image are the global sections of the sheaf itself.

The same initiality holds over the spectrum of a strictly henselian local ring `R`, for a
geometric point above the closed point: an étale `Spec R`-scheme with a lift of that point has a
section through the lift, and only one. So over such a base the stalk of a direct image is the
set of global sections upstairs.

## Main results

* `DCAG.EtaleCohomology.isOpenImmersion_of_etale_section` and
  `DCAG.EtaleCohomology.eq_of_etale_section_of_comp_eq` — a section of an étale morphism is an
  open immersion, and over a local ring two sections agreeing on a point of the closed fibre are
  equal.

## Implementation notes

The bijectivity of `properGeometricFibreComparison` for `f` proper, **[Stacks, Tag 0A3T]**, is
`DCAG.EtaleCohomology.isIso_properGeometricFibreComparison_of_isProper`, in the module
`ProperPushforwardBaseChangeUnconditional` of this directory, which carries the tag; it goes
through the reduction `isIso_properGeometricFibreComparison_of_isIso` of this file and Tag 0A3U.

## References

* [Stacks Project, Tag 0A3T](https://stacks.math.columbia.edu/tag/0A3T)
* [Stacks Project, Tag 0A3S](https://stacks.math.columbia.edu/tag/0A3S)
* [Stacks Project, Tag 0A3I](https://stacks.math.columbia.edu/tag/0A3I)
* [Stacks Project, Tag 03Q9](https://stacks.math.columbia.edu/tag/03Q9)
* [Stacks Project, Tag 03Q6](https://stacks.math.columbia.edu/tag/03Q6)
* [Stacks Project, Tag 04GG](https://stacks.math.columbia.edu/tag/04GG)
* [Stacks Project, Tag 09ZF](https://stacks.math.columbia.edu/tag/09ZF)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u v

namespace DCAG.EtaleCohomology

section StrictlyHenselianBase

/-- A section of an étale morphism is an open immersion: being split it is a monomorphism, and
a flat monomorphism of schemes is an open immersion. -/
@[ega "IV 16.2.3" "special case", ega "IV 17.9.3", sga "6 VIII 1.3" "more general"]
theorem isOpenImmersion_of_etale_section {T S : Scheme.{u}} (g : T ⟶ S) [Etale g] (t : S ⟶ T)
    (ht : t ≫ g = 𝟙 S) : IsOpenImmersion t := by
  have : Etale (t ≫ g) := ht ▸ inferInstance
  have : Etale t := Etale.of_comp t g
  have : IsSplitMono t := IsSplitMono.mk' ⟨g, ht⟩
  exact IsOpenImmersion.of_flat_of_mono t

variable {R : Type u} [CommRing R] [StrictlyHenselianLocalRing R]

/-- **Two sections of an étale morphism to the spectrum of a local ring which agree on a point
of the closed fibre are equal.** Each section is an open immersion, so the locus where one
factors through the other is open; it contains the closed point, hence is everything, and the
factoring morphism is then a section of the identity. -/
theorem eq_of_etale_section_of_comp_eq {T : Scheme.{u}} (g : T ⟶ Spec (.of R)) [Etale g]
    {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ Spec (.of R))
    (hx : x (default : Spec (.of Ω)) = IsLocalRing.closedPoint R)
    (t t' : Spec (.of R) ⟶ T) (ht : t ≫ g = 𝟙 _) (ht' : t' ≫ g = 𝟙 _)
    (hcomp : x ≫ t = x ≫ t') : t = t' := by
  have hpt : t (IsLocalRing.closedPoint R) = t' (IsLocalRing.closedPoint R) := by
    simpa only [Scheme.Hom.comp_apply, hx] using
      congrArg (fun k : Spec (.of Ω) ⟶ T ↦ k (default : Spec (.of Ω))) hcomp
  have hoi : IsOpenImmersion t' := isOpenImmersion_of_etale_section g t' ht'
  have hclosed : IsLocalRing.closedPoint R ∈ t ⁻¹ᵁ t'.opensRange := by
    change t (IsLocalRing.closedPoint R) ∈ t'.opensRange
    rw [Scheme.Hom.mem_opensRange]
    exact ⟨IsLocalRing.closedPoint R, hpt.symm⟩
  have htop : t ⁻¹ᵁ t'.opensRange = ⊤ := IsLocalRing.closed_point_mem_iff.mp hclosed
  have hrange : Set.range t ⊆ Set.range t' := by
    rintro _ ⟨z, rfl⟩
    have hz : z ∈ t ⁻¹ᵁ t'.opensRange := by rw [htop]; trivial
    exact Scheme.Hom.mem_opensRange.mp hz
  have hl : IsOpenImmersion.lift t' t hrange ≫ t' = t := IsOpenImmersion.lift_fac t' t hrange
  have hid : IsOpenImmersion.lift t' t hrange = 𝟙 _ := by
    have h : IsOpenImmersion.lift t' t hrange ≫ t' ≫ g = t ≫ g := by
      rw [← Category.assoc, hl]
    rwa [ht', Category.comp_id, ht] at h
  rw [← hl, hid, Category.id_comp]

end StrictlyHenselianBase

end DCAG.EtaleCohomology

end
