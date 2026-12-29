/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/LocalCompleteIntersection/RegularSchemes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.RingTheory.RingHom.Smooth
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Defs
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.AffineLocal
public import SchemeTheory.MoreOnMorphisms.Perfect.Morphism
public import Preliminaries.CommutativeAlgebra.Homology.ProjectiveDimension
public import Preliminaries.MoreOnAlgebra.Perfect.Basic
public import Preliminaries.MoreOnAlgebra.Perfect.Module
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FlatResolution
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ProjectiveResolutionModel
public import Preliminaries.MoreOnAlgebra.TorAmplitude.SingleOfCanonical
public import SchemeTheory.Divisors.FibreDictionary
public import Preliminaries.MoreOnAlgebra.RingTheory.Koszul.Quasiregular
public import Preliminaries.MoreOnAlgebra.Regular
public import SchemeTheory.MoreOnMorphisms.RegularIdealSheaf.AffineZeroScheme
public import SchemeTheory.Divisors.Stalkwise
public import Mathlib.RingTheory.Regular.RegularSequence
public import Preliminaries.CommutativeAlgebra.Sequence.Regular.Basic
public import SchemeTheory.Divisors.Implications
public import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
public import SchemeTheory.Divisors.Immersion
public import SchemeTheory.Divisors.Germ
public import Preliminaries.MoreOnAlgebra.Concatenation.KoszulRegularAppend
public import Preliminaries.MoreOnAlgebra.Concatenation.KoszulRegularQuotient
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.Concatenation.GeneratorIndependence
public import Mathlib.Algebra.Module.SpanRankOperations
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Preliminaries.CommutativeAlgebra.Module.IdealSmulTop
public import Mathlib.RingTheory.FiniteType
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.TorShift
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Horseshoe
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import Mathlib.RingTheory.Ideal.Operations
public import Preliminaries.DividedPowerAlgebra.TateResolution.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.Homology.GradedAlgebra
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Tactic.Module
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedPolynomial
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.OneVariableLift
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.FiniteVariable
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.DirectLimit
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.Existence
public import Preliminaries.DividedPowerAlgebra.TateResolution.SquareZeroLiftStage
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TowerPresentation.MappingProperty
public import Preliminaries.DividedPowerAlgebra.TateResolution.TowerPresentation.MixedStage
public import Preliminaries.DividedPowerAlgebra.TateResolution.TowerPresentation.Presentation
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.AffineSpaceImmersion
public import Preliminaries.CommutativeAlgebra.Smooth.RegularRing

/-!
# A morphism of regular schemes is a local complete intersection morphism

A morphism of schemes which is locally of finite type and whose source and target are both
regular is a local complete intersection morphism in the sense of Stacks 069F: this is
**Stacks 0E9K**.

## Main results

* `AlgebraicGeometry.isRegular_of_smooth`: regularity ascends along a smooth morphism.

## References

* [Stacks Project, Lemma 37.62.11 (Tag 0E9K)](https://stacks.math.columbia.edu/tag/0E9K)
* [Stacks Project, Lemma 31.22.12 (Tag 0E9J)](https://stacks.math.columbia.edu/tag/0E9J)
* [Stacks Project, Lemma 29.39.2 (Tag 04II)](https://stacks.math.columbia.edu/tag/04II)
* [Stacks Project, Lemma 10.163.10 (Tag 07NF)](https://stacks.math.columbia.edu/tag/07NF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.RegularIdealSheaf

universe u

namespace AlgebraicGeometry

/-- If `f : X ⟶ Y` is smooth and `Y` is regular, then `X` is regular. -/
@[ega "IV 17.5.8" "(iii)", sga "1 II 3.1" "regular case"]
theorem isRegular_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : Smooth f)
    (hY : IsRegular Y) : IsRegular X := by
  have : Smooth f := hf
  intro x
  obtain ⟨U, hxU, hU⟩ := hY (f.base x)
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (by simpa using hxU) (f ⁻¹ᵁ U.1).2
  have : IsRegularRing Γ(Y, U) := hU
  let : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U.1 V hVU).hom.toAlgebra
  have : Algebra.Smooth Γ(Y, U) Γ(X, V) := RingHom.smooth_algebraMap.mp
    (by simpa [RingHom.algebraMap_toAlgebra] using f.smooth_appLE U.2 hV hVU)
  exact ⟨⟨V, hV⟩, hxV, Algebra.isRegularRing_of_smooth Γ(Y, U) Γ(X, V)⟩

end AlgebraicGeometry

end
