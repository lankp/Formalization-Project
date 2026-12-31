/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/PerfectMorphism/Flat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TorAmplitude.ProjectiveResolutionModel
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import SchemeTheory.MoreOnMorphisms.Morphisms.PseudoCoherent
public import SchemeTheory.MoreOnMorphisms.Perfect.Morphism

/-!
# Flat perfect morphisms

## Main results

* `AlgebraicGeometry.pseudoCoherent_of_perfect`: a perfect morphism is pseudo-coherent.
* `AlgebraicGeometry.perfect_of_flat_of_locallyOfFinitePresentation`
* `AlgebraicGeometry.flat_and_perfect_iff_flat_and_locallyOfFinitePresentation`: a flat morphism is
  perfect if and only if it is locally of finite presentation (Tag 068A).

## References

* [Stacks Project, Section 37.61 (Tag 0685)](https://stacks.math.columbia.edu/tag/0685)
* [Stacks Project, Lemma 37.61.5 (Tag 068A)](https://stacks.math.columbia.edu/tag/068A)
* [Stacks Project, Lemma 37.60.5 (Tag 0682)](https://stacks.math.columbia.edu/tag/0682)
* [Stacks Project, Lemma 15.84.4 (Tag 067J)](https://stacks.math.columbia.edu/tag/067J)
-/

public section

open CategoryTheory DCAG.TorAmplitude

attribute [local instance] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry

/-- A perfect morphism of schemes is pseudo-coherent. -/
public instance pseudoCoherent_of_perfect {X S : Scheme.{u}} (f : X ⟶ S) [Perfect f] :
    PseudoCoherent f := by
  rw [HasRingHomProperty.iff_appLE (P := @PseudoCoherent)]
  intro V U e
  exact (Perfect.perfect_appLE f U.1 U.2 V.1 V.2 e
    (canonicalCertifiedDerivedTensoring Γ(S, V.1))).1

/-- A flat morphism of schemes which is locally of finite presentation is perfect. -/
public instance perfect_of_flat_of_locallyOfFinitePresentation {X S : Scheme.{u}} (f : X ⟶ S)
    [Flat f] [LocallyOfFinitePresentation f] : Perfect f where
  perfect_appLE U hU V hV hUV := by
    let : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
    have : Module.Flat Γ(S, V) Γ(X, U) := f.flat_appLE hV hU hUV
    have : Algebra.FinitePresentation Γ(S, V) Γ(X, U) := f.finitePresentation_appLE hV hU hUV
    intro D
    exact (RingHom.isPerfectRingMap_of_flat_of_finitePresentation Γ(S, V) Γ(X, U)).2
      D.tensor D.comparison D.isLeftDerived

/-- A morphism of schemes is flat and perfect if and only if it is flat and locally of finite
presentation. -/
@[stacks 068A]
public theorem flat_and_perfect_iff_flat_and_locallyOfFinitePresentation {X S : Scheme.{u}}
    (f : X ⟶ S) : (Flat f ∧ Perfect f) ↔ (Flat f ∧ LocallyOfFinitePresentation f) :=
  ⟨fun ⟨hflat, _⟩ ↦
      have := pseudoCoherent_of_perfect f
      ⟨hflat, locallyOfFinitePresentation_of_pseudoCoherent f⟩,
    fun ⟨hflat, _⟩ ↦ ⟨hflat, perfect_of_flat_of_locallyOfFinitePresentation f⟩⟩

end AlgebraicGeometry
