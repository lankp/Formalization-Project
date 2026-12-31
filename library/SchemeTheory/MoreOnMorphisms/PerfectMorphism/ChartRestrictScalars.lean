/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/PerfectMorphism/ChartRestrictScalars.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.AffineLocal
import Preliminaries.MoreOnAlgebra.PerfectPresentation

/-!
# Restriction of scalars along an affine chart of a perfect morphism

Let `f : X ⟶ S` be a perfect morphism of schemes, and let `V ⊆ S` and `U ⊆ f⁻¹V` be affine opens. A
complex of `Γ(X, U)`-modules of finite Tor dimension has finite Tor dimension over `Γ(S, V)`.

## Main results

* `AlgebraicGeometry.hasFiniteTorDimensionCanonical_restrictScalars_appLE`

## References

* [Stacks Project, Lemma 15.68.12 (Tag 066K)](https://stacks.math.columbia.edu/tag/066K)
* [Stacks Project, Definition 37.61.2 (Tag 0687)](https://stacks.math.columbia.edu/tag/0687)
* [Stacks Project, Definition 15.84.1 (Tag 067H)](https://stacks.math.columbia.edu/tag/067H)
* [Stacks Project, Example 48.3.2 (Tag 0A9F)](https://stacks.math.columbia.edu/tag/0A9F)
-/

@[expose] public section

open CategoryTheory DCAG.TorAmplitude

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Let `f : X ⟶ S` be perfect, let `V ⊆ S` and `U ⊆ f^{-1}V` be affine opens and let `K` be a
complex of `Γ(X, U)`-modules of finite Tor dimension over `Γ(X, U)`. Then `K` has finite Tor
dimension over `Γ(S, V)`. -/
theorem hasFiniteTorDimensionCanonical_restrictScalars_appLE {X S : Scheme.{u}} (f : X ⟶ S)
    [AlgebraicGeometry.Perfect f] (U : X.Opens) (hU : IsAffineOpen U) (V : S.Opens)
    (hV : IsAffineOpen V) (hUV : U ≤ f ⁻¹ᵁ V) :
    letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
    ∀ K : CochainComplex (ModuleCat.{u} Γ(X, U)) ℤ,
      (∃ a b : ℤ, HasTorAmplitudeCanonical Γ(X, U) (DerivedCategory.Q.obj K) a b) →
        ∃ a b : ℤ, HasTorAmplitudeCanonical Γ(S, V)
          ((ModuleCat.restrictScalars
            (algebraMap Γ(S, V) Γ(X, U))).mapDerivedCategory.obj
              (DerivedCategory.Q.obj K)) a b := by
  let : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
  rintro K ⟨a, b, hab⟩
  have : Algebra.Perfect Γ(S, V) Γ(X, U) :=
    RingHom.perfect_algebraMap.mp (HasRingHomProperty.appLE @Perfect f ‹_› ⟨V, hV⟩ ⟨U, hU⟩ hUV)
  let D := canonicalCertifiedDerivedTensoring Γ(S, V)
  obtain ⟨c, d, hcd⟩ :=
    Algebra.Perfect.moduleHasFiniteTorDimension (B := Γ(X, U)) D.comparison D.isLeftDerived
  exact ⟨a + c, b + d, hasTorAmplitudeCanonical_restrictScalars_of_hasTorAmplitudeCanonical
    Γ(S, V) Γ(X, U) K a b c d
    ((hasTorAmplitudeIn_canonicalCertified_iff Γ(S, V) _ c d).mp hcd) hab⟩

end AlgebraicGeometry
