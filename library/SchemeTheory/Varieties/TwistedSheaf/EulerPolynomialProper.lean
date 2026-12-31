/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedSheaf/EulerPolynomialProper.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Varieties.FreeStalkBasis.BiprodPowStalk
public import SchemeTheory.PropertiesOfSchemes.IdealPowerAnnihilator
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Basic
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic
public import SchemeTheory.Divisors.TorsionQuasicoherent.Basic
public import SchemeTheory.Divisors.AlgebraicGeometry.RegularImmersion.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjAmple.Basic
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.CohomologyOfSchemes.HigherRank.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.DerivedCategories.DerivedFunctorOfAnAcyclicComplex
public import Preliminaries.DerivedCategories.AffineMorphismCohomology.AcyclicQuasiIso
public import Preliminaries.CohomologyOnSites.Monoidal.ComplexesOfModules
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly

/-!
# The Euler polynomial of a coherent sheaf on a proper scheme over a field

Let `X` be a proper scheme over a field, `𝓛₁, …, 𝓛ᵣ` invertible sheaves and `ℱ` a coherent sheaf on
`X`. The Euler characteristics of the twists `ℱ ⊗ 𝓛₁^{⊗ n₁} ⊗ ⋯ ⊗ 𝓛ᵣ^{⊗ nᵣ}` are the values of a
polynomial in `n₁, …, nᵣ`.

## Main results

* `AlgebraicGeometry.exists_eulerPolynomial_twistedSheaf_of_isProper`: the existence of the
  polynomial, which is zero or of total degree at most `dim Supp ℱ`.

## References

* [Stacks Project, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Topology TopologicalSpace

universe u

namespace AlgebraicGeometry

attribute [local instance] twistedSheaf_isCoherent

/-- Let `X` be a proper scheme over a field, `𝓛₁, …, 𝓛ᵣ` invertible sheaves and `ℱ` a coherent sheaf
on `X`. The Euler characteristics of the twists `ℱ ⊗ 𝓛₁^{⊗ n₁} ⊗ ⋯ ⊗ 𝓛ᵣ^{⊗ nᵣ}` are the values of a
polynomial in `ℚ[n₁, …, nᵣ]` which is zero or of total degree at most `dim Supp ℱ`. -/
@[stacks 0BEM]
theorem exists_eulerPolynomial_twistedSheaf_of_isProper (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) {r : ℕ} (L : Fin r → X.Modules)
    [∀ i, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L i)] [IsProper f]
    (F : X.Modules) (hF : _root_.SheafOfModules.IsCoherent F) :
    ∃ P : MvPolynomial (Fin r) ℚ,
      (P = 0 ∨ (P.totalDegree : WithBot ℕ∞) ≤
        topologicalKrullDim (_root_.SheafOfModules.supp F)) ∧
      ∀ n : Fin r → ℤ, MvPolynomial.eval (fun j ↦ (n j : ℚ)) P =
        eulerCharacteristic k f (twistedSheaf F L n) :=
  exists_eulerPolynomial_twistedSheaf_of_hasNoEmbeddedAssociatedPointsStep k f L
    (isTwistDifferenceStep_hasNoEmbeddedAssociatedPoints k f L) F hF

end AlgebraicGeometry

end
