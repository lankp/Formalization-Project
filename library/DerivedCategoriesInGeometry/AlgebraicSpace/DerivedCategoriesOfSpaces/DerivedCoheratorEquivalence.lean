/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/DerivedCoheratorEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.QuasicoherentDerivedEquivalenceCriterion
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPushforwardQuasicoherentSquare
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCoheratorQuasiInverse
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjectExtensionAffine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
import Preliminaries.Tags.StacksAttribute

/-!
# The derived category of quasi-coherent modules: Stacks 09TG and 08H1

Let `X` be a quasi-compact and quasi-separated algebraic space over a scheme `S` contained in a
big fppf site `B`.

* **[Stacks, Tag 09TG], equivalence clause.**  If for every étale `j : V ⟶ W` with `W ⊆ X` a
  quasi-compact open and `V` affine the right derived functor `Φ` of
  `j_* : QCoh(𝒪_V) ⥤ QCoh(𝒪_W)` fits into the commutative square with `Rj_*` and the comparison
  functors (`AlgebraicGeometry.Space.ExistsAffineEtaleDerivedPushforwardSquare`), then the
  comparison functor `i_X : D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` of Stacks 08F1 is an equivalence.
  The quasi-inverse clause is `AlgebraicGeometry.Space.derivedCoherator_isoInv`.
* **[Stacks, Tag 08H1].**  If `X` is quasi-compact with affine diagonal over `ℤ`, then `i_X` is an
  equivalence with quasi-inverse `RQ_X`.

## Main results

* `quasicoherentDerivedComparison_isEquivalence_of_affineEtaleDerivedPushforwardSquareCommutes`
  (in `AlgebraicGeometry.Space`) — Stacks 09TG, the equivalence.

## References

* [Stacks Project, Tag 09TG](https://stacks.math.columbia.edu/tag/09TG)
* [Stacks Project, Tag 08H1](https://stacks.math.columbia.edu/tag/08H1)
* [Stacks Project, Tag 08GB](https://stacks.math.columbia.edu/tag/08GB)
* [Stacks Project, Tag 08GY](https://stacks.math.columbia.edu/tag/08GY)
* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
* [Stacks Project, Tag 073B](https://stacks.math.columbia.edu/tag/073B)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] DCAG.ModulesOnACategory.ChaoticComparison.sheafOfModules_hasDerivedCategory
  DCAG.ModulesOnACategory.ChaoticComparison.sheafOfModules_isGrothendieckAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : AlgebraicSpaces B S hS) (hZ : B.Contains (⊤_ Scheme.{u}))

/-! ### Stacks 09TG -/

section Criterion

/-- The direct image along an étale morphism from an affine algebraic space to a quasi-separated
one preserves quasi-coherence (Stacks 03M9). -/
theorem pushforwardPreservesQuasicoherence_of_isAffineSpace_of_isAbsolutelyQuasiSeparated
    {V : AlgebraicSpaces B S hS} (g : V ⟶ X) (hV : IsAffineSpace B S hS V.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) :
    PushforwardPreservesQuasicoherence B S hS g := fun M hM =>
  isQuasicoherentOnSite_modulePushforward_of_qcqs B S hS g
    (isQuasiCompact_of_isQuasiCompactSpace B S hS hZ X.2 hXqs hV.isQuasiCompactSpace g.hom)
    (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ V.2
      (isAbsolutelyQuasiSeparated_of_isAffineSpace B S hS hZ hV) g.hom) M hM

/-- Let `X` be a quasi-compact and quasi-separated algebraic space over `S`.  Suppose that for
every étale morphism `j : V ⟶ W` with `W ⊆ X` a quasi-compact open and `V` affine, the right
derived functor `Φ` of `j_* : QCoh(𝒪_V) ⥤ QCoh(𝒪_W)` fits into the commutative square
`i_W ∘ Φ ≅ Rj_* ∘ i_V` (`AlgebraicGeometry.Space.ExistsAffineEtaleDerivedPushforwardSquare`).
Then the comparison functor `i_X : D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` of Stacks 08F1 is an
equivalence. -/
@[stacks 09TG "equivalence clause"]
theorem quasicoherentDerivedComparison_isEquivalence_of_affineEtaleDerivedPushforwardSquareCommutes
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (h : ExistsAffineEtaleDerivedPushforwardSquare B S hS X.1 X.2) :
    (quasicoherentDerivedComparison B S hS X.1 X.2).IsEquivalence := by
  refine quasicoherentDerivedComparison_isEquivalence_of_forall_affineEtale B S hS X hZ
    hXqc hXqs fun V g hg hV => ?_
  have hpush := pushforwardPreservesQuasicoherence_of_isAffineSpace_of_isAbsolutelyQuasiSeparated
    B S hS X hZ g hV hXqs
  obtain ⟨Φ, βΦ, hΦ, Rj, βj, hRj, hsq⟩ := h X (𝟙 _)
    (isOpenImmersion_of_isIso B S hS _) hXqc V g hg hV hpush
  exact ⟨hpush, Rj, βj, hRj,
    (derivedPushforwardSquareCommutes_iff B S hS g hpush Φ βΦ hΦ Rj βj).1 hsq⟩

end Criterion

end AlgebraicGeometry.Space

end
