/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/GorensteinSchemes/StalkwiseInvertibleLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinSchemes.StalkwiseInvertible
import all DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinSchemes.StalkwiseInvertible
import all DerivedCategoriesInGeometry.Scheme.DualityForSchemes.CohenMacaulayLocus
import all DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCriterionInvertible
import all DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocallyShiftedSingle

/-!
# Invertible derived stalks and affine models

Let `K` be an object of `D(𝒪_X)` with quasi-coherent cohomology sheaves, `U` an affine open of `X`
and `ω` an object of `D(Γ(X, U))` whose cohomology modules are the sections over `U` of the
cohomology sheaves of `K`.  Then the derived stalk `K_x` at a point `x` of `U` is invertible exactly
when `ω ⊗^L 𝒪_{X,x}` is.

## Main results

* `DCAG.Duality.isInvertible_derivedStalk_iff_of_specModule_iso`: the derived stalk `K_x` is
  invertible exactly when `ω ⊗^L 𝒪_{X,x}` is.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality

open DCAG.AlgebraicGeometry.CoherentTFAE DCAG.AlgebraicGeometry.FiniteDirectImageCoherent

/-- **The derived stalk `K_x` is invertible in `D(𝒪_{X,x})` exactly when `ω ⊗^L 𝒪_{X,x}` is**, for
an object `K` of `D(𝒪_X)` with quasi-coherent cohomology sheaves, an affine open `U` containing `x`,
and an object `ω` of `D(Γ(X, U))` whose cohomology modules are the sections over `U` of the
cohomology sheaves of `K`. -/
theorem isInvertible_derivedStalk_iff_of_specModule_iso {X : Scheme.{u}}
    [HasDerivedCategory.{u + 1} X.Modules] (K : DerivedCategory X.Modules)
    (hQ : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj K).IsQuasicoherent)
    {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hxU : x ∈ U)
    (ω : @DerivedCategory (ModuleCat.{u} Γ(X, U)) _ _ (HasDerivedCategory.standard _))
    (hω : letI := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
      ∀ i : ℤ, Nonempty (specModule ((DerivedCategory.homologyFunctor X.Modules i).obj K) hU ≅
        (DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, U)) i).obj ω)) :
    letI := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
    letI := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
    letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
      (X.presheaf.stalk x)).choose
    letI : Algebra Γ(X, U) (X.presheaf.stalk x) :=
      X.presheaf.algebra_section_stalk (⟨x, hxU⟩ : U)
    MonoidalCategory.IsInvertible ((AlgebraicGeometry.derivedStalkFunctor x).obj K) ↔
      MonoidalCategory.IsInvertible ((DCAG.PseudoCoherence.derivedExtensionScalars
        (algebraMap Γ(X, U) (X.presheaf.stalk x))).obj ω) :=
  isInvertible_derivedStalk_iff_of_localizedModule_equiv K hU hxU ω
    fun i ↦ nonempty_localizedModule_linearEquiv_stalk _ hU (hω i).some hxU

end DCAG.Duality

end
