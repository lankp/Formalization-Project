/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalFunctions/IdealPowerCohomologySequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.IdealPowerShortExact
public import SchemeTheory.Schemes.ModuleGlobalSections

/-!
# The cohomology sequence of a power of an ideal

Let `I` be a quasi-coherent ideal of a scheme `X` and `ℱ` an `𝒪_X`-module.

## Main definitions

* `DCAG.Cohomology.FormalFunctions.cohomologyDeltaFunctor`: the cohomology of `𝒪_X`-modules as a
  `δ`-functor to the `Γ(X, ⊤)`-modules.
* `DCAG.Cohomology.FormalFunctions.idealPowerδ`: the connecting homomorphism `H^p(X, ℱ / I ^ n ℱ) ⟶
  H^{p + 1}(X, I ^ n ℱ)`.

## Main results

* `DCAG.Cohomology.FormalFunctions.ker_cohomology_idealPowerQuotient_eq_range`: the kernel of
  `H^p(X, ℱ) ⟶ H^p(X, ℱ / I ^ n ℱ)` is the image of `H^p(X, I ^ n ℱ)`.
* `DCAG.Cohomology.FormalFunctions.idealPowerδ_naturality`: the connecting homomorphisms are
  compatible with the transition homomorphisms.

## References

* [Stacks Project, Tag 02OB](https://stacks.math.columbia.edu/tag/02OB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Cohomology.FormalFunctions

open DCAG.Algebraization

/-- The cohomology `H^p(X, -)` of `𝒪_X`-modules as a cohomological `δ`-functor to the `Γ(X,
⊤)`-modules. -/
public def cohomologyDeltaFunctor (X : Scheme.{u}) :
    CategoryTheory.DeltaFunctor X.Modules (ModuleCat.{u} Γ(X, ⊤)) :=
  DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives (moduleGlobalSections X)

/-- The `p`-th functor of `cohomologyDeltaFunctor X` is the `p`-th right derived functor of
`moduleGlobalSections X`. -/
@[simp]
public lemma cohomologyDeltaFunctor_functor (X : Scheme.{u}) (p : ℕ) :
    (cohomologyDeltaFunctor X).functor p = (moduleGlobalSections X).rightDerived p := rfl

variable {X : Scheme.{u}} (I : X.IdealSheafData) (F : X.Modules) (n p : ℕ)

/-- The connecting map `H^p(X, ℱ / I ^ n ℱ) ⟶ H^(p+1)(X, I ^ n ℱ)` of the short exact sequence `0 →
I ^ n ℱ → ℱ → ℱ / I ^ n ℱ → 0`. -/
public def idealPowerδ :
    ((moduleGlobalSections X).rightDerived p).obj (idealPowerQuotient I n F) ⟶
      ((moduleGlobalSections X).rightDerived (p + 1)).obj
        (idealPowerMultiple I n F).toSheafOfModules :=
  (cohomologyDeltaFunctor X).δ (idealPowerQuotientShortComplex_shortExact I n F) p

/-- The sequence `H^p(X, I ^ n ℱ) → H^p(X, ℱ) → H^p(X, ℱ / I ^ n ℱ)` is exact. -/
public theorem exact_cohomology_idealPowerMultiple :
    Function.Exact
      (((moduleGlobalSections X).rightDerived p).map (idealPowerMultiple I n F).ι).hom
      (((moduleGlobalSections X).rightDerived p).map
        (cokernel.π (C := X.Modules) (idealPowerMultiple I n F).ι)).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((cohomologyDeltaFunctor X).exact_map (idealPowerQuotientShortComplex_shortExact I n F) p)

/-- The kernel of `H^p(X, ℱ) ⟶ H^p(X, ℱ / I ^ n ℱ)` is the image of `H^p(X, I ^ n ℱ) ⟶ H^p(X, ℱ)`.
-/
public theorem ker_cohomology_idealPowerQuotient_eq_range :
    LinearMap.ker (((moduleGlobalSections X).rightDerived p).map
        (cokernel.π (C := X.Modules) (idealPowerMultiple I n F).ι)).hom =
      LinearMap.range (((moduleGlobalSections X).rightDerived p).map
        (idealPowerMultiple I n F).ι).hom :=
  LinearMap.exact_iff.1 (exact_cohomology_idealPowerMultiple I F n p)

/-- The sequence `H^p(X, ℱ) → H^p(X, ℱ / I ^ n ℱ) → H^(p+1)(X, I ^ n ℱ)` is exact. -/
public theorem exact_cohomology_idealPowerQuotient_δ :
    Function.Exact
      (((moduleGlobalSections X).rightDerived p).map
        (cokernel.π (C := X.Modules) (idealPowerMultiple I n F).ι)).hom
      (idealPowerδ I F n p).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((cohomologyDeltaFunctor X).exact_δ₁ (idealPowerQuotientShortComplex_shortExact I n F) p)

/-- The sequence `H^p(X, ℱ / I ^ n ℱ) → H^(p+1)(X, I ^ n ℱ) → H^(p+1)(X, ℱ)` is exact. -/
public theorem exact_δ_cohomology_idealPowerMultiple :
    Function.Exact (idealPowerδ I F n p).hom
      (((moduleGlobalSections X).rightDerived (p + 1)).map
        (idealPowerMultiple I n F).ι).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((cohomologyDeltaFunctor X).exact_δ₂ (idealPowerQuotientShortComplex_shortExact I n F) p)

variable {n}

/-- For `n ≤ m`, the connecting homomorphisms of the sequences of `m` and `n` are compatible with `ℱ
/ I ^ m ℱ ⟶ ℱ / I ^ n ℱ` and `I ^ m ℱ ⟶ I ^ n ℱ`. -/
public theorem idealPowerδ_naturality {m : ℕ} (h : n ≤ m) :
    ((moduleGlobalSections X).rightDerived p).map (idealPowerQuotientDrop I h F) ≫
        idealPowerδ I F n p =
      idealPowerδ I F m p ≫ ((moduleGlobalSections X).rightDerived (p + 1)).map
        (submoduleInclusion (idealPowerMultiple_antitone I F h)) :=
  (cohomologyDeltaFunctor X).δ_naturality (idealPowerQuotientShortComplex_shortExact I m F)
    (idealPowerQuotientShortComplex_shortExact I n F) (idealPowerQuotientShortComplexMap I F h) p

end DCAG.Cohomology.FormalFunctions

end
