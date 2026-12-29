/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/SeparableGoUpFiniteCase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.ProperPushforwardPrincipal.NormalizationDescent
public import SchemeTheory.MorphismsOfSchemes.Birational.Dominant
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyComparison.Basic
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic
public import SchemeTheory.LimitsOfSchemes.DerivedFunctorAdditive
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import SchemeTheory.PropertiesOfSchemes.Normal
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.SimpleModule.Basic
public import SchemeTheory.ResolutionOfSurfaces.Boundedness.SeparableGoUpTrace
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Algebraic.Basic
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs

/-!
# The finite case of [Stacks, Tag 0AXL]

Let `A → B` be a finite map of domains with `A` normal, let `f : X ⟶ Spec A` and
`g : Y ⟶ Spec B` be birational with `X` normal and `X, Y` integral, and let `π : Y ⟶ X` be a
finite surjective morphism over `Spec B ⟶ Spec A`. Given the trace identity
`d σ = ∑ⱼ Trace(bⱼ σ) eⱼ` of `DCAG.Trace.exists_traceIdentity`, the length of `H¹(Y, 𝒪_Y)` over
`A` is at most `n · length_A H¹(X, 𝒪_X)` plus the length of its `d`-torsion.

This is the case "`Y` finite over a modification `X` of `Spec A`" to which the source's proof
of [Stacks, Tag 0AXL] reduces.

## References

* [Stacks Project, Tag 0AXL](https://stacks.math.columbia.edu/tag/0AXL)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.SeparableGoUp

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

/-- **The function field of an integral scheme birational over `Spec R` is a fraction field of
`R`.** The function field map of the birational morphism is an isomorphism onto the function
field of `Spec R`, which is the fraction field of `R`. -/
theorem isFractionRing_of_isBirational' {R : CommRingCat.{u}} [IsDomain R] {X : Scheme.{u}}
    [IsIntegral X] (f : X ⟶ Spec R) (hf : IsBirational f) :
    letI : Algebra R X.functionField := ((X.presheaf.germ ⊤ (genericPoint X) trivial).hom.comp
      ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom).toAlgebra
    IsFractionRing R X.functionField := by
  let : Algebra R X.functionField := ((X.presheaf.germ ⊤ (genericPoint X) trivial).hom.comp
      ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom).toAlgebra
  have : IsDominant f := hf.isDominant
  have hψ : ∀ r : R, dominantFunctionFieldMap f (algebraMap R (Spec R).functionField r) =
      algebraMap R X.functionField r := fun r => by
    rw [RingHom.algebraMap_toAlgebra]
    exact dominantFunctionFieldMap_germ f ⊤ trivial ((Scheme.ΓSpecIso R).inv r)
  exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors R)
    { RingEquiv.ofBijective (dominantFunctionFieldMap f)
        (DCAG.Chow.bijective_dominantFunctionFieldMap_of_isBirational f hf) with
      commutes' := hψ : (Spec R).functionField ≃ₐ[R] X.functionField }

end AlgebraicGeometry.SeparableGoUp

end
