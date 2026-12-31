/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/RelativeDualizing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.IsDualizingComplex
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedShift
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.Bounded
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomothety.DiagonalModelHom
public import Preliminaries.MoreOnAlgebra.Essential
public import Preliminaries.MoreOnAlgebra.Flat
public import Preliminaries.MoreOnAlgebra.Module.Injective.Polynomial
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ProjectiveResolutionModel
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The relative dualizing complex of a perfect homomorphism

Let `f : R → A` be a homomorphism of finite type of Noetherian rings and `p` a polynomial
presentation of `f`, over whose polynomial algebra `A` is perfect.  Then the relative dualizing
complex `f^!(R)` is in `Dᵇ_Coh(A)`.  This is part of [Stacks, Tag 0BZW].

## Main results

In the namespace `Dualizing`:

* `derivedCategoryBBounded_singleFunctor_obj`: a finite module in degree zero is in `Dᵇ_Coh(R)`.
* `isPseudoCoherent_of_derivedCategoryBMinus`: an object of `D⁻_Coh(A)` is pseudo-coherent.
* `PolynomialPresentation.upperShriekFunctor_unit_derivedCategoryBBounded`: the relative dualizing
  complex is in `Dᵇ_Coh(A)`.

## Implementation notes

The modules are in the universe `max v u`, in which the module `R` is `ULift R`.

## References

* [Stacks Project, Tag 0BZW](https://stacks.math.columbia.edu/tag/0BZW)
* [Stacks Project, Tag 066E](https://stacks.math.columbia.edu/tag/066E)
-/

@[expose] public section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

variable {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A}

/-- **A finite `R`-module in degree zero is in `Dᵇ_Coh(R)`.** -/
theorem derivedCategoryBBounded_singleFunctor_obj (M : ModuleCat.{max v u} R)
    (hM : Module.Finite R M) :
    DerivedCategoryB.derivedCategoryBBounded
      (fun N : ModuleCat.{max v u} R ↦ Module.Finite R N)
      ((DerivedCategory.singleFunctor (ModuleCat.{max v u} R) 0).obj M) := by
  have e : ∀ i : ℤ, (DerivedCategory.homologyFunctor (ModuleCat.{max v u} R) i).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{max v u} R) 0).obj M) ≅
      ((CochainComplex.singleFunctor (ModuleCat.{max v u} R) 0).obj M).homology i :=
    fun i ↦ (DerivedCategory.homologyFunctorFactors (ModuleCat.{max v u} R) i).app
      ((CochainComplex.singleFunctor (ModuleCat.{max v u} R) 0).obj M)
  have hzero : ∀ i : ℤ, i ≠ 0 → Limits.IsZero
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} R) i).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{max v u} R) 0).obj M)) :=
    fun i hi ↦ (HomologicalComplex.isZero_single_obj_homology _ _ _ _ hi).of_iso (e i)
  refine ⟨⟨⟨0, fun n hn ↦ hzero n (by lia)⟩, ⟨0, fun n hn ↦ hzero n (by lia)⟩⟩, fun n ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn
    exact Module.Finite.equiv
      (e 0 ≪≫ HomologicalComplex.singleObjHomologySelfIso _ _ _).toLinearEquiv.symm
  · let := ModuleCat.subsingleton_of_isZero (hzero n hn)
    infer_instance

/-- The module `R` in degree zero is in `Dᵇ_Coh(R)`. -/
private theorem derivedCategoryBBounded_singleFunctor_obj_ulift :
    DerivedCategoryB.derivedCategoryBBounded
      (fun N : ModuleCat.{max v u} R ↦ Module.Finite R N)
      ((DerivedCategory.singleFunctor (ModuleCat.{max v u} R) 0).obj
        (ModuleCat.of R (ULift.{v} R))) :=
  derivedCategoryBBounded_singleFunctor_obj.{u, v} (ModuleCat.of R (ULift.{v} R))
    (Module.Finite.equiv (ULift.moduleEquiv : ULift.{v} R ≃ₗ[R] R).symm)

/-- **An object of `D⁻_Coh(A)` for a Noetherian ring `A` is pseudo-coherent.** See also
[Stacks, Tag 066E] and [SGA 6, I, 5.0]. -/
theorem isPseudoCoherent_of_derivedCategoryBMinus [IsNoetherianRing A]
    {X : DerivedCategory (ModuleCat.{max v u} A)}
    (hX : DerivedCategoryB.derivedCategoryBMinus
      (fun N : ModuleCat.{max v u} A ↦ Module.Finite A N) X) :
    DCAG.PseudoCoherence.IsPseudoCoherent X := by
  let : Small.{max v u} A := small_max.{v} A
  exact (DCAG.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology
    X 0 (ULift.{v} A)).2.1.mpr ⟨hX.1, hX.2⟩

namespace PolynomialPresentation

/-- **The relative dualizing complex `f^!(R)` is in `Dᵇ_Coh(A)`** if `A` is perfect over the
polynomial algebra of the presentation.  See also [Stacks, Tag 0BZW]. -/
theorem upperShriekFunctor_unit_derivedCategoryBBounded [IsNoetherianRing R] [IsNoetherianRing A]
    (p : PolynomialPresentation f)
    (hperf : letI : Module p.Poly A := Module.compHom A p.toRingHom
      DCAG.Perfect.IsPerfectModule (R := p.Poly) A) :
    DerivedCategoryB.derivedCategoryBBounded
      (fun N : ModuleCat.{max v u} A ↦ Module.Finite A N)
      (p.upperShriekFunctor.{u, v}.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{max v u} R) 0).obj
          (ModuleCat.of R (ULift.{v} R)))) :=
  p.upperShriekFunctor_derivedCategoryBBounded.{u, v} hperf
    derivedCategoryBBounded_singleFunctor_obj_ulift.{u, v}

end PolynomialPresentation

end Dualizing

end
