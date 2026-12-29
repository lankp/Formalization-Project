/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/RelativeDualizing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.SingleHomology
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomothety.DiagonalModelHom
public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import Preliminaries.MoreOnAlgebra.Perfect.Duality.DerivedDual
public import Preliminaries.MoreOnAlgebra.Perfect.Duality.Biduality
public import Preliminaries.MoreOnAlgebra.Perfect.Duality.TensorHom
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Preliminaries.DerivedCategories.KoszulSymmetric
public import Preliminaries.MoreOnAlgebra.HomComplex.ProjectiveRHom
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Preliminaries.MoreOnAlgebra.LeftDual
public import Preliminaries.MoreOnAlgebra.Perfect.Basic
public import Preliminaries.MoreOnAlgebra.Perfect.LargeUniverse
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomothety.BLinear
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomothety.DerivedCoextensionIsDualizing
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomothety.HomothetyOverRing
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedShift
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.Bounded
public import Preliminaries.MoreOnAlgebra.Flat
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The relative dualizing complex of a perfect homomorphism

Let `φ : R →+* A` be a homomorphism of finite type of Noetherian rings, presented by `p` with
polynomial algebra `P`. The relative dualizing complex of `φ` is `ω_{A/R} = φ^!(R)`, the value of
the upper shriek functor of `p` at `R` placed in cohomological degree zero. When `φ` is perfect,
`ω_{A/R}` lies in `Dᵇ_Coh(A)`, hence is pseudo-coherent over `A`, and the canonical map
`A ⟶ RHom_A(ω_{A/R}, ω_{A/R})` is an isomorphism. A flat `φ` is perfect, so the first two
statements also hold for flat `φ` with no further hypothesis.

## Main results

* `Dualizing.derivedCategoryBBounded_singleFunctor_obj`: a finite module placed in degree zero
  lies in `Dᵇ_Coh(R)`.
* `Dualizing.isPseudoCoherent_of_derivedCategoryBMinus`: over a Noetherian ring, a
  cohomologically bounded-above object with finite cohomology is pseudo-coherent.
* `Dualizing.PolynomialPresentation.upperShriekFunctor_unit_derivedCategoryBBounded`: if `A` is a
  perfect `P`-module, then `ω_{A/R}` lies in `Dᵇ_Coh(A)`.

## Implementation notes

The module universe `max v u` is independent of the ring universe `u`, so the ring `R`, regarded
as a module over itself in that universe, is `ULift.{v} R`. Every statement is made for an
arbitrary polynomial presentation `p` of `φ`.

## References

* [Stacks Project, Tag 0BZW](https://stacks.math.columbia.edu/tag/0BZW)
* [Stacks Project, Tag 0BZK](https://stacks.math.columbia.edu/tag/0BZK)
* [Stacks Project, Tag 066E](https://stacks.math.columbia.edu/tag/066E)
* [Stacks Project, Tag 0DHS](https://stacks.math.columbia.edu/tag/0DHS)
-/

@[expose] public section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

variable {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A}

/-- A finite `R`-module placed in cohomological degree zero lies in `Dᵇ_Coh(R)`. -/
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
  refine ⟨⟨⟨0, fun n hn ↦ hzero n (by omega)⟩, ⟨0, fun n hn ↦ hzero n (by omega)⟩⟩, fun n ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn
    exact Module.Finite.equiv
      (e 0 ≪≫ HomologicalComplex.singleObjHomologySelfIso _ _ _).toLinearEquiv.symm
  · let := ModuleCat.subsingleton_of_isZero (hzero n hn)
    infer_instance

/-- The unit `R`, lifted to the module universe and placed in degree zero, lies in `Dᵇ_Coh(R)`. -/
private theorem derivedCategoryBBounded_singleFunctor_obj_ulift :
    DerivedCategoryB.derivedCategoryBBounded
      (fun N : ModuleCat.{max v u} R ↦ Module.Finite R N)
      ((DerivedCategory.singleFunctor (ModuleCat.{max v u} R) 0).obj
        (ModuleCat.of R (ULift.{v} R))) :=
  derivedCategoryBBounded_singleFunctor_obj.{u, v} (ModuleCat.of R (ULift.{v} R))
    (Module.Finite.equiv (ULift.moduleEquiv : ULift.{v} R ≃ₗ[R] R).symm)

/-- Over a Noetherian ring `A`, a cohomologically bounded-above object of `D(A)` whose
cohomology modules are finite is pseudo-coherent. -/
@[sga "6 I 5.0" "more general"]
theorem isPseudoCoherent_of_derivedCategoryBMinus [IsNoetherianRing A]
    {X : DerivedCategory (ModuleCat.{max v u} A)}
    (hX : DerivedCategoryB.derivedCategoryBMinus
      (fun N : ModuleCat.{max v u} A ↦ Module.Finite A N) X) :
    DCAG.PseudoCoherence.IsPseudoCoherent X := by
  let : Small.{max v u} A := small_max.{v} A
  exact (DCAG.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology
    X 0 (ULift.{v} A)).2.1.mpr ⟨hX.1, hX.2⟩

namespace PolynomialPresentation

/-- The relative dualizing complex `ω_{A/R} = φ^!(R)` lies in `Dᵇ_Coh(A)` when `A` is a perfect
module over the polynomial algebra of the presentation `p`. -/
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
