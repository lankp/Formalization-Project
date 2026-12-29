/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/FibreDimensionBoundUpper.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FibreDimensionBound
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.RelativeDualizingBaseChange
public import Mathlib.RingTheory.Localization.Module
public import Preliminaries.MoreOnAlgebra.Perfect.FibreDescent
public import Preliminaries.MoreOnAlgebra.Perfect.ProjectiveAmplitude
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate

/-!
# Bounds for the cohomology of a relative dualizing complex

Let `R → A` be a flat finite type homomorphism of Noetherian rings, let `𝔮 ⊂ A` be a prime and
let `d` be the dimension at `𝔮` of the fibre of `Spec(A) → Spec(R)` through `𝔮`.  Then the
localization at `𝔮` of `H^i(ω^•_{A/R})` vanishes unless `-d ≤ i ≤ 0`, where
`ω^•_{A/R} = f^!(R)` is the relative dualizing complex.

## Implementation notes

The relative dualizing complex of [Stacks, Tag 0E9M] is `f^!` applied to `R` placed in degree
zero, and `f^!` is only defined up to isomorphism; as in
`DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FibreDimensionBound` the
statements below are
therefore made for the functor of an arbitrary polynomial presentation
`R → P = R[x_1, …, x_n] → A`, which is stronger than any statement about one chosen
presentation.

The argument is the source's.  The lower bound is [Stacks, Tag 0E9P], already available as
`Dualizing.upperShriekFunctor_neg_relativeDimensionAt_le_of_nontrivial_localizedHomology`.  For
the upper bound, the identification `f^!(R) = RHom_P(A, P)[n]` turns the claim into the vanishing
of `Ext^k_P(A, P)` for `k > n`.  Flatness of `R → A` makes `A` a module of Tor amplitude `[0, 0]`
over `R`, and the fibres of `R → P` are polynomial algebras over residue fields, of global
dimension at most `n`; so [Stacks, Tag 068X] makes `A` a perfect `P`-module of Tor amplitude in
`[-n, 0]`, whence [Stacks, Tag 0G9A] gives it projective amplitude in `[-n, 0]` and kills
`Ext^k_P(A, P)` outside `[0, n]`.

The Tor amplitude of `A` over `R` is taken against the canonical certified derived tensor
product, and transported to the termwise form that [Stacks, Tag 068X] asks for, so that no
derived tensor product appears in the statements.

## References

* [Stacks Project, Tag 0E9Q](https://stacks.math.columbia.edu/tag/0E9Q)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- The target of a polynomial presentation, restricted along the presentation all the way down
to the coefficient ring, is the target with its own structure of module over the coefficient
ring. -/
private noncomputable def restrictScalarsSingleULiftIso
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (p : PolynomialPresentation (algebraMap R A)) :
    (ModuleCat.restrictScalars (algebraMap R p.Poly)).mapDerivedCategory.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} p.Poly) 0).obj
          ((ModuleCat.restrictScalars p.toRingHom).obj (ModuleCat.of A (ULift.{u} A)))) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
        (ModuleCat.of R (ULift.{u} A)) := by
  let F := ModuleCat.restrictScalars (algebraMap R p.Poly)
  let M₀ := (ModuleCat.restrictScalars p.toRingHom).obj (ModuleCat.of A (ULift.{u} A))
  have hr (r : R) : p.toRingHom (algebraMap R p.Poly r) = algebraMap R A r :=
    congrArg (fun g : R →+* A => g r) p.commutes
  letI : Module R (M₀ : Type u) := (F.obj M₀).isModule
  have e : F.obj M₀ ≅ ModuleCat.of R (ULift.{u} A) := by
    refine LinearEquiv.toModuleIso { AddEquiv.refl (ULift.{u} A) with map_smul' := ?_ }
    intro r x
    change ULift.up (p.toRingHom (algebraMap R p.Poly r) * (x.down : A)) =
      ULift.up (r • (x.down : A))
    rw [hr, Algebra.smul_def]
  exact (F.mapDerivedCategorySingleFunctor 0).app M₀ ≪≫
    (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).mapIso e

/-- The target of a polynomial presentation, read as a module over the polynomial ring and placed
in degree zero, is pseudo-coherent. -/
private theorem isPseudoCoherent_single_restrictScalars_ulift
    {R A : Type u} [CommRing R] [IsNoetherianRing R] [CommRing A] [IsNoetherianRing A]
    [Algebra R A] (p : PolynomialPresentation (algebraMap R A)) :
    DCAG.PseudoCoherence.IsPseudoCoherent
      ((DerivedCategory.singleFunctor (ModuleCat.{u} p.Poly) 0).obj
        ((ModuleCat.restrictScalars p.toRingHom).obj (ModuleCat.of A (ULift.{u} A)))) := by
  let M₀ := (ModuleCat.restrictScalars p.toRingHom).obj (ModuleCat.of A (ULift.{u} A))
  let instM₀ : Module p.Poly (M₀ : Type u) := M₀.isModule
  have hM₀ : Module.Finite p.Poly (M₀ : Type u) := finite_restrictScalars_ulift p
  exact isPseudoCoherent_single_of_finite M₀

/-- **[Stacks, Tag 068X] at a polynomial presentation.** For a flat finite type homomorphism of
Noetherian rings and a polynomial presentation `R → P = R[x_1, …, x_n] → A`, the target `A`, read
as a `P`-module and placed in degree zero, is a perfect object of `D(P)` with a flat
representative in degrees `[-n, 0]` — that is, of Tor amplitude in `[-n, 0]` over `P`.

Flatness of `R → A` makes `A` a module of Tor amplitude `[0, 0]` over `R`, and the fibres of
`R → P` are polynomial algebras over residue fields, of global dimension at most `n`; so
[Stacks, Tag 068X] —
`DCAG.Perfect.isPerfect_and_torAmplitude_of_flat_of_fibre_globalDimension_le` — applies
with `a = b = 0` and `d = n`.

The module is carried as `ULift A` so that the statement stays inside one universe; the
pseudo-coherence that accompanies it in every consumer is
`Dualizing.isPseudoCoherent_single_of_finite` applied to
`Dualizing.finite_restrictScalars_ulift`. -/
theorem isPerfect_and_hasFlatRepresentative_single_restrictScalars_ulift_of_flat
    {R A : Type u} [CommRing R] [IsNoetherianRing R] [CommRing A] [IsNoetherianRing A]
    [Algebra R A] [Module.Flat R A] (p : PolynomialPresentation (algebraMap R A)) :
    DCAG.Perfect.IsPerfect
        ((DerivedCategory.singleFunctor (ModuleCat.{u} p.Poly) 0).obj
          ((ModuleCat.restrictScalars p.toRingHom).obj (ModuleCat.of A (ULift.{u} A)))) ∧
      DCAG.Perfect.HasFlatRepresentative
        ((DerivedCategory.singleFunctor (ModuleCat.{u} p.Poly) 0).obj
          ((ModuleCat.restrictScalars p.toRingHom).obj (ModuleCat.of A (ULift.{u} A))))
        (-(p.variableCount : ℤ)) 0 := by
  have hP : IsNoetherianRing p.Poly := inferInstance
  let M₀ := (ModuleCat.restrictScalars p.toRingHom).obj (ModuleCat.of A (ULift.{u} A))
  let K := (DerivedCategory.singleFunctor (ModuleCat.{u} p.Poly) 0).obj M₀
  have hK : DCAG.PseudoCoherence.IsPseudoCoherent K :=
    isPseudoCoherent_single_restrictScalars_ulift p
  have hflatULift : Module.Flat R (ULift.{u} A) :=
    Module.Flat.of_linearEquiv (ULift.moduleEquiv.{u, u, u} (R := R) (M := A))
  -- `A` has Tor amplitude `[0, 0]` over `R`, being flat; transport to the termwise form.
  have htor : DCAG.TorAmplitude.HasTorAmplitude
      (CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R).tensor
      (DCAG.TorAmplitude.canonicalTensorComparison R)
      (DCAG.TorAmplitude.canonicalTensorIsLeftDerived R)
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
        (ModuleCat.of R (ULift.{u} A))) 0 0 :=
    (DCAG.TorAmplitude.hasTorDimensionLE_iff_hasFlatRepresentative
      (DCAG.TorAmplitude.canonicalTensorComparison R)
      (DCAG.TorAmplitude.canonicalTensorIsLeftDerived R)
      (ModuleCat.of R (ULift.{u} A)) 0).2.mpr hflatULift
  have hterm := DCAG.Perfect.hasTorAmplitudeIn_flatRepresentative_of_hasTorAmplitude
    (DCAG.TorAmplitude.canonicalTensorComparison R)
    (DCAG.TorAmplitude.canonicalTensorIsLeftDerived R) _ 0 0 htor
  have hres := restrictScalarsSingleULiftIso p
  have hamp : ∀ E : CochainComplex (ModuleCat.{u} R) ℤ,
      DCAG.TorAmplitude.BoundedAbove E →
      DCAG.TorAmplitude.IsComplexOfFlats E →
      Nonempty ((ModuleCat.restrictScalars (algebraMap R p.Poly)).mapDerivedCategory.obj K ≅
        DerivedCategory.Q.obj E) →
      DCAG.TorAmplitude.HasTorAmplitudeIn E 0 0 := by
    rintro E hbounded hflats ⟨e⟩
    exact hterm E hbounded hflats ⟨hres.symm ≪≫ e⟩
  have hdesc := DCAG.Perfect.isPerfect_and_torAmplitude_of_flat_of_fibre_globalDimension_le
    (A := R) (B := p.Poly) 0 0 p.variableCount
    (RingHom.polynomial_fibre_globalDimension_le R p.variableCount) K hK hamp
  refine ⟨hdesc.1, ?_⟩
  simpa only [zero_sub] using hdesc.2.1

end Dualizing

end
