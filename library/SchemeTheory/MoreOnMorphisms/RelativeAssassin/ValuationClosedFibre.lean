/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/RelativeAssassin/ValuationClosedFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Preliminaries.CommutativeAlgebra.AssociatedPrime.FlatOverValuationRing
public import Preliminaries.CommutativeAlgebra.Flat.ShortExact
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
public import SchemeTheory.Divisors.Flatness.WeaklyAssociated
public import SchemeTheory.MorphismsOfSchemes.Support.ClosedFibreGenericPoint
public import SchemeTheory.MorphismsOfSchemes.Support.FibreStalkModule
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType

/-!
# Relative associated points in the closed fibre over a valuation ring

## Main results

* `DCAG.RelativeAssassin.mem_relativeAssassin_of_isGenericPoint_closedFibre`: over a valuation ring,
  let `Y` be the closure of a relative associated point `y` of `F` in the generic fibre.  Then a
  generic point of a component of the closed fibre of `Y` is a relative associated point of `F` if
  `F` is flat over the base there.

## References

* [Stacks Project, Tag 0GSI](0GSI)
* [Stacks Project, Tag 0GSG](0GSG)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace DCAG.RelativeAssassin

/-- Over the generic point of the spectrum of a domain, the ideal `𝔪_{f y} 𝒪_{X,y}` is `0`.  See
also [EGA II, 7.3.2]. -/
theorem stalkFibreIdeal_eq_bot_genericPoint {A : Type u} [CommRing A] [IsDomain A]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) (y : X)
    (hy : f y = genericPoint (Spec (.of A))) : f.stalkFibreIdeal y = ⊥ := by
  refine Scheme.Hom.stalkFibreIdeal_eq_bot f y ?_
  rw [hy]
  let : Field ((Spec (.of A)).presheaf.stalk (genericPoint (Spec (.of A)))) :=
    inferInstanceAs (Field (Spec (.of A)).functionField)
  exact IsLocalRing.maximalIdeal_eq_bot

/-- For a point `y` of the relative assassin of `F` over the generic point of the spectrum of a
domain, the maximal ideal of `𝒪_{X,y}` is an associated prime of `F_y`. -/
theorem mem_associatedPrimes_stalk_of_mem_relativeAssassin
    {A : Type u} [CommRing A] [IsDomain A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    (F : X.Modules) (y : X) (hy : y ∈ DCAG.Divisors.relativeAssassin f F)
    (hyt : f y = genericPoint (Spec (.of A))) :
    letI := DCAG.ModuleStalkSpecialization.stalkModule F y
    maximalIdeal (X.presheaf.stalk y) ∈
      associatedPrimes (X.presheaf.stalk y) (F.presheaf.stalk y) := by
  let := DCAG.ModuleStalkSpecialization.stalkModule F y
  rw [DCAG.Divisors.mem_relativeAssassin] at hy
  obtain ⟨s, ys, hys, hsy⟩ := hy
  rw [DCAG.Divisors.mem_associatedPoints_iff,
    DCAG.Divisors.isAssociatedPoint_pullback_iff_quotient (f.fiberι s) F ys,
    Scheme.Hom.ker_stalkMap_fiberι f s ys, hsy,
    stalkFibreIdeal_eq_bot_genericPoint f y hyt] at hys
  rw [← LinearEquiv.AssociatedPrimes.eq
    (Submodule.quotEquivOfEqBot
      ((⊥ : Ideal (X.presheaf.stalk y)) • (⊤ : Submodule (X.presheaf.stalk y)
        (F.presheaf.stalk y))) (by simp))]
  exact hys.isAssociatedPrime

/-- Let `A` be a valuation ring, `f : X ⟶ Spec A` locally of finite type, `F` of finite type and
flat over `A` at a point `x` over the closed point, and `y` a generization of `x` such that the
maximal ideal of `𝒪_{X,y}` is an associated prime of `F_y`.  If `𝔪_x` is the radical of the sum of
the prime of `y` and `𝔪_A 𝒪_{X,x}`, then it is an associated prime of `F_x / 𝔪_A F_x`. -/
private theorem maximalIdeal_mem_associatedPrimes_quotient_stalkFibreIdeal
    {A : Type u} [CommRing A] [IsDomain A] [ValuationRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) [LocallyOfFiniteType f] (F : X.Modules) [F.IsQuasicoherent]
    [F.IsFiniteType] {x y : X} (hx : f x = closedPoint A) (hyx : y ⤳ x)
    (hflat : IsFlatOverAt f.toLRSHom.toShHom F x)
    (hy : letI := DCAG.ModuleStalkSpecialization.stalkModule F y
      maximalIdeal (X.presheaf.stalk y) ∈
        associatedPrimes (X.presheaf.stalk y) (F.presheaf.stalk y))
    (hrad : ((maximalIdeal (X.presheaf.stalk y)).comap (X.presheaf.stalkSpecializes hyx).hom ⊔
      f.stalkFibreIdeal x).radical = maximalIdeal (X.presheaf.stalk x)) :
    letI := DCAG.ModuleStalkSpecialization.stalkModule F x
    maximalIdeal (X.presheaf.stalk x) ∈ associatedPrimes (X.presheaf.stalk x)
      (F.presheaf.stalk x ⧸ (f.stalkFibreIdeal x •
        (⊤ : Submodule (X.presheaf.stalk x) (F.presheaf.stalk x)))) := by
  let _ : Algebra A (X.presheaf.stalk x) := (DCAG.BaseStalk.baseStalkHom f x hx).hom.toAlgebra
  have : IsLocalHom (algebraMap A (X.presheaf.stalk x)) :=
    DCAG.BaseStalk.isLocalHom_baseStalkHom f x hx
  have : Algebra.EssFiniteType A (X.presheaf.stalk x) :=
    DCAG.BaseStalk.essFiniteType_baseStalk f x hx
  let _ := DCAG.ModuleStalkSpecialization.stalkModule F x
  let _ : Module A (F.presheaf.stalk x) := DCAG.BaseStalk.baseStalkModule f F x hx
  have : IsScalarTower A (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Finite (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    SheafOfModules.finite_stalk X.sheaf F x
  have : Module.Flat A (F.presheaf.stalk x) := DCAG.BaseStalk.flat_of_isFlatOverAt f F x hx hflat
  let _ : Algebra (X.presheaf.stalk x) (X.presheaf.stalk y) :=
    (X.presheaf.stalkSpecializes hyx).hom.toAlgebra
  have : ((maximalIdeal (X.presheaf.stalk y)).under (X.presheaf.stalk x)).IsPrime :=
    Ideal.comap_isPrime _ _
  have := DCAG.StalkSpecialization.isLocalization_atPrime_stalkSpecializes hyx
  let _ := DCAG.ModuleStalkSpecialization.stalkSpecializesModule F hyx
  let _ := DCAG.ModuleStalkSpecialization.stalkModule F y
  have : IsScalarTower (X.presheaf.stalk x) (X.presheaf.stalk y) (F.presheaf.stalk y) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have := DCAG.ModuleStalkSpecialization.isLocalizedModule_atPrime_stalkSpecializes F hyx
  rw [← DCAG.BaseStalk.map_maximalIdeal_baseStalkHom f x hx] at hrad ⊢
  exact DCAG.ValuationRingFibre.maximalIdeal_mem_associatedPrimes_quotient (A := A)
    (DCAG.ModuleStalkSpecialization.stalkSpecializesₗ F hyx) hrad hy

/-- For `f : X ⟶ Spec A` locally of finite type and `x` over the closed point of the local ring `A`,
the ring `𝒪_{X,x} / 𝔪_A 𝒪_{X,x}` is Noetherian. -/
private theorem isNoetherianRing_quotient_stalkFibreIdeal {A : Type u} [CommRing A]
    [IsLocalRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [LocallyOfFiniteType f] {x : X}
    (hx : f x = closedPoint A) :
    IsNoetherianRing (X.presheaf.stalk x ⧸ f.stalkFibreIdeal x) := by
  let _ : Algebra A (X.presheaf.stalk x) := (DCAG.BaseStalk.baseStalkHom f x hx).hom.toAlgebra
  have : Algebra.EssFiniteType A (X.presheaf.stalk x) :=
    DCAG.BaseStalk.essFiniteType_baseStalk f x hx
  let _ : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field _
  have hI : (maximalIdeal A).map (algebraMap A (X.presheaf.stalk x)) = f.stalkFibreIdeal x :=
    DCAG.BaseStalk.map_maximalIdeal_baseStalkHom f x hx
  rw [← hI]
  exact Algebra.EssFiniteType.isNoetherianRing (A ⧸ maximalIdeal A) _

/-- Let `𝒪_{X,x} / 𝔪_{f x} 𝒪_{X,x}` be Noetherian.  If the maximal ideal of `𝒪_{X,x}` is an
associated prime of `F_x / 𝔪_{f x} F_x`, then `x` is in the relative assassin of `F`. -/
private theorem mem_relativeAssassin_of_maximalIdeal_mem_associatedPrimes {X S : Scheme.{u}}
    (f : X ⟶ S) (F : X.Modules) (x : X)
    [IsNoetherianRing (X.presheaf.stalk x ⧸ f.stalkFibreIdeal x)]
    (h : letI := DCAG.ModuleStalkSpecialization.stalkModule F x
      maximalIdeal (X.presheaf.stalk x) ∈ associatedPrimes (X.presheaf.stalk x)
        (F.presheaf.stalk x ⧸ (f.stalkFibreIdeal x •
          (⊤ : Submodule (X.presheaf.stalk x) (F.presheaf.stalk x))))) :
    x ∈ DCAG.Divisors.relativeAssassin f F := by
  let _ := DCAG.ModuleStalkSpecialization.stalkModule F x
  have : Nontrivial (X.presheaf.stalk x ⧸ f.stalkFibreIdeal x) :=
    Ideal.Quotient.nontrivial_iff.mpr (f.stalkFibreIdeal_ne_top x)
  have : IsLocalRing (X.presheaf.stalk x ⧸ f.stalkFibreIdeal x) :=
    .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  let _ := DCAG.FibreStalkModule.quotSMulTopModule (f.stalkFibreIdeal x) (F.presheaf.stalk x)
  have := DCAG.FibreStalkModule.isScalarTower_quotSMulTop (f.stalkFibreIdeal x)
    (F.presheaf.stalk x)
  rw [DCAG.Divisors.mem_relativeAssassin]
  refine ⟨f x, f.asFiber x, ?_, f.fiberι_asFiber x⟩
  rw [DCAG.Divisors.mem_associatedPoints_iff,
    DCAG.Divisors.isAssociatedPoint_pullback_fiberι_iff]
  have h' := DCAG.FibreStalkModule.isAssociatedPrimeStacks_maximalIdeal_of_mem_associatedPrimes
    (f.stalkFibreIdeal x) h
  exact h'

/-- Let `A` be a valuation ring and `f : X ⟶ Spec A` locally of finite type.  Let `y` be in the
relative assassin of `F` over the generic point, `Y` the reduced closed subscheme on the closure of
`y`, and `ξ` a generic point of a component of the closed fibre of `Y`.  If `F` is flat over `A` at
the image of `ξ` in `X`, then this image is in the relative assassin of `F`. -/
theorem mem_relativeAssassin_of_isGenericPoint_closedFibre
    {A : Type u} [CommRing A] [IsDomain A] [ValuationRing A]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [LocallyOfFiniteType f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    (y : X) (hy : y ∈ DCAG.Divisors.relativeAssassin f F)
    (hyt : f y = genericPoint (Spec (.of A)))
    (Y : X.IdealSheafData)
    (hY : Y = Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({y} : Set X)))
    (ξ : (Y.subschemeι ≫ f).fiber (closedPoint A))
    (hξ : closure ({ξ} : Set ((Y.subschemeι ≫ f).fiber (closedPoint A))) ∈
      irreducibleComponents ((Y.subschemeι ≫ f).fiber (closedPoint A)))
    (hflat : IsFlatOverAt f.toLRSHom.toShHom F
      (Y.subschemeι ((Y.subschemeι ≫ f).fiberι (closedPoint A) ξ))) :
    Y.subschemeι ((Y.subschemeι ≫ f).fiberι (closedPoint A) ξ)
      ∈ DCAG.Divisors.relativeAssassin f F := by
  subst hY
  let Y := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({y} : Set X))
  have hx := DCAG.ClosedFibreGenericPoint.apply_fiberι_comp f Y.subschemeι (closedPoint A) ξ
  have hyx := DCAG.ClosedFibreGenericPoint.specializes_subschemeι_vanishingIdeal_closure y
    ((Y.subschemeι ≫ f).fiberι (closedPoint A) ξ)
  have := isNoetherianRing_quotient_stalkFibreIdeal f hx
  refine mem_relativeAssassin_of_maximalIdeal_mem_associatedPrimes f F
    (Y.subschemeι ((Y.subschemeι ≫ f).fiberι (closedPoint A) ξ)) <|
    maximalIdeal_mem_associatedPrimes_quotient_stalkFibreIdeal f F hx hyx hflat
      (mem_associatedPrimes_stalk_of_mem_relativeAssassin f F y hy hyt) ?_
  exact DCAG.ClosedFibreGenericPoint.radical_under_sup_stalkFibreIdeal f Y (closedPoint A) ξ
    (by simpa only [genericPoints, Set.mem_ofPred_eq] using hξ)
    (DCAG.ClosedFibreGenericPoint.mem_support_vanishingIdeal_closure y) hyx

end DCAG.RelativeAssassin
