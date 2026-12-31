/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Flat/StalkFinitePresentationAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjects
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.LocallyNoetherian
public import SchemeTheory.Divisors.ZeroSchemeFactorization
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.CommutativeAlgebra.Flat.FinitePresentationNearFlatPrime
public import Preliminaries.MoreOnAlgebra.RingEquivTransport
public import SchemeTheory.MoreOnFlatness.FlatteningStratification.AffineFlatness
public import SchemeTheory.MoreOnFlatness.Morphisms.Flat.StalkFinitePresentation
public import SchemeTheory.MorphismsOfSchemes.Flat.AffineComparison

/-!
# Finite presentation at a prime where a module is flat

Let `R → S` be a ring map of finite presentation, `M` a finite `S`-module and `q` a prime of `S`
such that `M_q` is flat over `R`. Then `M_q` is a finitely presented `S_q`-module.

## Main results

* `AlgebraicGeometry.finitePresentation_localizedModule_of_finitePresentation_stalk_tilde`: if the
  stalk of `N^~` at a prime is finitely presented over the local ring, so is the localization of
  `N`.
* `DCAG.Flatness.finitePresentation_localizedModule_atPrime_of_flat`: the statement for `R`, `S` and
  `M` in one universe.
* `DCAG.Flatness.finitePresentation_isLocalizedModule_of_flat`: the statement for an arbitrary
  localization.
* `DCAG.Flatness.finitePresentationLocalizedModuleAtPrimeOfFlat`: the statement for three universes.
* `DCAG.Flatness.existsAwayFlatFinitePresentationOfFlatAtPrime`: flatness and finite presentation of
  `M` after inverting an element outside `q`.

## References

* [Stacks Project, Tag 05I7](https://stacks.math.columbia.edu/tag/05I7)
* [Stacks Project, Tag 05IK](https://stacks.math.columbia.edu/tag/05IK)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u u₁ u₂ v w

namespace AlgebraicGeometry

/-- If the stalk of `N^~` at a prime `x` of `R` is finitely presented over the local ring of `Spec
R` at `x`, then `N_x` is a finitely presented `R_x`-module. -/
public theorem finitePresentation_localizedModule_of_finitePresentation_stalk_tilde
    {R : CommRingCat.{u}} (N : ModuleCat.{u} R) (x : PrimeSpectrum (R : Type u))
    (h : letI : Module (ToType ((Spec R).presheaf.stalk x))
          (ToType ((tilde N).presheaf.stalk x)) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := (Spec R).presheaf) (tilde N).val x
      Module.FinitePresentation (ToType ((Spec R).presheaf.stalk x))
        (ToType ((tilde N).presheaf.stalk x))) :
    Module.FinitePresentation (Localization.AtPrime x.asIdeal)
      (LocalizedModule.AtPrime x.asIdeal (N : Type u)) := by
  let : Module (ToType ((Spec R).presheaf.stalk x)) (ToType ((tilde N).presheaf.stalk x)) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := (Spec R).presheaf) (tilde N).val x
  have hfp : Module.FinitePresentation (ToType ((Spec R).presheaf.stalk x))
      (ToType ((tilde N).presheaf.stalk x)) := h
  have : x.asIdeal.IsPrime := x.isPrime
  let : Algebra (R : Type u) (ToType ((Spec R).presheaf.stalk x)) :=
    StructureSheaf.stalkAlgebra R x
  have : IsLocalization.AtPrime (ToType ((Spec R).presheaf.stalk x)) x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R x
  let : Module (R : Type u) (ToType ((tilde N).presheaf.stalk x)) :=
    AlgebraicGeometry.tilde.instModuleCarrierCarrierStalkAbPresheaf N x
  have : IsScalarTower (R : Type u) (ToType ((Spec R).presheaf.stalk x))
      (ToType ((tilde N).presheaf.stalk x)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact Module.FinitePresentation.of_isLocalizedModule_of_isLocalization
    (A₁ := ToType ((Spec R).presheaf.stalk x)) x.asIdeal.primeCompl (tilde.toStalk N x).hom
    (LocalizedModule.mkLinearMap x.asIdeal.primeCompl (N : Type u))

end AlgebraicGeometry

namespace DCAG.Flatness

/-- **Stacks 05I7, for rings.** Let `R → S` be of finite presentation, `M` a finite `S`-module and
`q` a prime of `S` such that `M_q` is flat over `R`. Then `M_q` is a finitely presented
`S_q`-module. -/
public theorem finitePresentation_localizedModule_atPrime_of_flat
    (R : Type u) [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S] (M : Type u) [AddCommGroup M] [Module S M] [Module R M]
    [IsScalarTower R S M] [Module.Finite S M] (q : PrimeSpectrum S)
    (hq : Module.Flat R (LocalizedModule.AtPrime q.asIdeal M)) :
    Module.FinitePresentation (Localization.AtPrime q.asIdeal)
      (LocalizedModule.AtPrime q.asIdeal M) := by
  let φ : CommRingCat.of R ⟶ CommRingCat.of S := CommRingCat.ofHom (algebraMap R S)
  let Mc : ModuleCat.{u} (CommRingCat.of S) := ModuleCat.of S M
  have hφ : φ.hom = algebraMap R S := rfl
  have : LocallyOfFinitePresentation (Spec.map φ) := by
    refine (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr ?_
    rw [hφ]
    exact RingHom.finitePresentation_algebraMap.mpr ‹_›
  have : (tilde Mc).IsFiniteType := (tilde_isFiniteType_iff Mc).2 inferInstance
  exact finitePresentation_localizedModule_of_finitePresentation_stalk_tilde Mc q
    (finitePresentation_stalk_of_isFlatOverAt (Spec.map φ) (tilde Mc) q
      ((isFlatOverAt_spec_tilde_iff_flat_localizedModule φ Mc hφ q).mpr hq))

/-- **Stacks 05I7, for rings.** Let `R → S` be of finite presentation, `M` a finite `S`-module, `A`
a localization of `S` at a prime `q` and `N` a localization of `M` at `q`. If `N` is flat over `R`,
it is a finitely presented `A`-module. -/
public theorem finitePresentation_isLocalizedModule_of_flat
    (R : Type u) [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S] (M : Type u) [AddCommGroup M] [Module S M] [Module R M]
    [IsScalarTower R S M] [Module.Finite S M] (q : PrimeSpectrum S)
    {A : Type u₁} [CommRing A] [Algebra S A] [IsLocalization.AtPrime A q.asIdeal]
    {N : Type u₂} [AddCommGroup N] [Module S N] [Module A N] [IsScalarTower S A N] [Module R N]
    [IsScalarTower R S N] (f : M →ₗ[S] N) [IsLocalizedModule q.asIdeal.primeCompl f]
    (hq : Module.Flat R N) : Module.FinitePresentation A N := by
  have hcan : Module.Flat R (LocalizedModule.AtPrime q.asIdeal M) :=
    Module.Flat.of_linearEquiv
      ((IsLocalizedModule.linearEquiv q.asIdeal.primeCompl
        (LocalizedModule.mkLinearMap q.asIdeal.primeCompl M) f).restrictScalars R)
  have := finitePresentation_localizedModule_atPrime_of_flat R S M q hcan
  exact Module.FinitePresentation.of_isLocalizedModule_of_isLocalization
    (A₁ := Localization.AtPrime q.asIdeal) q.asIdeal.primeCompl
    (LocalizedModule.mkLinearMap q.asIdeal.primeCompl M) f

section ULift

attribute [local instance] ULift.algebra'

/-- The localization of `S` at a prime is the localization of `ULift S` at the corresponding prime.
-/
private theorem isLocalization_atPrime_ulift {S : Type v} [CommRing S] (q : PrimeSpectrum S) :
    IsLocalization.AtPrime (Localization.AtPrime q.asIdeal)
      (PrimeSpectrum.comap (ULift.ringEquiv : ULift.{w} S ≃+* S).toRingHom q).asIdeal :=
  (isLocalizedModule_iff_isLocalization'
      (PrimeSpectrum.comap (ULift.ringEquiv : ULift.{w} S ≃+* S).toRingHom q).asIdeal.primeCompl
      _).mp <|
    IsLocalizedModule.of_ringEquiv (p := q.asIdeal.primeCompl)
      (ULift.ringEquiv : ULift.{w} S ≃+* S) (fun _ => Iff.rfl)
      (Algebra.linearMap S (Localization.AtPrime q.asIdeal))
      (Algebra.linearMap (ULift.{w} S) (Localization.AtPrime q.asIdeal))
      (ULift.ringEquiv : ULift.{w} S ≃+* S).toAddEquiv (AddEquiv.refl _)
      (fun _ _ => map_mul (ULift.ringEquiv : ULift.{w} S ≃+* S) _ _) (fun _ _ => rfl) fun _ => rfl

/-- The localization of an `S`-module `M` at a prime is the localization of `ULift M` at the
corresponding prime of `ULift S`. -/
private theorem exists_isLocalizedModule_atPrime_ulift {S : Type v} [CommRing S] {M : Type u}
    [AddCommGroup M] [Module S M] (q : PrimeSpectrum S) :
    ∃ f : ULift.{u₁} M →ₗ[ULift.{w} S] LocalizedModule.AtPrime q.asIdeal M,
      IsLocalizedModule (PrimeSpectrum.comap
        (ULift.ringEquiv : ULift.{w} S ≃+* S).toRingHom q).asIdeal.primeCompl f := by
  let eM : ULift.{u₁} M ≃+ M := (ULift.moduleEquiv (R := S) (M := M)).toAddEquiv
  let f : ULift.{u₁} M →ₗ[ULift.{w} S] LocalizedModule.AtPrime q.asIdeal M :=
    { toFun := fun m => LocalizedModule.mkLinearMap q.asIdeal.primeCompl M (eM m)
      map_add' := fun m₁ m₂ => by simp
      map_smul' := fun s m =>
        (LocalizedModule.mkLinearMap q.asIdeal.primeCompl M).map_smul s.down (eM m) }
  exact ⟨f, IsLocalizedModule.of_ringEquiv (p := q.asIdeal.primeCompl) ULift.ringEquiv
    (fun _ => Iff.rfl)
    (LocalizedModule.mkLinearMap q.asIdeal.primeCompl M) f
    eM (AddEquiv.refl _) (fun _ _ => rfl) (fun _ _ => rfl) fun _ => rfl⟩

/-- Let `R → S` be of finite presentation, `M` a finite `S`-module and `q` a prime of `S` such that
`M_q` is flat over `R`. Then `M_q` is a finitely presented `S_q`-module. The rings and the module
may lie in different universes. -/
public theorem finitePresentationLocalizedModuleAtPrimeOfFlat
    (R : Type u) [CommRing R] (S : Type v) [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S] (M : Type w) [AddCommGroup M] [Module S M] [Module R M]
    [IsScalarTower R S M] [Module.Finite S M] (q : PrimeSpectrum S)
    (hq : Module.Flat R (LocalizedModule.AtPrime q.asIdeal M)) :
    Module.FinitePresentation (Localization.AtPrime q.asIdeal)
      (LocalizedModule.AtPrime q.asIdeal M) := by
  let eR : ULift.{max v w} R ≃+* R := ULift.ringEquiv
  let eS : ULift.{max u w} S ≃+* S := ULift.ringEquiv
  let eM : ULift.{max u v} M ≃+ M := (ULift.moduleEquiv (R := S) (M := M)).toAddEquiv
  have halg : ∀ r' : ULift.{max v w} R,
      algebraMap (ULift.{max v w} R) (ULift.{max u w} S) r'
        = eS.symm (algebraMap R S (eR r')) := fun _ => rfl
  have : Algebra.FinitePresentation (ULift.{max v w} R) (ULift.{max u w} S) :=
    Algebra.FinitePresentation.of_ringEquiv eR.symm eS.symm fun r => by
      rw [halg, eR.apply_symm_apply]
  have : Module.Finite (ULift.{max u w} S) (ULift.{max u v} M) :=
    Module.Finite.of_semilinearEquiv eS eM fun _ _ => rfl
  have : IsScalarTower (ULift.{max v w} R) (ULift.{max u w} S) (ULift.{max u v} M) :=
    IsScalarTower.of_algebraMap_smul fun r' m' =>
      congrArg ULift.up (IsScalarTower.algebraMap_smul S (eR r') (eM m'))
  let q' : PrimeSpectrum (ULift.{max u w} S) := PrimeSpectrum.comap eS.toRingHom q
  have : IsLocalization.AtPrime (Localization.AtPrime q.asIdeal) q'.asIdeal :=
    isLocalization_atPrime_ulift q
  have : IsScalarTower (ULift.{max u w} S) (Localization.AtPrime q.asIdeal)
      (LocalizedModule.AtPrime q.asIdeal M) :=
    IsScalarTower.of_algebraMap_smul fun s' n =>
      IsScalarTower.algebraMap_smul (Localization.AtPrime q.asIdeal) (eS s') n
  obtain ⟨f', _⟩ := exists_isLocalizedModule_atPrime_ulift.{w, max u v, v, max u w} (M := M) q
  have : IsScalarTower (ULift.{max v w} R) (ULift.{max u w} S)
      (LocalizedModule.AtPrime q.asIdeal M) :=
    IsScalarTower.of_algebraMap_smul fun r' n => IsScalarTower.algebraMap_smul S (eR r') n
  exact finitePresentation_isLocalizedModule_of_flat (ULift.{max v w} R)
    (ULift.{max u w} S) (ULift.{max u v} M) q' f'
    (Module.Flat.of_semilinearEquiv eR (AddEquiv.refl _) fun _ _ => rfl)

end ULift

/-- Let `R → S` be of finite presentation, where `R` has finitely many weakly associated primes, and
let `q` be a prime of `S` at which a finite `S`-module `M` is flat over `R`. Then there is a `g ∉ q`
such that `M_g` is of finite presentation over `S_g` and flat over `R`. -/
public theorem existsAwayFlatFinitePresentationOfFlatAtPrime
    (R : Type u) [CommRing R] (S : Type v) [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S] (M : Type w) [AddCommGroup M] [Module S M] [Module R M]
    [IsScalarTower R S M] [Module.Finite S M]
    (hR : (weaklyAssociatedPrimes R R).Finite) (q : PrimeSpectrum S)
    (hq : Module.Flat R (LocalizedModule.AtPrime q.asIdeal M)) :
    ∃ g ∉ q.asIdeal,
      Module.FinitePresentation (Localization.Away g) (LocalizedModule.Away g M) ∧
        Module.Flat R (LocalizedModule.Away g M) :=
  have := finitePresentationLocalizedModuleAtPrimeOfFlat R S M q hq
  Module.exists_finitePresentation_away_and_flat_away R S M hR q hq

end DCAG.Flatness

end
