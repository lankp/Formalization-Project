/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/DevissageProjectiveStages.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Localization.UniquePrimeOver
public import SchemeTheory.MoreOnFlatness.Flat.DevissageDecomposition

/-!
# Flatness along a complete dévissage

Let $S$ be an algebra of finite type over a local ring $R$ and let $N$ be a finite $S$-module with a
complete dévissage at a prime $\mathfrak q$ of $S$ over the closed point. If $N_{\mathfrak q}$ is
flat over $R$, then so are the modules of the dévissage at its primes, and $N$ is free over $R$ and,
if $S$ is of finite presentation, of finite presentation over $S$.

## Main results

* `Module.flat_localizedModule_congr`: flatness of a localization along a linear equivalence
* `Module.flat_localizedModule_atPrime_under_iff_of_unique_prime_over`,
  `Module.flat_localizedModule_compHom_iff`: flatness at a prime and at the only prime over it
* `Module.CompleteDevissage.flat_localizedModule_stage`,
  `Module.NonemptyCompleteDevissageAt.flat_localizedModule_stage`: flatness of the modules of the
  dévissage
* `Module.NonemptyCompleteDevissageAt.injective_alpha_of_flat`: the maps $α_i$ are injective
* `Module.CompleteDevissageAt.finitePresentation_of_flat`,
  `Module.CompleteDevissageAt.free_of_flat`: finite presentation over $S$ and freeness over $R$

## References

* [Stacks Project, Tag 05I4](https://stacks.math.columbia.edu/tag/05I4)
* [Stacks Project, Tag 05I3](https://stacks.math.columbia.edu/tag/05I3)
* [Stacks Project, Tag 00EA](https://stacks.math.columbia.edu/tag/00EA)
-/

@[expose] public section

open scoped DirectSum Pointwise

universe u v w

namespace Module

/-- For linearly equivalent modules, the localizations at a submonoid are flat over a base ring at
the same time. -/
theorem flat_localizedModule_congr {R A X Y : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower R A X]
    [AddCommGroup Y] [Module R Y] [Module A Y] [IsScalarTower R A Y]
    (S : Submonoid A) (e : X ≃ₗ[A] Y) :
    Module.Flat R (LocalizedModule S X) ↔ Module.Flat R (LocalizedModule S Y) :=
  Module.Flat.equiv_iff ((IsLocalizedModule.linearEquiv S (LocalizedModule.mkLinearMap S X)
    ((LocalizedModule.mkLinearMap S Y).comp e.toLinearMap)).restrictScalars R)

/-- Let `A → B` satisfy going up and let `q` be the only prime of `B` over a prime `p` of `A`. For a
`B`-module `X`, the localizations `X_p` and `X_q` are flat over a base ring at the same time. -/
theorem flat_localizedModule_atPrime_under_iff_of_unique_prime_over
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] [Algebra.HasGoingUp A B]
    (X : Type*) [AddCommGroup X] [Module R X] [Module A X] [Module B X]
    [IsScalarTower R A X] [IsScalarTower R B X] [IsScalarTower A B X]
    (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime] (hpq : q.under A = p)
    (huniq : ∀ q' : Ideal B, q'.IsPrime → q'.under A = p → q' = q) :
    Module.Flat R (LocalizedModule p.primeCompl X) ↔
      Module.Flat R (LocalizedModule q.primeCompl X) := by
  subst hpq
  have : q.LiesOver (q.under A) := ⟨rfl⟩
  have hloc : IsLocalization q.primeCompl
      (Localization (Algebra.algebraMapSubmonoid B (q.under A).primeCompl)) := by
    refine isLocalization_primeCompl_of_forall_eq (q.under A) q
      (fun q' hq' hq'o => huniq q' hq' (hq'o.over).symm) (Or.inl ?_)
    intro p₁ p₂ q₁ hp₁ hp₂ hq₁ hle hover
    have := hp₂
    have := hq₁
    have : q₁.LiesOver p₁ := ⟨hover.symm⟩
    obtain ⟨Q, hQle, hQ, hQo⟩ := Ideal.exists_ideal_ge_liesOver_of_le (p := p₁) (q := p₂) q₁ hle
    exact ⟨Q, hQ, hQle, (hQo.over).symm⟩
  set T := Algebra.algebraMapSubmonoid B (q.under A).primeCompl
  let f : X →ₗ[B] LocalizedModule T X := LocalizedModule.mkLinearMap T X
  have h1 : IsLocalizedModule (q.under A).primeCompl (f.restrictScalars A) :=
    IsLocalizedModule.restrictScalars (q.under A).primeCompl f
  have h2 : IsLocalizedModule q.primeCompl f :=
    (isLocalizedModule_iff_isBaseChange q.primeCompl (Localization T) f).mpr
      ((isLocalizedModule_iff_isBaseChange T (Localization T) f).mp inferInstance)
  exact (Module.Flat.equiv_iff ((IsLocalizedModule.linearEquiv (q.under A).primeCompl
      (LocalizedModule.mkLinearMap _ X) (f.restrictScalars A)).restrictScalars R)).trans
    (Module.Flat.equiv_iff ((IsLocalizedModule.linearEquiv q.primeCompl
      (LocalizedModule.mkLinearMap _ X) f).restrictScalars R)).symm

/-- Let `φ : A → B` be a finite homomorphism of `R`-algebras and let `q` be the only prime of `B`
over a prime `p` of `A`. For a `B`-module `X`, the localizations `X_p` and `X_q` are flat over `R`
at the same time. -/
theorem flat_localizedModule_compHom_iff {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (hφ : φ.toRingHom.Finite)
    (X : Type*) [AddCommGroup X] [Module B X] {p : Ideal A} [p.IsPrime] {q : Ideal B} [q.IsPrime]
    (hpq : q.comap φ.toRingHom = p)
    (huniq : ∀ q' : Ideal B, q'.IsPrime → q'.comap φ.toRingHom = p → q' = q) :
    letI : Module A X := Module.compHom X φ.toRingHom
    letI : Module R X := Module.compHom X (algebraMap R B)
    letI : IsScalarTower R A X := Module.isScalarTower_compHom R A B X φ
    letI : IsScalarTower R B X := .of_algebraMap_smul fun _ _ ↦ rfl
    Module.Flat R (LocalizedModule p.primeCompl X) ↔
      Module.Flat R (LocalizedModule q.primeCompl X) := by
  let : Module A X := Module.compHom X φ.toRingHom
  let : Module R X := Module.compHom X (algebraMap R B)
  have : IsScalarTower R A X := Module.isScalarTower_compHom R A B X φ
  have : IsScalarTower R B X := .of_algebraMap_smul fun _ _ ↦ rfl
  let : Algebra A B := φ.toRingHom.toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have : IsScalarTower A B X := ⟨fun a b x ↦ mul_smul (φ a) b x⟩
  have : Module.Finite A B := RingHom.finite_algebraMap.mp hφ
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite _ _
  exact flat_localizedModule_atPrime_under_iff_of_unique_prime_over X p q hpq huniq

namespace CompleteDevissage

variable {R : Type u} {S : Type v} {N : Type w} [CommRing R] [CommRing S] [Algebra R S]
  [Algebra.FiniteType R S] [AddCommGroup N] [Module S N] [Module.Finite S N]
  {r : Ideal R} [r.IsPrime]

/-- Let `P` be a prime of `A 0` over a prime `q` of `S` that is the only prime over a prime `p` of
`B 0`. If `N_q` is flat over `R`, then `M 0` is flat over `R` at `p`. -/
private theorem flat_localizedModule_stage_zero [Module R N] [IsScalarTower R S N]
    (D : CompleteDevissage R S N r) (q : Ideal S) [q.IsPrime] {p : Ideal (D.B 0)} [p.IsPrime]
    {P : Ideal (D.A 0)} [P.IsPrime] (hP_under : P.comap (D.toLeft 0).toRingHom = p)
    (hP_uniq : ∀ P' : Ideal (D.A 0), P'.IsPrime → P'.comap (D.toLeft 0).toRingHom = p → P' = P)
    (h_initial : P.comap D.toA₀.toRingHom = q)
    (hflat : Module.Flat R (LocalizedModule q.primeCompl N)) :
    letI : Module (D.B 0) (D.M 0) := Module.compHom (D.M 0) (D.toLeft 0).toRingHom
    letI : Module R (D.M 0) := Module.compHom (D.M 0) (algebraMap R (D.A 0))
    letI : IsScalarTower R (D.B 0) (D.M 0) :=
      Module.isScalarTower_compHom R (D.B 0) (D.A 0) (D.M 0) (D.toLeft 0)
    Module.Flat R (LocalizedModule p.primeCompl (D.M 0)) := by
  let : Module S (D.M 0) := Module.compHom (D.M 0) D.toA₀.toRingHom
  let : Module R (D.M 0) := Module.compHom (D.M 0) (algebraMap R (D.A 0))
  have : IsScalarTower R S (D.M 0) := Module.isScalarTower_compHom R S (D.A 0) (D.M 0) D.toA₀
  have : IsScalarTower R (D.A 0) (D.M 0) := .of_algebraMap_smul fun _ _ ↦ rfl
  refine (flat_localizedModule_compHom_iff (D.toLeft 0) (D.left_finite 0) (D.M 0) hP_under
    hP_uniq).mpr ((flat_localizedModule_compHom_iff D.toA₀
      (RingHom.Finite.of_surjective _ D.initial_surjective) (D.M 0) h_initial fun P' _ h ↦ ?_).mp
    ((flat_localizedModule_congr q.primeCompl D.initialEquiv).mp hflat))
  exact Ideal.comap_injective_of_surjective _ D.initial_surjective (h.trans h_initial.symm)

/-- Let `R` be local and let a complete dévissage of `N` over the maximal ideal be given, with
algebras `B i` projective over `R`. Let primes `p i` of `B i` over the maximal ideal and primes
`P i` of `A i` be given such that `P i` is the only prime over `p i`, `P 0` lies over a prime `q` of
`S` and `P (i + 1)` lies over `p i`. If `N_q` is flat over `R`, then `M i` is flat over `R` at
`p i`. -/
theorem flat_localizedModule_stage [IsLocalRing R] [Module R N] [IsScalarTower R S N]
    (D : CompleteDevissage R S N r) (hr : r = IsLocalRing.maximalIdeal R)
    (hproj : ∀ i, Module.Projective R (D.B i))
    (q : Ideal S) [q.IsPrime]
    (p : ∀ i, Ideal (D.B i)) (hp : ∀ i, (p i).IsPrime)
    (hp_under : ∀ i, (p i).comap (algebraMap R (D.B i)) = IsLocalRing.maximalIdeal R)
    (P : ∀ i, Ideal (D.A i)) (hP : ∀ i, (P i).IsPrime)
    (hP_under : ∀ i, (P i).comap (D.toLeft i).toRingHom = p i)
    (hP_uniq : ∀ i (P' : Ideal (D.A i)), P'.IsPrime →
      P'.comap (D.toLeft i).toRingHom = p i → P' = P i)
    (h_initial : (P 0).comap D.toA₀.toRingHom = q)
    (h_transition : ∀ j : Fin D.stepCount,
      (P j.succ).comap (D.toRight j).toRingHom = p j.castSucc)
    (hflat : Module.Flat R (LocalizedModule q.primeCompl N))
    (i : Fin (D.stepCount + 1)) :
    letI : Module (D.B i) (D.M i) := Module.compHom (D.M i) (D.toLeft i).toRingHom
    letI : Module R (D.M i) := Module.compHom (D.M i) (algebraMap R (D.A i))
    letI : IsScalarTower R (D.B i) (D.M i) :=
      Module.isScalarTower_compHom R (D.B i) (D.A i) (D.M i) (D.toLeft i)
    Module.Flat R (LocalizedModule (p i).primeCompl (D.M i)) := by
  subst hr
  have := hp
  have := hP
  induction i using Fin.induction with
  | zero => exact D.flat_localizedModule_stage_zero q (hP_under 0) (hP_uniq 0) h_initial hflat
  | succ j ih =>
    let : Module (D.B j.castSucc) (D.M j.castSucc) :=
      Module.compHom (D.M j.castSucc) (D.toLeft j.castSucc).toRingHom
    let : Module R (D.M j.castSucc) := Module.compHom _ (algebraMap R (D.A j.castSucc))
    have : IsScalarTower R (D.B j.castSucc) (D.M j.castSucc) :=
      Module.isScalarTower_compHom R _ (D.A j.castSucc) _ (D.toLeft j.castSucc)
    have := D.finite_lowerAlgebra_stageModule j.castSucc
    have := hproj j.castSucc
    have : (Algebra.closedFiberIdeal R (D.B j.castSucc)).IsPrime := D.map_isPrime j.castSucc
    have hcoker := flat_localizedModule_coker_of_flat_localizedModule_of_projective_finsupp
      R (D.B j.castSucc) (p j.castSucc) (hp_under j.castSucc) (D.M j.castSucc)
      (D.multiplicity j.castSucc) (D.alpha j.castSucc) (D.fiber_bijective j.castSucc) ih
    let : Module (D.B j.castSucc) (D.M j.succ) :=
      Module.compHom (D.M j.succ) (D.toRight j).toRingHom
    let : Module R (D.M j.succ) := Module.compHom (D.M j.succ) (algebraMap R (D.A j.succ))
    have : IsScalarTower R (D.B j.castSucc) (D.M j.succ) :=
      Module.isScalarTower_compHom R (D.B j.castSucc) (D.A j.succ) (D.M j.succ) (D.toRight j)
    refine (flat_localizedModule_compHom_iff (D.toLeft j.succ) (D.left_finite j.succ) (D.M j.succ)
      (hP_under j.succ) (hP_uniq j.succ)).mpr ((flat_localizedModule_compHom_iff (D.toRight j)
        (RingHom.Finite.of_surjective _ (D.transition_surjective j)) (D.M j.succ) (h_transition j)
        fun P' _ h ↦ ?_).mp
      ((flat_localizedModule_congr (p j.castSucc).primeCompl (D.cokerEquiv j)).mp hcoker))
    exact Ideal.comap_injective_of_surjective _ (D.transition_surjective j)
      (h.trans (h_transition j).symm)

end CompleteDevissage

namespace NonemptyCompleteDevissageAt

variable {R : Type u} {S : Type v} {N : Type w} [CommRing R] [CommRing S] [Algebra R S]
  [Algebra.FiniteType R S] [AddCommGroup N] [Module S N] [Module.Finite S N]
  {q : Ideal S} [q.IsPrime]

/-- Let `R` be local and let a nonempty complete dévissage of `N` at a prime `q` over the maximal
ideal be given, with algebras `B i` projective over `R`. If `N_q` is flat over `R`, then the modules
`M i` are flat over `R` at the primes of the dévissage. -/
theorem flat_localizedModule_stage [IsLocalRing R] [Module R N] [IsScalarTower R S N]
    (E : NonemptyCompleteDevissageAt R S N q)
    (hq : q.under R = IsLocalRing.maximalIdeal R)
    (hproj : ∀ i, Module.Projective R (E.toCompleteDevissage.B i))
    (hflat : Module.Flat R (LocalizedModule q.primeCompl N))
    (i : Fin (E.toCompleteDevissage.stepCount + 1)) :
    letI : Module (E.toCompleteDevissage.B i) (E.toCompleteDevissage.M i) :=
      Module.compHom (E.toCompleteDevissage.M i) (E.toCompleteDevissage.toLeft i).toRingHom
    letI : Module R (E.toCompleteDevissage.M i) :=
      Module.compHom (E.toCompleteDevissage.M i)
        (algebraMap R (E.toCompleteDevissage.A i))
    letI : IsScalarTower R (E.toCompleteDevissage.B i) (E.toCompleteDevissage.M i) :=
      Module.isScalarTower_compHom R (E.toCompleteDevissage.B i)
        (E.toCompleteDevissage.A i) (E.toCompleteDevissage.M i)
        (E.toCompleteDevissage.toLeft i)
    Module.Flat R (LocalizedModule (E.lowerPrime i).primeCompl (E.toCompleteDevissage.M i)) :=
  CompleteDevissage.flat_localizedModule_stage E.toCompleteDevissage hq hproj q
    E.lowerPrime E.lowerPrime_isPrime (fun j => ((E.lowerPrime_liesOver j).over).symm.trans hq)
    E.upperPrime E.upperPrime_isPrime E.upperPrime_under E.upperPrime_unique
    E.initial_under E.transition_under hflat i

/-- Let `R` be local and let a nonempty complete dévissage of `N` at a prime `q` over the maximal
ideal be given, with algebras `B i` projective over `R`. If `N_q` is flat over `R`, then the maps
`alpha i` are injective. -/
theorem injective_alpha_of_flat [IsLocalRing R] [Module R N] [IsScalarTower R S N]
    (E : NonemptyCompleteDevissageAt R S N q)
    (hq : q.under R = IsLocalRing.maximalIdeal R)
    (hproj : ∀ i, Module.Projective R (E.toCompleteDevissage.B i))
    (hflat : Module.Flat R (LocalizedModule q.primeCompl N))
    (i : Fin (E.toCompleteDevissage.stepCount + 1)) :
    letI : Module (E.toCompleteDevissage.B i) (E.toCompleteDevissage.M i) :=
      Module.compHom (E.toCompleteDevissage.M i) (E.toCompleteDevissage.toLeft i).toRingHom
    Function.Injective (E.toCompleteDevissage.alpha i) :=
  E.injective_alpha hq hproj (E.flat_localizedModule_stage hq hproj hflat) i

end NonemptyCompleteDevissageAt

namespace CompleteDevissageAt

variable {R : Type u} {S : Type v} {N : Type w} [CommRing R] [CommRing S] [Algebra R S]
  [Algebra.FiniteType R S] [AddCommGroup N] [Module S N] [Module.Finite S N]
  {q : Ideal S} [q.IsPrime]

/-- The algebras `B i` of a complete dévissage at a prime are projective over the base. -/
theorem projective_lowerAlgebra
    (D : CompleteDevissageAt R S N q) (i : Fin D.length) :
    Module.Projective R (D.lowerAlgebra i) := by
  cases D with
  | empty hN => exact Fin.elim0 i
  | nonempty E => exact CompleteDevissage.projective_lowerAlgebra E.toCompleteDevissage i

/-- If `N_q` is flat over the local ring `R`, then the maps `alpha i` are injective. -/
private theorem injective_alpha_of_flat [IsLocalRing R] [Module R N] [IsScalarTower R S N]
    (D : CompleteDevissageAt R S N q) (hq : q.under R = IsLocalRing.maximalIdeal R)
    (hflat : Module.Flat R (LocalizedModule q.primeCompl N))
    (E : NonemptyCompleteDevissageAt R S N q) (_hE : D = .nonempty E)
    (i : Fin (E.toCompleteDevissage.stepCount + 1)) :
    letI : Module (E.toCompleteDevissage.B i) (E.toCompleteDevissage.M i) :=
      Module.compHom (E.toCompleteDevissage.M i) (E.toCompleteDevissage.toLeft i).toRingHom
    Function.Injective (E.toCompleteDevissage.alpha i) :=
  E.injective_alpha_of_flat hq (projective_lowerAlgebra (.nonempty E)) hflat i

/-- Let `R` be local, let `S` be of finite presentation over `R` and let `N` have a complete
dévissage at a prime `q` over the maximal ideal. If `N_q` is flat over `R`, then `N` is of finite
presentation over `S`. -/
theorem finitePresentation_of_flat [IsLocalRing R] [Module R N] [IsScalarTower R S N]
    [Algebra.FinitePresentation R S]
    (D : CompleteDevissageAt R S N q) (hq : q.under R = IsLocalRing.maximalIdeal R)
    (hflat : Module.Flat R (LocalizedModule q.primeCompl N)) :
    Module.FinitePresentation S N :=
  D.finitePresentation (injective_alpha_of_flat D hq hflat)

/-- Let `R` be local and let `N` have a complete dévissage at a prime `q` over the maximal ideal. If
`N_q` is flat over `R`, then `N` is free over `R`. -/
theorem free_of_flat [IsLocalRing R] [Module R N] [IsScalarTower R S N]
    (D : CompleteDevissageAt R S N q) (hq : q.under R = IsLocalRing.maximalIdeal R)
    (hflat : Module.Flat R (LocalizedModule q.primeCompl N)) :
    Module.Free R N :=
  D.free (injective_alpha_of_flat D hq hflat) (projective_lowerAlgebra D)

end CompleteDevissageAt

end Module

end
