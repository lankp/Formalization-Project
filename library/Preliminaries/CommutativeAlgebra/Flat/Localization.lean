/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/Localization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.Localization
import Preliminaries.Tags.StacksAttribute

/-!
# Flatness and localization

Let `S` be a submonoid of `R` and let `M` be an `R`-module.

## Main results

* `flat_iff_flat_localization`: an `S⁻¹R`-module is flat over `R` if and only if it is flat over
  `S⁻¹R`.
* `flat_iff_forall_flat_atPrime`, `flat_iff_flat_localizedModule_atMaximal`: `M` is flat if and only
  if `M_𝔭` is flat over `R_𝔭` for all prime ideals, or for all maximal ideals.

If `M` is a module over an `R`-algebra `A` and `M_𝔮` is flat over `R_𝔭`, `𝔭 = R ∩ 𝔮`, for all
maximal ideals `𝔮` of `A`, then `M` is flat over `R`.

## References

* [Stacks Project, Tag 00HT](https://stacks.math.columbia.edu/tag/00HT)
-/

@[expose] public section

open Module

/-- For an `S⁻¹R`-module `M`, flatness over `R` is equivalent to flatness over `S⁻¹R`. -/
@[stacks 00HT "part2", sga "1 IV 1.2" "(i) 2nd assertion"]
theorem flat_iff_flat_localization
    {R : Type*} [CommRing R] (S : Submonoid R)
    (Rs : Type*) [CommRing Rs] [Algebra R Rs] [IsLocalization S Rs]
    (M : Type*) [AddCommGroup M] [Module R M] [Module Rs M] [IsScalarTower R Rs M] :
    Module.Flat R M ↔ Module.Flat Rs M :=
  (Module.flat_iff_of_isLocalization Rs S M).symm

/-- If `M_𝔭` is flat over `R_𝔭` for a prime `𝔭`, then `M_𝔭` is flat over `R`. -/
private theorem flat_localizedModule_atPrime_of_flat
    {R : Type*} [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]
    (P : Ideal R) [P.IsPrime]
    (h : Module.Flat (Localization.AtPrime P) (LocalizedModule.AtPrime P M)) :
    Module.Flat R (LocalizedModule.AtPrime P M) :=
  (Module.flat_iff_of_isLocalization (S := Localization.AtPrime P)
    P.primeCompl (LocalizedModule.AtPrime P M)).mp h

/-- `M` is flat over `R` if and only if `M_𝔭` is flat over `R_𝔭` for every prime `𝔭` of `R`. See
also [SGA, 1 IV 1.2]. -/
@[stacks 00HT "part3"]
theorem flat_iff_forall_flat_atPrime
    {R : Type*} [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] :
    Module.Flat R M ↔
      ∀ (P : Ideal R) (_ : P.IsPrime),
        Module.Flat (Localization.AtPrime P) (LocalizedModule.AtPrime P M) := by
  refine ⟨fun _ P _ ↦ Module.Flat.localizedModule (S := P.primeCompl), fun h ↦ ?_⟩
  refine Module.flat_of_localized_maximal M fun P hP ↦ ?_
  have : P.IsPrime := hP.isPrime
  exact flat_localizedModule_atPrime_of_flat M P (h P this)

/-- `M` is flat over `R` if and only if `M_𝔪` is flat over `R_𝔪` for every maximal ideal `𝔪` of
`R`. See also [SGA, 1 IV 1.2]. -/
@[stacks 00HT "part4"]
theorem flat_iff_flat_localizedModule_atMaximal
    {R : Type*} [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] :
    Module.Flat R M ↔
      ∀ (m : Ideal R) (_ : m.IsMaximal),
        haveI : m.IsPrime := Ideal.IsMaximal.isPrime ‹_›
        Module.Flat (Localization.AtPrime m) (LocalizedModule.AtPrime m M) := by
  refine ⟨fun _ m hm ↦ ?_, fun h ↦ Module.flat_of_localized_maximal M ?_⟩
  · have : m.IsPrime := hm.isPrime
    exact Module.Flat.localizedModule (S := m.primeCompl)
  · intro m hm
    have : m.IsPrime := hm.isPrime
    exact flat_localizedModule_atPrime_of_flat M m (h m hm)
