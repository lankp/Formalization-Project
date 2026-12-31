/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/NormalizedClosedPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.Normalized
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The dimension function of an upper shriek at a maximal ideal

Let `f : R → A` be a homomorphism of finite type of Noetherian rings, `K` a dualizing complex of
`R`, and `m` a maximal ideal of `A` over the prime `q` of `R`.  Then the dimension function of
`f^!(K)` at `m` is that of `K` at `q`.  For `R` local, `q` maximal and `K` normalized this is
[Stacks, Tag 0E9N].

## Main results

In the namespace `Dualizing`:

* `ringKrullDim_localizationAtPrime_mvPolynomial_of_isMaximal`: the dimension of `R[x_1, …, x_n]_m`
  is `ht(q) + n`.
* `PolynomialPresentation.dualizingDimension_derivedExtension_of_isMaximal`: the case of a
  polynomial algebra.
* `PolynomialPresentation.dualizingDimension_upperShriekFunctor_of_isMaximal`: the dimension
  function of `f^!(K)`.

## References

* [Stacks Project, Tag 0E9N](https://stacks.math.columbia.edu/tag/0E9N)
-/

@[expose] public section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- The ideal `mR_q[x_1, …, x_n]` lies over the maximal ideal of `R_q`, if it is a maximal ideal and
`m` an ideal of `R[x_1, …, x_n]` over `q`. -/
private theorem comap_map_localizationAtPrime_eq_maximalIdeal {R : Type u} [CommRing R] (n : ℕ)
    (q : Ideal R) [q.IsPrime] (m : Ideal (MvPolynomial (Fin n) R))
    (hlies : m.comap (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) = q)
    (hm : (m.map (MvPolynomial.map (σ := Fin n)
      (algebraMap R (Localization.AtPrime q)))).IsMaximal) :
    (m.map (MvPolynomial.map (algebraMap R (Localization.AtPrime q)))).comap
      (MvPolynomial.C : Localization.AtPrime q →+*
        MvPolynomial (Fin n) (Localization.AtPrime q)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime q) := by
  refine ((IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime q)).eq_of_le
    (Ideal.comap_isPrime _ _).ne_top ?_).symm
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q (Localization.AtPrime q),
    Ideal.map_le_iff_le_comap]
  intro r hr
  change MvPolynomial.C (algebraMap R (Localization.AtPrime q) r) ∈
    m.map (MvPolynomial.map (algebraMap R (Localization.AtPrime q)))
  rw [← MvPolynomial.map_C (algebraMap R (Localization.AtPrime q)) r]
  exact Ideal.mem_map_of_mem _ (show r ∈ m.comap MvPolynomial.C from hlies ▸ hr)

/-- **The dimension of a polynomial ring at a maximal ideal**: for a maximal ideal `m` of
`R[x_1, …, x_n]` over the prime `q` of the Noetherian ring `R`, of height `d`, the dimension of
`R[x_1, …, x_n]_m` is `d + n`.  See also [EGA IV, 5.5.3] and [EGA IV, 10.7.3]. -/
theorem ringKrullDim_localizationAtPrime_mvPolynomial_of_isMaximal
    {R : Type u} [CommRing R] [IsNoetherianRing R] (n : ℕ) (q : Ideal R) [q.IsPrime]
    (m : Ideal (MvPolynomial (Fin n) R)) [m.IsMaximal]
    (hlies : m.comap (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) = q)
    (d : ℕ) (hd : q.height = (d : ℕ∞)) :
    ringKrullDim (Localization.AtPrime m) = ((d + n : ℕ) : WithBot ℕ∞) := by
  let Rq := Localization.AtPrime q
  have : IsNoetherianRing Rq := IsLocalization.isNoetherianRing q.primeCompl Rq inferInstance
  let := MvPolynomial.algebraMvPolynomial (σ := Fin n) (R := R) (S := Rq)
  let Mq : Submonoid (MvPolynomial (Fin n) R) := q.primeCompl.map MvPolynomial.C
  have : IsLocalization Mq (MvPolynomial (Fin n) Rq) := MvPolynomial.isLocalization _ _
  have hdisj : Disjoint (Mq : Set (MvPolynomial (Fin n) R))
      (m : Set (MvPolynomial (Fin n) R)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ hm
    exact hr (hlies ▸ (show r ∈ m.comap MvPolynomial.C from hm))
  let m' := m.map (algebraMap (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) Rq))
  have hm' : m'.IsMaximal := IsLocalization.isMaximal_of_isMaximal_disjoint Mq _ m hdisj
  have hheight : m'.height = m.height := IsLocalization.height_map_of_disjoint Mq m hdisj
  have hcomap : m'.comap (MvPolynomial.C : Rq →+* MvPolynomial (Fin n) Rq) =
      IsLocalRing.maximalIdeal Rq :=
    comap_map_localizationAtPrime_eq_maximalIdeal n q m hlies hm'
  have hdq : (IsLocalRing.maximalIdeal Rq).height = (d : ℕ∞) := by
    rwa [← IsLocalization.height_under q.primeCompl (IsLocalRing.maximalIdeal Rq),
      IsLocalization.AtPrime.under_maximalIdeal Rq q]
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m), ← hheight,
    ← IsLocalization.AtPrime.ringKrullDim_eq_height m' (Localization.AtPrime m')]
  exact ringKrullDim_localizationAtPrime_mvPolynomial_of_comap_isMaximal n
    (IsLocalRing.maximalIdeal Rq) m' hcomap d hdq

/-- For a prime `m` of the polynomial algebra `P` of a presentation over the prime `q` of `R`, the
ring `P_m` is faithfully flat over `R_q`. -/
private theorem PolynomialPresentation.faithfullyFlat_localRingHom
    {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A}
    (p : PolynomialPresentation f) (q : Ideal R) [q.IsPrime] (m : Ideal p.Poly) [m.IsPrime]
    (hlies : m.comap (MvPolynomial.C : R →+* p.Poly) = q) :
    letI := (Localization.localRingHom q m (MvPolynomial.C : R →+* p.Poly) hlies.symm).toAlgebra
    Module.FaithfullyFlat (Localization.AtPrime q) (Localization.AtPrime m) := by
  set g := Localization.localRingHom q m (MvPolynomial.C : R →+* p.Poly) hlies.symm
  have : IsLocalHom g := Localization.isLocalHom_localRingHom q m _ hlies.symm
  let := g.toAlgebra
  have : Module.Flat p.Poly (Localization.AtPrime m) := IsLocalization.flat _ m.primeCompl
  have hflat : Module.Flat R (Localization.AtPrime m) := Module.Flat.trans R p.Poly _
  have : IsScalarTower R (Localization.AtPrime q) (Localization.AtPrime m) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      change _ = g (algebraMap R _ r)
      rw [Localization.localRingHom_to_map,
        IsScalarTower.algebraMap_apply R p.Poly (Localization.AtPrime m),
        MvPolynomial.algebraMap_eq]
  have : Module.Flat (Localization.AtPrime q) (Localization.AtPrime m) :=
    (Module.flat_iff_of_isLocalization _ q.primeCompl (M := Localization.AtPrime m)).mpr hflat
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

/-- `Hⁱ((K ⊗_R^L P)_m) ≅ Hⁱ(K_q) ⊗_{R_q} P_m` for a prime `m` of the polynomial algebra `P` of a
presentation over the prime `q` of `R`. -/
private noncomputable def PolynomialPresentation.homologyDerivedExtensionLocalizationIso
    {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A}
    (p : PolynomialPresentation f) (q : Ideal R) [q.IsPrime] (m : Ideal p.Poly) [m.IsPrime]
    (hlies : m.comap (MvPolynomial.C : R →+* p.Poly) = q)
    (K : DerivedCategory (ModuleCat.{u} R)) (i : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} (Localization.AtPrime m)) i).obj
        ((DCAG.PseudoCoherence.derivedExtensionScalars
          (algebraMap p.Poly (Localization.AtPrime m))).obj (p.derivedExtension.{u, u}.obj K)) ≅
      (ModuleCat.extendScalars
          (Localization.localRingHom q m (MvPolynomial.C : R →+* p.Poly) hlies.symm)).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} (Localization.AtPrime q)) i).obj
          ((DCAG.PseudoCoherence.derivedExtensionScalars
            (algebraMap R (Localization.AtPrime q))).obj K)) := by
  set g := Localization.localRingHom q m (MvPolynomial.C : R →+* p.Poly) hlies.symm
  have hg : algebraMap R (Localization.AtPrime m) =
      g.comp (algebraMap R (Localization.AtPrime q)) :=
    RingHom.ext fun r ↦ (Localization.localRingHom_to_map q m _ hlies.symm r).symm
  refine p.homologyDerivedExtensionAtPrimeIso m K i ≪≫ ?_
  refine eqToIso (congrArg (fun φ ↦ (ModuleCat.extendScalars φ).obj
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K)) hg) ≪≫ ?_
  refine (ModuleCat.extendScalarsComp (algebraMap R (Localization.AtPrime q)) g).app _ ≪≫ ?_
  exact (ModuleCat.extendScalars g).mapIso (derivedExtensionScalarsHomologyObjIso _
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ q.primeCompl)) K i).symm

/-- **The dimension function of `K ⊗_R^L P` at a maximal ideal `m` over the prime `q` of `R` is that
of `K` at `q` minus `n`**, for a dualizing complex `K` of the Noetherian ring `R` and the polynomial
algebra `P` in `n` variables of a presentation. -/
theorem PolynomialPresentation.dualizingDimension_derivedExtension_of_isMaximal
    {R A : Type u} [CommRing R] [CommRing A] [IsNoetherianRing R] {f : R →+* A}
    (p : PolynomialPresentation f) (q : Ideal R) [q.IsPrime] (m : Ideal p.Poly) [m.IsMaximal]
    (hlies : m.comap (MvPolynomial.C : R →+* p.Poly) = q)
    (K : DerivedCategory (ModuleCat.{u} R)) (hK : IsDualizingComplex K) :
    dualizingDimension.{u, u} (p.derivedExtension.{u, u}.obj K)
        (⟨m, inferInstance⟩ : PrimeSpectrum p.Poly) =
      dualizingDimension.{u, u} K (⟨q, inferInstance⟩ : PrimeSpectrum R) -
        (p.variableCount : ℤ) := by
  let δ := dualizingDimension.{u, u} K (⟨q, inferInstance⟩ : PrimeSpectrum R)
  let Rq := Localization.AtPrime q
  let Pm := Localization.AtPrime m
  have : IsNoetherianRing Rq := IsLocalization.isNoetherianRing q.primeCompl Rq inferInstance
  have : IsNoetherianRing Pm := IsLocalization.isNoetherianRing m.primeCompl Pm inferInstance
  obtain ⟨d, hd⟩ := DCAG.RegularLocalRing.KernelRegularity.exists_natCast_eq_ringKrullDim Rq
  have hqheight : q.height = (d : ℕ∞) := by
    have h := IsLocalization.AtPrime.ringKrullDim_eq_height q Rq
    rw [hd] at h
    exact_mod_cast h.symm
  have hL : IsDualizingComplex (p.derivedExtension.{u, u}.obj K) :=
    mvPolynomialBaseChange_isDualizingComplex p.variableCount K hK
  let g : Rq →+* Pm := Localization.localRingHom q m (MvPolynomial.C : R →+* p.Poly) hlies.symm
  let := g.toAlgebra
  have : Module.FaithfullyFlat Rq Pm := p.faithfullyFlat_localRingHom q m hlies
  let M := (DCAG.PseudoCoherence.derivedExtensionScalars (algebraMap R Rq)).obj K
  let L := (DCAG.PseudoCoherence.derivedExtensionScalars (algebraMap p.Poly Pm)).obj
    (p.derivedExtension.{u, u}.obj K)
  have hnorm : IsNormalizedDualizingComplex.{u, u} (L⟦-δ⟧⟦(p.variableCount : ℤ)⟧) :=
    isNormalizedDualizingComplex_shift_of_homologyIso d p.variableCount hd
      (ringKrullDim_localizationAtPrime_mvPolynomial_of_isMaximal p.variableCount q m hlies d
        hqheight) (M⟦-δ⟧) (dualizingDimension_spec.{u, u} K hK ⟨q, inferInstance⟩) (L⟦-δ⟧)
      (isDualizingComplex_shift _ (isDualizingComplex_localization m.primeCompl _ hL) (-δ))
      fun i ↦ homologyShiftIso.{u} L (-δ) i ≪≫
        p.homologyDerivedExtensionLocalizationIso q m hlies K (-δ + i) ≪≫
        (ModuleCat.extendScalars g).mapIso (homologyShiftIso.{u} M (-δ) i).symm
  refine ((dualizingDimension_eq_iff.{u, u} _ hL (⟨m, inferInstance⟩ : PrimeSpectrum p.Poly)
    _).mp ((isNormalizedDualizingComplex_congr.{u, u} ?_).mp hnorm)).symm
  exact ((shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} Pm)) (-δ) (p.variableCount : ℤ)
    (-(δ - p.variableCount)) (by lia)).app L).symm

/-- **The dimension function of `f^!(K)` at a maximal ideal `m` of `A` is that of `K` at the prime
`q = m ∩ R`**, for a homomorphism `f : R → A` of finite type of Noetherian rings and a dualizing
complex `K` of `R`. -/
theorem PolynomialPresentation.dualizingDimension_upperShriekFunctor_of_isMaximal
    {R A : Type u} [CommRing R] [CommRing A] [IsNoetherianRing R] [IsNoetherianRing A]
    {f : R →+* A} (p : PolynomialPresentation f) (m : Ideal A) [m.IsMaximal] (q : Ideal R)
    [q.IsPrime] (hlies : m.comap f = q)
    (K : DerivedCategory (ModuleCat.{u} R)) (hK : IsDualizingComplex K) :
    dualizingDimension.{u, u} (p.upperShriekFunctor.{u, u}.obj K)
        (⟨m, inferInstance⟩ : PrimeSpectrum A) =
      dualizingDimension.{u, u} K (⟨q, inferInstance⟩ : PrimeSpectrum R) := by
  have hm' : (m.comap p.toRingHom).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ p.surjective
  have hlies' : (m.comap p.toRingHom).comap (MvPolynomial.C : R →+* p.Poly) = q := by
    rwa [Ideal.comap_comap, p.commutes]
  have hL : IsDualizingComplex (p.derivedExtension.{u, u}.obj K) :=
    mvPolynomialBaseChange_isDualizingComplex p.variableCount K hK
  have hZ : IsDualizingComplex
      ((derivedHom.{u, u} p.toRingHom).obj (p.derivedExtension.{u, u}.obj K)) :=
    isDualizingComplex_derivedHom_of_finite.{u, u} p.toRingHom p.finite_toRingHom _ hL
  rw [p.upperShriekFunctor_obj.{u, u} K,
    dualizingDimension_shift.{u} _ hZ (⟨m, inferInstance⟩ : PrimeSpectrum A)
      (p.variableCount : ℤ),
    dualizingDimension_derivedHom_of_surjective.{u, u} p.toRingHom p.surjective
      (p.derivedExtension.{u, u}.obj K) hL (⟨m, inferInstance⟩ : PrimeSpectrum A)]
  change dualizingDimension.{u, u} (p.derivedExtension.{u, u}.obj K)
      (⟨m.comap p.toRingHom, inferInstance⟩ : PrimeSpectrum p.Poly) + _ = _
  rw [p.dualizingDimension_derivedExtension_of_isMaximal q (m.comap p.toRingHom) hlies' K hK]
  ring

end Dualizing

end
