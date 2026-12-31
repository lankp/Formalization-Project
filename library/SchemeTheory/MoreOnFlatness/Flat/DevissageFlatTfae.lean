/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/DevissageFlatTfae.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Etale.Weakly
public import Preliminaries.CommutativeAlgebra.Flat.FlatAtPointCriteria
public import Preliminaries.CommutativeAlgebra.Flat.ShortExact
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyExact
public import Preliminaries.CommutativeAlgebra.Module.Localization.UniversalInjectivity
public import Preliminaries.SitesAndSheaves.Density
public import SchemeTheory.EtaleCohomology.GaloisActionStalks.Basic
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.EtaleCohomology.PullbackStalk.SitePoint
public import SchemeTheory.MoreOnFlatness.Flat.CompleteDevissageStep
public import SchemeTheory.MoreOnMorphisms.ReducedFibreFromSmoothLocus
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers
public import SchemeTheory.TopologiesOnSchemes.Etale.Precoverage

/-!
# Flatness and maps from a finite free module

Let $R$ be a local ring with maximal ideal $\mathfrak m$ and let $S$ be a flat $R$-algebra that is
projective as a module and such that $\mathfrak p = \mathfrak m S$ is prime. Let $\mathfrak q$ be a
prime of $S$ over $\mathfrak m$ and let $N$ be a finite $S$-module. For a map $α : S^{\oplus r} → N$
that is an isomorphism over $κ(\mathfrak p)$, the flatness of $N_{\mathfrak q}$ over $R$ is
equivalent to conditions on $α$ and its cokernel.

## Main results

* `Module.flat_localizedModule_tfae_of_projective`: the equivalent conditions
* `Module.injective_of_flat_localizedModule_of_projective`: if $N_{\mathfrak q}$ is flat, then $α$
  is injective
* `Module.injective_of_flat_localizedModule_of_projective_finsupp`,
  `Module.flat_localizedModule_coker_of_flat_localizedModule_of_projective_finsupp`: if
  $N_{\mathfrak q}$ is flat, then $α$ is injective and its cokernel is flat at $\mathfrak q$, for
  `Fin r →₀ S`

## References

* [Stacks Project, Tag 05I3](https://stacks.math.columbia.edu/tag/05I3)
-/

@[expose] public section

open scoped TensorProduct

universe u w

namespace Module

/-- If `N_q` is flat over `R`, then `α` is universally injective over `R`. -/
private theorem universallyInjective_of_flat_localizedModule
    {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R] [Algebra R S]
    [Module.Projective R S]
    [(Algebra.closedFiberIdeal R S).IsPrime]
    {q : Ideal S} [q.IsPrime] (hpq : Algebra.closedFiberIdeal R S ≤ q)
    {N : Type w} [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    {r : ℕ} {alpha : (Fin r → S) →ₗ[S] N}
    (halpha : Function.Injective (alpha.rTensor (Algebra.closedFiberIdeal R S).ResidueField))
    [Module.Flat R (LocalizedModule q.primeCompl N)] :
    DCAG.UniversalInjectivity.LocalizationCriteria.UniversallyInjective.{max u w}
      (alpha.restrictScalars R) := by
  have : Module.Projective R (Fin r → S) :=
    .of_equiv' (DFinsupp.linearEquivFunOnFintype : (Π₀ _ : Fin r, S) ≃ₗ[R] (Fin r → S))
  intro Q _ _
  have h := Flat.rTensor_injective_of_projective_of_injective_mapQ_maximalIdeal
    (((LocalizedModule.mkLinearMap q.primeCompl N).comp alpha).restrictScalars R)
    (mapQ_injective_of_residue_injective R S _ q rfl hpq N r alpha halpha) Q
  rw [LinearMap.restrictScalars_comp, LinearMap.rTensor_comp, LinearMap.coe_comp] at h
  exact h.of_comp

/-- If `α` is injective after localization at `𝔪 S`, then it is injective. -/
private theorem injective_of_injective_localizedModule_map
    {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R] [Algebra R S]
    [Module.Flat R S] [Module.Projective R S]
    [(Algebra.closedFiberIdeal R S).IsPrime]
    {N : Type w} [AddCommGroup N] [Module S N] {r : ℕ} {alpha : (Fin r → S) →ₗ[S] N}
    (h : Function.Injective
      (LocalizedModule.map (Algebra.closedFiberIdeal R S).primeCompl alpha)) :
    Function.Injective alpha := by
  let p := Algebra.closedFiberIdeal R S
  have hmk : Function.Injective (LocalizedModule.mkLinearMap p.primeCompl (Fin r → S)) := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ funext fun i ↦ ?_
    obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff p.primeCompl
      (LocalizedModule.mkLinearMap p.primeCompl (Fin r → S))).mp hx
    apply mul_injective_of_notMem_closedFiber R S p rfl s s.2
    simpa [Submonoid.smul_def, smul_eq_mul] using congrFun hs i
  intro x y hxy
  refine hmk (h ?_)
  simpa only [LocalizedModule.mkLinearMap_apply, LocalizedModule.map_mk] using
    congrArg (fun z ↦ LocalizedModule.mk z (1 : p.primeCompl)) hxy

/-- Let `R` be a local ring with maximal ideal `𝔪`, let `S` be a flat `R`-algebra that is projective
as a module and such that `p = 𝔪 S` is prime, let `q` be a prime of `S` over `𝔪` and let `N` be a
finite `S`-module. For a map `α : S^r → N` that is an isomorphism over `κ(p)` with cokernel `C`, the
following are equivalent:
1. `N_q` is flat over `R`;
2. `α` is universally injective over `R` and `C_q` is flat over `R`;
3. `α` is injective and `C_q` is flat over `R`;
4. `α_p` is an isomorphism and `C_q` is flat over `R`;
5. `α_q` is injective and `C_q` is flat over `R`. -/
@[stacks 05I3 "the equivalent conditions, for a projective algebra"]
theorem flat_localizedModule_tfae_of_projective
    (R : Type u) (S : Type u) [CommRing R] [CommRing S] [IsLocalRing R] [Algebra R S]
    [Module.Flat R S] [Module.Projective R S]
    [(Algebra.closedFiberIdeal R S).IsPrime]
    (q : Ideal S) [q.IsPrime]
    (hq : q.comap (algebraMap R S) = IsLocalRing.maximalIdeal R)
    (N : Type w) [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [Module.Finite S N]
    (r : ℕ) (alpha : (Fin r → S) →ₗ[S] N)
    (halpha : Function.Bijective (alpha.rTensor (Algebra.closedFiberIdeal R S).ResidueField)) :
    List.TFAE [
      Module.Flat R (LocalizedModule q.primeCompl N),
      DCAG.UniversalInjectivity.LocalizationCriteria.UniversallyInjective.{max u w}
        (alpha.restrictScalars R) ∧
        Module.Flat R (LocalizedModule q.primeCompl (N ⧸ LinearMap.range alpha)),
      Function.Injective alpha ∧
        Module.Flat R (LocalizedModule q.primeCompl (N ⧸ LinearMap.range alpha)),
      Function.Bijective
          (LocalizedModule.map (Algebra.closedFiberIdeal R S).primeCompl alpha) ∧
        Module.Flat R (LocalizedModule q.primeCompl (N ⧸ LinearMap.range alpha)),
      Function.Injective (LocalizedModule.map q.primeCompl alpha) ∧
        Module.Flat R (LocalizedModule q.primeCompl (N ⧸ LinearMap.range alpha))] := by
  let p := Algebra.closedFiberIdeal R S
  have hpq : p ≤ q := Ideal.map_le_iff_le_comap.mpr hq.ge
  let fq := (LocalizedModule.map q.primeCompl alpha).restrictScalars R
  let gq := (LocalizedModule.map q.primeCompl (LinearMap.range alpha).mkQ).restrictScalars R
  have hex : Function.Exact fq gq :=
    LocalizedModule.map_exact q.primeCompl alpha _ alpha.exact_map_mkQ_range
  have hsurj : Function.Surjective gq := LocalizedModule.map_surjective _ _
    (Submodule.mkQ_surjective _)
  have hfree : Module.Flat R (LocalizedModule q.primeCompl (Fin r → S)) := by
    have : Module.Flat S (LocalizedModule q.primeCompl (Fin r → S)) :=
      Module.Flat.trans S (Localization q.primeCompl) _
    exact Module.Flat.trans R S _
  tfae_have 1 → 2 := by
    intro hN
    have hui := universallyInjective_of_flat_localizedModule hpq halpha.1
    refine ⟨hui, (flat_of_middle_flat_of_rTensor_injective fq gq hsurj hex fun Q _ _ ↦ ?_).2⟩
    exact IsLocalizedModule.rTensor_injective_of_rTensor_injective q.primeCompl
      (LocalizedModule.mkLinearMap q.primeCompl (Fin r → S))
      (LocalizedModule.mkLinearMap q.primeCompl N) alpha
      (LocalizedModule.map q.primeCompl alpha) (IsLocalizedModule.map_comp _ _ _ _) Q (hui Q)
  tfae_have 2 → 3 := fun ⟨hui, hC⟩ =>
    ⟨injective_of_rTensor_injective (alpha.restrictScalars R) hui, hC⟩
  tfae_have 3 → 4 := fun ⟨hi, hC⟩ =>
    ⟨⟨LocalizedModule.map_injective _ _ hi,
      localized_surjective_of_residue_surjective S p _ N alpha halpha.2⟩, hC⟩
  tfae_have 4 → 5 := fun ⟨hi, hC⟩ ↦
    ⟨LocalizedModule.map_injective _ _ (injective_of_injective_localizedModule_map hi.1), hC⟩
  tfae_have 5 → 1 := fun ⟨hi, hC⟩ =>
    flat_of_flat_of_flat fq gq hi hex hsurj
  tfae_finish

/-- In the situation of `flat_localizedModule_tfae_of_projective`, if `N_q` is flat over `R`, then
`α` is injective. -/
theorem injective_of_flat_localizedModule_of_projective
    (R : Type u) (S : Type u) [CommRing R] [CommRing S] [IsLocalRing R] [Algebra R S]
    [Module.Flat R S] [Module.Projective R S]
    [(Algebra.closedFiberIdeal R S).IsPrime]
    (q : Ideal S) [q.IsPrime]
    (hq : q.comap (algebraMap R S) = IsLocalRing.maximalIdeal R)
    (N : Type w) [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [Module.Finite S N]
    (r : ℕ) (alpha : (Fin r → S) →ₗ[S] N)
    (halpha : Function.Bijective (alpha.rTensor (Algebra.closedFiberIdeal R S).ResidueField))
    (hflat : Module.Flat R (LocalizedModule q.primeCompl N)) :
    Function.Injective alpha := by
  have h := (flat_localizedModule_tfae_of_projective R S q hq N r alpha halpha).out 1 3
  exact (h.mp hflat).1

/-- The conclusions for a map from `Fin r →₀ S`. -/
private theorem injective_and_flat_coker_of_flat_localizedModule_finsupp
    (R : Type u) (S : Type u) [CommRing R] [CommRing S] [IsLocalRing R] [Algebra R S]
    [Module.Flat R S] [Module.Projective R S]
    [(Algebra.closedFiberIdeal R S).IsPrime]
    (q : Ideal S) [q.IsPrime]
    (hq : q.comap (algebraMap R S) = IsLocalRing.maximalIdeal R)
    (N : Type w) [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [Module.Finite S N]
    (r : ℕ) (alpha : (Fin r →₀ S) →ₗ[S] N)
    (halpha : Function.Bijective
      (alpha.baseChange (Algebra.closedFiberIdeal R S).ResidueField))
    (hflat : Module.Flat R (LocalizedModule q.primeCompl N)) :
    Function.Injective alpha ∧
      Module.Flat R (LocalizedModule q.primeCompl (N ⧸ LinearMap.range alpha)) := by
  let e : (Fin r →₀ S) ≃ₗ[S] (Fin r → S) := Finsupp.linearEquivFunOnFinite S S (Fin r)
  have hbase : Function.Bijective
      ((alpha ∘ₗ e.symm.toLinearMap).rTensor (Algebra.closedFiberIdeal R S).ResidueField) := by
    rw [← LinearMap.lTensor_bij_iff_rTensor_bij, ← LinearMap.baseChange_eq_lTensor,
      LinearMap.baseChange_comp]
    refine halpha.comp ?_
    rw [LinearMap.baseChange_eq_lTensor, LinearMap.lTensor_bij_iff_rTensor_bij,
      ← LinearEquiv.coe_rTensor _ e.symm]
    exact (e.symm.rTensor _).bijective
  have hrange : LinearMap.range (alpha ∘ₗ e.symm.toLinearMap) = LinearMap.range alpha :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.symm.surjective)
  have h := ((flat_localizedModule_tfae_of_projective R S q hq N r
    (alpha ∘ₗ e.symm.toLinearMap) hbase).out 1 3).mp hflat
  exact ⟨by simpa using h.1, hrange ▸ h.2⟩

/-- In the situation of `flat_localizedModule_tfae_of_projective`, for a map `α` from `Fin r →₀ S`:
if `N_q` is flat over `R`, then `α` is injective. -/
theorem injective_of_flat_localizedModule_of_projective_finsupp
    (R : Type u) (S : Type u) [CommRing R] [CommRing S] [IsLocalRing R] [Algebra R S]
    [Module.Flat R S] [Module.Projective R S]
    [(Algebra.closedFiberIdeal R S).IsPrime]
    (q : Ideal S) [q.IsPrime]
    (hq : q.comap (algebraMap R S) = IsLocalRing.maximalIdeal R)
    (N : Type w) [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [Module.Finite S N]
    (r : ℕ) (alpha : (Fin r →₀ S) →ₗ[S] N)
    (halpha : Function.Bijective
      (alpha.baseChange (Algebra.closedFiberIdeal R S).ResidueField))
    (hflat : Module.Flat R (LocalizedModule q.primeCompl N)) :
    Function.Injective alpha :=
  (injective_and_flat_coker_of_flat_localizedModule_finsupp R S q hq N r alpha halpha hflat).1

/-- In the situation of `flat_localizedModule_tfae_of_projective`, for a map `α` from `Fin r →₀ S`
with cokernel `C`: if `N_q` is flat over `R`, then `C_q` is flat over `R`. -/
theorem flat_localizedModule_coker_of_flat_localizedModule_of_projective_finsupp
    (R : Type u) (S : Type u) [CommRing R] [CommRing S] [IsLocalRing R] [Algebra R S]
    [Module.Flat R S] [Module.Projective R S]
    [(Algebra.closedFiberIdeal R S).IsPrime]
    (q : Ideal S) [q.IsPrime]
    (hq : q.comap (algebraMap R S) = IsLocalRing.maximalIdeal R)
    (N : Type w) [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [Module.Finite S N]
    (r : ℕ) (alpha : (Fin r →₀ S) →ₗ[S] N)
    (halpha : Function.Bijective
      (alpha.baseChange (Algebra.closedFiberIdeal R S).ResidueField))
    (hflat : Module.Flat R (LocalizedModule q.primeCompl N)) :
    Module.Flat R (LocalizedModule q.primeCompl (N ⧸ LinearMap.range alpha)) :=
  (injective_and_flat_coker_of_flat_localizedModule_finsupp R S q hq N r alpha halpha hflat).2

end Module

end
