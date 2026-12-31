/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/BlowupGeometricallyIntegralFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Preliminaries.CommutativeAlgebra.Ideal.SymbolicPower
public import Preliminaries.MoreOnAlgebra.ContentIdeal
public import Preliminaries.MoreOnAlgebra.Flat.Blowup
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.MoreOnFlatness.FinitelyPresented.FreeMapAtGenericFibre
public import SchemeTheory.MoreOnMorphisms.IrreducibleLocus
public import SchemeTheory.MoreOnMorphisms.SpreadOut

/-!
# Free strict transforms on an affine blowup

Let $R → S$ be flat and of finite presentation with geometrically integral fibres and let $f ∈ R$.
Let $M$ be a finite $S$-module that is of finite presentation away from $f$ and free of rank $r$ at
the primes $\mathfrak pS$ with $f ∉ \mathfrak p$. If $S$ is projective over $R$, then there is a
finitely generated ideal $I$ with $V(I) = V(f)$ such that on every chart of the blowup of $I$ the
strict transform of $M$ is free of rank $r$ near the generic points of the fibres.

## Main results

* `Algebra.ker_includeRight_fiber`: the kernel of $S → κ(\mathfrak p) ⊗_R S$ is $\mathfrak pS$
* `Module.Projective.injective_lsmul_localizedModule`: an element outside $\mathfrak pS$ is regular
  on $S_{\mathfrak p}$
* `exists_fg_ideal_forall_blowup_chart_exists_away_basis_of_projective`: the statement above

## References

* [Stacks Project, Tag 05FQ](https://stacks.math.columbia.edu/tag/05FQ)
* [Stacks Project, Tag 0810](https://stacks.math.columbia.edu/tag/0810)
* [Stacks Project, Tag 0BBJ](https://stacks.math.columbia.edu/tag/0BBJ)
-/

@[expose] public section

open scoped TensorProduct

universe u v w

/-- Let `S` be a flat `R`-algebra and let `p` be a prime of `R`. The kernel of `S → κ(p) ⊗[R] S` is
`pS`. -/
theorem Algebra.ker_includeRight_fiber {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] (p : Ideal R) [p.IsPrime] :
    RingHom.ker (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S).toRingHom =
      Ideal.map (algebraMap R S) p := by
  let e := Algebra.TensorProduct.comm R p.ResidueField S
  have hk : RingHom.ker (algebraMap S (S ⊗[R] p.ResidueField)) =
      Ideal.map (algebraMap R S) p := by
    rw [Algebra.ker_algebraMap_tensorProduct_left, Ideal.ker_algebraMap_residueField]
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [RingHom.mem_ker] at hx
    rw [← hk, RingHom.mem_ker]
    simpa [e] using congrArg e hx
  · rw [← hk, RingHom.mem_ker] at hx
    rw [RingHom.mem_ker]
    refine e.injective ?_
    simpa [e] using hx

/-- Let `S` be a flat `R`-algebra and let `p` be a prime of `R` with integral fibre. Then `pS` is a
prime of `S`. -/
theorem Ideal.isPrime_map_of_flat_of_isDomain_fiber {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] (p : Ideal R) [p.IsPrime] (hdom : IsDomain (p.Fiber S)) :
    (Ideal.map (algebraMap R S) p).IsPrime := by
  exact Algebra.ker_includeRight_fiber (S := S) p ▸ RingHom.ker_isPrime _

/-- A linear equivalence `M ≃ₗ[A] B` identifies `I • M` with the extension of `I` to `B`. -/
private theorem LinearEquiv.mem_smul_top_iff {A B M : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [AddCommGroup M] [Module A M] (e : M ≃ₗ[A] B) (I : Ideal A) (x : M) :
    x ∈ I • (⊤ : Submodule A M) ↔ e x ∈ I.map (algebraMap A B) := by
  have h : (I • (⊤ : Submodule A M)).map (e : M →ₗ[A] B) =
      (I.map (algebraMap A B)).restrictScalars A := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective,
      ← Ideal.smul_top_eq_map]
  change _ ↔ e x ∈ (I.map (algebraMap A B)).restrictScalars A
  rw [← h]
  exact ⟨Submodule.mem_map_of_mem, fun ⟨_, hy, hxy⟩ ↦ e.injective hxy ▸ hy⟩

/-- An element of `S` outside `pS` is not in the extension of the maximal ideal of `R_p` to
`R_p ⊗[R] S`. -/
private theorem one_tmul_notMem_map_maximalIdeal {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] (p : Ideal R) [p.IsPrime] {s : S}
    (hs : s ∉ Ideal.map (algebraMap R S) p) :
    (1 : Localization.AtPrime p) ⊗ₜ[R] s ∉
      Ideal.map (algebraMap (Localization.AtPrime p) (Localization.AtPrime p ⊗[R] S))
        (IsLocalRing.maximalIdeal (Localization.AtPrime p)) := by
  let A := Localization.AtPrime p
  let 𝔪 := IsLocalRing.maximalIdeal A
  intro hmem
  apply hs
  rw [← Algebra.ker_includeRight_fiber (S := S) p, RingHom.mem_ker]
  have h : (Algebra.TensorProduct.quotientTensorEquiv (R := R) A S A 𝔪)
      ((Ideal.Quotient.mk 𝔪 (1 : A)) ⊗ₜ[R] s) = 0 :=
    (Algebra.TensorProduct.quotientTensorEquiv_apply_tmul (R := R) (S := A)
      (T := S) (A := A) 𝔪 (1 : A) s).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  have h' : (Ideal.Quotient.mk 𝔪 (1 : A)) ⊗ₜ[R] s = 0 :=
    (map_eq_zero_iff _ (AlgEquiv.injective _)).mp h
  rw [map_one] at h'
  exact h'

/-- The equivalence `S_p ≃ R_p ⊗[R] S` carries multiplication by `s` to multiplication by `1 ⊗ s`.
-/
private theorem equivTensorProduct_map_lsmul {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (T : Submonoid R) (s : S) (x : LocalizedModule T S) :
    LocalizedModule.equivTensorProduct T S
        (LocalizedModule.map T ((LinearMap.lsmul S S s).restrictScalars R) x) =
      ((1 : Localization T) ⊗ₜ[R] s) * LocalizedModule.equivTensorProduct T S x := by
  induction x using LocalizedModule.induction_on with
  | _ m t =>
    have h : (LocalizedModule.map T ((LinearMap.lsmul S S s).restrictScalars R))
        (LocalizedModule.mk m t) = LocalizedModule.mk (s * m) t := by
      exact LocalizedModule.map_mk (S := T) ((LinearMap.lsmul S S s).restrictScalars R) m t
    rw [h, LocalizedModule.equivTensorProduct_apply_mk,
      LocalizedModule.equivTensorProduct_apply_mk, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- Let `S` be a flat `R`-algebra that is projective as an `R`-module and let `p` be a prime of `R`
with integral fibre. Then multiplication by an element outside `pS` is injective on the localization
of `S` at `p`. -/
theorem Module.Projective.injective_lsmul_localizedModule {R S : Type u} [CommRing R]
    [CommRing S] [Algebra R S] [Module.Flat R S] [Module.Projective R S] (p : Ideal R)
    [p.IsPrime] (hdom : IsDomain (p.Fiber S)) {s : S}
    (hs : s ∉ Ideal.map (algebraMap R S) p) :
    Function.Injective
      (LocalizedModule.map p.primeCompl ((LinearMap.lsmul S S s).restrictScalars R)) := by
  let A := Localization.AtPrime p
  let 𝔪 := IsLocalRing.maximalIdeal A
  let 𝔫 : Ideal (A ⊗[R] S) := Ideal.map (algebraMap A (A ⊗[R] S)) 𝔪
  let e := LocalizedModule.equivTensorProduct p.primeCompl S
  let μ := LocalizedModule.map p.primeCompl ((LinearMap.lsmul S S s).restrictScalars R)
  have : IsDomain ((A ⧸ 𝔪) ⊗[R] S) := hdom
  have hprime : 𝔫.IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp
      ((Algebra.TensorProduct.quotientTensorEquiv (R := R) A S A
        𝔪).toRingEquiv.symm.injective.isDomain _)
  have hu (x : LocalizedModule p.primeCompl S)
      (hx : μ x ∈ 𝔪 • (⊤ : Submodule A (LocalizedModule p.primeCompl S))) :
      x ∈ 𝔪 • (⊤ : Submodule A (LocalizedModule p.primeCompl S)) := by
    rw [e.mem_smul_top_iff] at hx ⊢
    rw [equivTensorProduct_map_lsmul] at hx
    exact (hprime.mem_or_mem hx).resolve_left (one_tmul_notMem_map_maximalIdeal p hs)
  have hinj := Module.Flat.rTensor_injective_of_projective_of_mem_maximalIdeal_smul_top
    (R := A) (M := LocalizedModule p.primeCompl S) (N := LocalizedModule p.primeCompl S) μ hu A
  intro x y hxy
  have h : LinearMap.rTensor A μ (x ⊗ₜ[A] (1 : A)) = LinearMap.rTensor A μ (y ⊗ₜ[A] (1 : A)) :=
    congrArg (fun z : LocalizedModule p.primeCompl S ↦ z ⊗ₜ[A] (1 : A)) hxy
  simpa using congrArg (TensorProduct.rid A (LocalizedModule p.primeCompl S)) (hinj h)

/-- Let `S` be an `R`-algebra that is projective as an `R`-module and let `J` be a finitely
generated ideal of `S`. There is a finitely generated ideal `I` of `R` such that `J ⊆ KS` if and
only if `I ⊆ K` for every ideal `K` of `R`. -/
private theorem exists_fg_coefficientIdeal_of_projective {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Projective R S] (J : Ideal S) (hJ : J.FG) :
    ∃ I : Ideal R, I.FG ∧ ∀ K : Ideal R, J ≤ Ideal.map (algebraMap R S) K ↔ I ≤ K := by
  classical
  obtain ⟨T, hT, hg⟩ := Submodule.fg_def.mp hJ
  have _ : Finite T := hT.to_subtype
  have hcontents (i : T) : ∃ I : Ideal R, I.FG ∧ IsContentIdeal (i : S) I := by
    obtain ⟨I, hfg, hI⟩ := exists_isContentIdeal_of_projective (A := R) (M := S) (i : S)
    exact ⟨I, hfg, hI⟩
  choose C hC_fg hC using hcontents
  refine ⟨⨆ i, C i, Submodule.fg_iSup C hC_fg, fun K ↦ ⟨fun hJK ↦ ?_, fun hIK ↦ ?_⟩⟩
  · refine iSup_le fun i ↦ (hC i).le_of_mem_smul_top ?_
    have hgi : (i : S) ∈ Ideal.map (algebraMap R S) K := hJK (by
      rw [← hg]
      exact Submodule.subset_span i.property)
    simpa only [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem] using hgi
  · rw [← hg]
    refine Ideal.span_le.mpr fun x hx ↦ ?_
    have hgi : ((⟨x, hx⟩ : T) : S) ∈ Ideal.map (algebraMap R S) (C ⟨x, hx⟩) := by
      simpa only [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem] using
        (hC ⟨x, hx⟩).mem_smul_top
    exact Ideal.map_mono ((le_iSup C ⟨x, hx⟩).trans hIK) hgi

/-- Let `φ : S →ₗ[R] R` and let `K` be an ideal of an `R`-algebra `A`. If the image of `j` in
`S ⊗[R] A` is in the extension of `K`, then the image of `φ j` in `A` is in `K`. -/
private theorem algebraMap_apply_mem_of_mem_map {R S A : Type u} [CommRing R] [CommRing S]
    [CommRing A] [Algebra R S] [Algebra R A] (φ : S →ₗ[R] R) (K : Ideal A) {j : S}
    (hj : algebraMap S (S ⊗[R] A) j ∈ Ideal.map Algebra.TensorProduct.includeRight K) :
    algebraMap R A (φ j) ∈ K := by
  let B := S ⊗[R] A
  let : Algebra A B := Algebra.TensorProduct.rightAlgebra
  let eAB : (A ⊗[R] S) ≃ₐ[A] B :=
    AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm R A S).toRingEquiv) fun _ ↦ rfl
  let Φ : B →ₗ[A] A :=
    (TensorProduct.AlgebraTensorModule.rid R A A).toLinearMap.comp
      ((φ.baseChange A).comp eAB.symm.toLinearMap)
  have hΦK (y : B) (hy : y ∈ Ideal.map (algebraMap A B) K) : Φ y ∈ K := by
    have hy' : y ∈ K • (⊤ : Submodule A B) := by
      simpa only [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem] using hy
    refine Submodule.smul_induction_on hy' (fun a ha y _ ↦ ?_) fun y z hy hz ↦ ?_
    · simpa only [map_smul, smul_eq_mul] using K.mul_mem_right (Φ y) ha
    · simpa only [map_add] using K.add_mem hy hz
  have hΦj : Φ (algebraMap S B j) = algebraMap R A (φ j) := by
    change (TensorProduct.AlgebraTensorModule.rid R A A)
      ((φ.baseChange A) ((1 : A) ⊗ₜ[R] j)) = _
    rw [LinearMap.baseChange_tmul]
    simp [Algebra.smul_def]
  exact hΦj ▸ hΦK _ hj

/-- Let `I` be the ideal of coefficients of `J ⊆ S` and let `K` be an ideal of an `R`-algebra `A`.
If the extension of `J` to `S ⊗[R] A` is contained in the extension of `K`, then the extension of
`I` to `A` is contained in `K`. -/
private theorem coefficientIdeal_baseChange_le {R S A : Type u} [CommRing R] [CommRing S]
    [CommRing A] [Algebra R S] [Algebra R A] [Module.Projective R S] (J : Ideal S) (I : Ideal R)
    (hcontent : ∀ K : Ideal R, J ≤ Ideal.map (algebraMap R S) K ↔ I ≤ K) (K : Ideal A)
    (hJ : Ideal.map (algebraMap S (S ⊗[R] A)) J ≤
      Ideal.map Algebra.TensorProduct.includeRight K) :
    Ideal.map (algebraMap R A) I ≤ K := by
  obtain ⟨s, hs⟩ := Module.Projective.out (R := R) (P := S)
  let K₀ : Ideal R := Ideal.comap (algebraMap R A) K
  refine Ideal.map_le_iff_le_comap.mpr ((hcontent K₀).1 fun j hj ↦ ?_)
  have hcoeff (i) : (s j) i ∈ K₀ :=
    algebraMap_apply_mem_of_mem_map ((Finsupp.lapply i).comp s) K
      (hJ (Ideal.mem_map_of_mem (algebraMap S (S ⊗[R] A)) hj))
  have hjK : j ∈ K₀ • (⊤ : Submodule R S) := by
    have hx := (Submodule.mem_ideal_smul_span_iff_exists_sum K₀ (id : S → S) j).2
      ⟨s j, hcoeff, hs j⟩
    simpa only [Set.range_id, Submodule.span_univ] using hx
  simpa only [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem] using hjK

/-- If the localization of `M` is finite, then `M` has a finitely generated submodule with the same
localization. -/
private theorem exists_fg_localized_eq_top {R M : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] (T : Submonoid R) [Module.Finite (Localization T) (LocalizedModule T M)] :
    ∃ K : Submodule R M, K.FG ∧ K.localized T = ⊤ := by
  classical
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin
    (R := Localization T) (M := LocalizedModule T M)
  have hsurj (i : Fin n) :
      ∃ w : M × T, IsLocalizedModule.mk' (LocalizedModule.mkLinearMap T M) w.1 w.2 = g i :=
    IsLocalizedModule.mk'_surjective T (LocalizedModule.mkLinearMap T M) (g i)
  choose w hw using hsurj
  refine ⟨Submodule.span R (Set.range fun i : Fin n ↦ (w i).1),
    Submodule.fg_span (Set.finite_range _), top_unique ?_⟩
  rw [← hg]
  refine Submodule.span_le.mpr ?_
  rintro x ⟨i, rfl⟩
  change g i ∈ (Submodule.span R (Set.range fun i : Fin n ↦ (w i).1)).localized' (Localization T)
    T (LocalizedModule.mkLinearMap T M)
  rw [Submodule.mem_localized']
  exact ⟨(w i).1, Submodule.subset_span ⟨i, rfl⟩, (w i).2, hw i⟩

/-- Localization preserves surjective linear maps. -/
private theorem localizedModule_map_surjective {A : Type u} {X : Type v} {Y : Type w}
    [CommRing A] [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y] (T : Submonoid A)
    (g : X →ₗ[A] Y) (hg : Function.Surjective g) :
    Function.Surjective (LocalizedModule.map T g) :=
  IsLocalizedModule.map_surjective T (LocalizedModule.mkLinearMap T X)
    (LocalizedModule.mkLinearMap T Y) g hg

/-- The kernel of a localized linear map is the localization of the kernel. -/
private theorem ker_localizedModule_map {A : Type u} {X : Type v} {Y : Type w} [CommRing A]
    [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y] (T : Submonoid A)
    (g : X →ₗ[A] Y) : (LocalizedModule.map T g).ker = g.ker.localized T :=
  (LinearMap.localized'_ker_eq_ker_localizedMap (Localization T) T
    (LocalizedModule.mkLinearMap T X) (LocalizedModule.mkLinearMap T Y) g).symm

/-- If the localization of `M` at `T` is of finite presentation, then the localization of the kernel
of a surjective linear map from a finite module to `M` is finite. -/
private theorem finite_localizedModule_ker {A F : Type u} {M : Type v} [CommRing A]
    [AddCommGroup F] [Module A F] [Module.Finite A F] [AddCommGroup M] [Module A M]
    (T : Submonoid A) [Module.FinitePresentation (Localization T) (LocalizedModule T M)]
    (q : F →ₗ[A] M) (hq : Function.Surjective q) :
    Module.Finite (Localization T) (LocalizedModule T q.ker) := by
  have : Module.Finite (Localization T) (LocalizedModule.map T q).ker :=
    Module.Finite.of_fg (Module.FinitePresentation.fg_ker (LocalizedModule.map T q)
      (localizedModule_map_surjective T q hq))
  have : Module.Finite (Localization T) (q.ker.localized T) := by
    rwa [← ker_localizedModule_map]
  exact Module.Finite.equiv (Submodule.localizedEquiv T q.ker)

/-- If a submodule of `N` has the localization of `N`, then so has its image in `F`. -/
private theorem localized_map_subtype_eq {A F : Type u} [CommRing A] [AddCommGroup F]
    [Module A F] (T : Submonoid A) (N : Submodule A F) (K₀ : Submodule A N)
    (hK₀ : K₀.localized T = ⊤) :
    (K₀.map N.subtype).localized T = N.localized T := by
  refine le_antisymm ?_ ?_
  · change (K₀.map N.subtype).localized' (Localization T) T
      (LocalizedModule.mkLinearMap T F) ≤
      N.localized' (Localization T) T (LocalizedModule.mkLinearMap T F)
    rw [Submodule.localized'_eq_span, Submodule.localized'_eq_span]
    exact Submodule.span_mono (Set.image_mono (Submodule.map_subtype_le N K₀))
  · change N.localized' (Localization T) T (LocalizedModule.mkLinearMap T F) ≤
      (K₀.map N.subtype).localized' (Localization T) T (LocalizedModule.mkLinearMap T F)
    rw [Submodule.localized'_eq_span]
    refine Submodule.span_le.mpr ?_
    rintro x ⟨z, hz, rfl⟩
    have hzloc : (LocalizedModule.mkLinearMap T N) ⟨z, hz⟩ ∈ K₀.localized T := by
      rw [hK₀]; trivial
    change (LocalizedModule.mkLinearMap T N) ⟨z, hz⟩ ∈
      K₀.localized' (Localization T) T (LocalizedModule.mkLinearMap T N) at hzloc
    rw [Submodule.mem_localized'] at hzloc
    obtain ⟨k, hk, t, hkt⟩ := hzloc
    change (LocalizedModule.mkLinearMap T F) z ∈
      (K₀.map N.subtype).localized' (Localization T) T (LocalizedModule.mkLinearMap T F)
    rw [Submodule.mem_localized']
    refine ⟨(k : F), ⟨k, hk, rfl⟩, t, IsLocalizedModule.mk'_eq_iff.mpr ?_⟩
    have h := congrArg (IsLocalizedModule.map T (LocalizedModule.mkLinearMap T N)
      (LocalizedModule.mkLinearMap T F) N.subtype) (IsLocalizedModule.mk'_eq_iff.mp hkt)
    simpa only [Submonoid.smul_def, map_smul, IsLocalizedModule.map_apply,
      Submodule.subtype_apply] using h

/-- If the localization of `M` away from `f` is of finite presentation, then there are a surjective
linear map `Aⁿ → M` and a finitely generated submodule of its kernel with the same localization away
from `f`. -/
private theorem exists_fg_relations_localized_ker_eq {A : Type u} {M : Type v} [CommRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M] (f : A)
    (hfp : Module.FinitePresentation (Localization.Away f)
      (LocalizedModule (Submonoid.powers f) M)) :
    ∃ (n : ℕ) (q : (Fin n → A) →ₗ[A] M) (K : Submodule A (Fin n → A)),
      Function.Surjective q ∧ K.FG ∧ K ≤ q.ker ∧
        K.localized (Submonoid.powers f) = q.ker.localized (Submonoid.powers f) := by
  classical
  obtain ⟨n, q, hq⟩ := Module.Finite.exists_fin' A M
  let _ : Module.FinitePresentation (Localization (Submonoid.powers f))
    (LocalizedModule (Submonoid.powers f) M) := hfp
  let _ : Module.Finite (Localization (Submonoid.powers f))
      (LocalizedModule (Submonoid.powers f) q.ker) :=
    finite_localizedModule_ker (Submonoid.powers f) q hq
  obtain ⟨K₀, hK₀fg, hK₀top⟩ := exists_fg_localized_eq_top (Submonoid.powers f) (M := q.ker)
  exact ⟨n, q, K₀.map q.ker.subtype, hq, hK₀fg.map q.ker.subtype,
    Submodule.map_subtype_le q.ker K₀,
    localized_map_subtype_eq (Submonoid.powers f) q.ker K₀ hK₀top⟩

/-- Let `q : F → M` be surjective and let `K` be a submodule of its kernel with the same
localization. Then `F ⧸ K → M` is bijective after localization. -/
private theorem bijective_localizedModule_map_liftQ {A F : Type u} {M : Type v} [CommRing A]
    [AddCommGroup F] [Module A F] [AddCommGroup M] [Module A M] (T : Submonoid A)
    (q : F →ₗ[A] M) (hq : Function.Surjective q) (K : Submodule A F) (hK : K ≤ q.ker)
    (hKloc : K.localized T = q.ker.localized T) :
    Function.Bijective (LocalizedModule.map T (K.liftQ q hK)) := by
  have hcomp (x : LocalizedModule T F) : LocalizedModule.map T (K.liftQ q hK)
      (LocalizedModule.map T K.mkQ x) = LocalizedModule.map T q x := by
    obtain ⟨⟨m, s⟩, rfl⟩ :=
      IsLocalizedModule.mk'_surjective T (LocalizedModule.mkLinearMap T F) x
    simp [LocalizedModule.map, IsLocalizedModule.map_mk']
  have hsurj : Function.Surjective (K.liftQ q hK) := fun m ↦
    (hq m).imp' K.mkQ fun _ h ↦ h
  refine ⟨(injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_, localizedModule_map_surjective T _ hsurj⟩
  obtain ⟨x, rfl⟩ := localizedModule_map_surjective T K.mkQ K.mkQ_surjective y
  rw [hcomp, ← LinearMap.mem_ker, ker_localizedModule_map, ← hKloc] at hy
  rwa [← LinearMap.mem_ker, ker_localizedModule_map, Submodule.ker_mkQ]

/-- Let `T ≤ U` be submonoids. A surjective linear map that is bijective after localization at `T`
is bijective after localization at `U`. -/
private theorem bijective_localizedModule_map_of_le {A : Type u} {X : Type v} {Y : Type w}
    [CommRing A] [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y] (T U : Submonoid A)
    (hTU : T ≤ U) (q : X →ₗ[A] Y) (hq : Function.Surjective q)
    (hqT : Function.Bijective (LocalizedModule.map T q)) :
    Function.Bijective (LocalizedModule.map U q) := by
  refine ⟨?_, IsLocalizedModule.map_surjective U (LocalizedModule.mkLinearMap U X)
    (LocalizedModule.mkLinearMap U Y) q hq⟩
  rw [← LinearMap.ker_eq_bot]
  refine bot_unique fun z hz ↦ ?_
  obtain ⟨⟨x, t⟩, rfl⟩ :=
    IsLocalizedModule.mk'_surjective U (LocalizedModule.mkLinearMap U X) z
  have hqzero : IsLocalizedModule.mk' (LocalizedModule.mkLinearMap U Y) (q x) t = 0 := by
    rw [LinearMap.mem_ker] at hz
    simpa [LocalizedModule.map, IsLocalizedModule.mapExtendScalars] using hz
  obtain ⟨w, hw⟩ := (IsLocalizedModule.mk'_eq_zero'
    (LocalizedModule.mkLinearMap U Y) t).mp hqzero
  have hTzero : (LocalizedModule.mkLinearMap T Y) (q (w • x)) = 0 := by
    rw [show q (w • x) = 0 from by
      change q ((w : A) • x) = 0
      rw [map_smul, show (w : A) • q x = 0 from hw], map_zero]
  have hxT : (LocalizedModule.mkLinearMap T X) (w • x) = 0 := by
    refine hqT.1 ?_
    rw [map_zero]
    change ((IsLocalizedModule.map T (LocalizedModule.mkLinearMap T X)
      (LocalizedModule.mkLinearMap T Y)) q)
        ((LocalizedModule.mkLinearMap T X) (w • x)) = 0
    simpa only [IsLocalizedModule.map_apply] using hTzero
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff T
    (LocalizedModule.mkLinearMap T X)).mp hxT
  have hsU : (⟨s, hTU s.property⟩ : U) • (w • x) = 0 := hs
  refine (IsLocalizedModule.mk'_eq_zero' (LocalizedModule.mkLinearMap U X) t).mpr ?_
  exact ⟨⟨s, hTU s.property⟩ * w, by simpa only [mul_smul] using hsU⟩

/-- If the localization of `M` away from `f` is of finite presentation, then there is a surjective
linear map from a module of finite presentation to `M` that is bijective after localization away
from `f`. -/
private theorem exists_finitePresentation_bijective_away {A : Type u} {M : Type v} [CommRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M] (f : A)
    (hfp : Module.FinitePresentation (Localization.Away f)
      (LocalizedModule (Submonoid.powers f) M)) :
    ∃ (n : ℕ) (K : Submodule A (Fin n → A)), K.FG ∧
      ∃ q : ((Fin n → A) ⧸ K) →ₗ[A] M, Function.Surjective q ∧
        Function.Bijective (LocalizedModule.map (Submonoid.powers f) q) := by
  classical
  obtain ⟨n, q, K, hq, hKfg, hKle, hKloc⟩ := exists_fg_relations_localized_ker_eq f hfp
  refine ⟨n, K, hKfg, K.liftQ q hKle, fun m ↦ ?_,
    bijective_localizedModule_map_liftQ (Submonoid.powers f) q hq K hKle hKloc⟩
  obtain ⟨x, rfl⟩ := hq m
  exact ⟨Submodule.Quotient.mk x, rfl⟩

/-- The Fitting ideals of a base change are the extensions of the Fitting ideals. -/
private theorem fittingIdeal_tensor_eq_map {R : Type u} {M : Type v} {S : Type w} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [CommRing S] [Algebra R S] (k : ℤ) :
    Module.fittingIdeal (R := S) (M := S ⊗[R] M) k =
      Ideal.map (algebraMap R S) (Module.fittingIdeal (R := R) (M := M) k) := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [Module.fittingIdeal_eq_bot_of_lt_zero hk, Module.fittingIdeal_eq_bot_of_lt_zero hk,
    Ideal.map_bot]
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    exact (Module.fittingIdeal_basic_properties.{u, v, u, w} (R := R) (M := M)).2.2.1 S j

/-- The Fitting ideals of a localization are the extensions of the Fitting ideals. -/
private theorem fittingIdeal_localizedModule_eq_map {B : Type u} {P : Type v} [CommRing B]
    [AddCommGroup P] [Module B P] [Module.Finite B P] (T : Submonoid B) (k : ℤ) :
    Module.fittingIdeal (R := Localization T) (M := LocalizedModule T P) k =
      Ideal.map (algebraMap B (Localization T)) (Module.fittingIdeal (R := B) (M := P) k) := by
  rw [Module.fittingIdeal_eq_of_linearEquiv_int (LocalizedModule.equivTensorProduct T P),
    fittingIdeal_tensor_eq_map]

/-- An ideal that generates the unit ideal of the localization at `T` is not contained in an ideal
disjoint from `T`. -/
private theorem not_le_of_map_localization_eq_top {B : Type*} [CommRing B] (T : Submonoid B)
    (J q : Ideal B) (hdisj : Disjoint (T : Set B) q)
    (h : Ideal.map (algebraMap B (Localization T)) J = ⊤) : ¬ J ≤ q := fun hle ↦
  (IsLocalization.map_algebraMap_ne_top_iff_disjoint T (Localization T) q).2 hdisj
    (top_unique (h ▸ Ideal.map_mono hle))

/-- A geometrically integral fibre is a domain. -/
private theorem isDomain_fiber_of_isGeometricallyIntegral {R S : Type u} [CommRing R]
    [CommRing S] [Algebra R S] (p : Ideal R) [p.IsPrime]
    (hgeom : Algebra.IsGeometricallyIntegral p.ResidueField (p.Fiber S)) :
    IsDomain (p.Fiber S) := by
  have _ : IsDomain (p.Fiber S ⊗[p.ResidueField] p.ResidueField) :=
    (Algebra.isGeometricallyIntegral_iff_isDomain_tensorProduct p.ResidueField
      (p.Fiber S)).mp hgeom p.ResidueField
  exact (Algebra.TensorProduct.rid p.ResidueField p.ResidueField
    (p.Fiber S)).symm.toRingEquiv.injective.isDomain _

/-- Let `S` be flat and projective over `R` and let `p` be a prime with integral fibre. An element
of `S` that vanishes in the localization at `pS` vanishes in the localization at `p`. -/
private theorem mkLinearMap_atPrime_eq_zero_of_atExtended_eq_zero {R S : Type u} [CommRing R]
    [CommRing S] [Algebra R S] [Module.Flat R S] [Module.Projective R S] (p : Ideal R)
    [p.IsPrime] (hdom : IsDomain (p.Fiber S))
    [hq : (Ideal.map (algebraMap R S) p).IsPrime] (x : S)
    (hx : LocalizedModule.mkLinearMap (Ideal.map (algebraMap R S) p).primeCompl S x = 0) :
    LocalizedModule.mkLinearMap p.primeCompl S x = 0 := by
  obtain ⟨s, hsx⟩ := (IsLocalizedModule.eq_zero_iff
    (Ideal.map (algebraMap R S) p).primeCompl
    (LocalizedModule.mkLinearMap (Ideal.map (algebraMap R S) p).primeCompl S)).mp hx
  have hinj := Module.Projective.injective_lsmul_localizedModule p hdom (s := (s : S)) s.2
  have hmap : (LocalizedModule.map p.primeCompl
      ((LinearMap.lsmul S S (s : S)).restrictScalars R))
        (LocalizedModule.mkLinearMap p.primeCompl S x) =
      LocalizedModule.mkLinearMap p.primeCompl S ((s : S) * x) := by
    change (IsLocalizedModule.map p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl S)
      (LocalizedModule.mkLinearMap p.primeCompl S)
      ((LinearMap.lsmul S S (s : S)).restrictScalars R))
      (LocalizedModule.mk x 1) = LocalizedModule.mk ((s : S) * x) 1
    convert (IsLocalizedModule.map_LocalizedModules
      (S := p.primeCompl) ((LinearMap.lsmul S S (s : S)).restrictScalars R) x 1) using 1
    rfl
  refine hinj ?_
  rw [hmap, show (s : S) * x = 0 from by
    simpa only [Submonoid.smul_def, smul_eq_mul] using hsx]
  simp

/-- An element of a module that vanishes in the localization at every prime `p` with `f ∉ p`
vanishes in the localization away from `f`. -/
private theorem mkLinearMap_away_eq_zero_of_atPrime_eq_zero {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (f : R) (x : M)
    (h : ∀ (p : Ideal R) (_hp : p.IsPrime), f ∉ p →
      LocalizedModule.mkLinearMap p.primeCompl M x = 0) :
    LocalizedModule.mkLinearMap (Submonoid.powers f) M x = 0 := by
  classical
  by_contra hx
  have hdisj : Disjoint ((R ∙ x).annihilator : Set R) (Submonoid.powers f : Set R) := by
    rw [Set.disjoint_left]
    intro y hyI hyP
    refine hx ((IsLocalizedModule.eq_zero_iff (Submonoid.powers f)
      (LocalizedModule.mkLinearMap (Submonoid.powers f) M)).mpr ?_)
    exact ⟨⟨y, hyP⟩, (Submodule.mem_annihilator_span_singleton x y).mp hyI⟩
  obtain ⟨p, hp, hIp, hpd⟩ :=
    Ideal.exists_le_prime_disjoint (R ∙ x).annihilator (Submonoid.powers f) hdisj
  have hf : f ∉ p := fun hfp ↦ (Set.disjoint_left.mp hpd) hfp (Submonoid.mem_powers f)
  have _ : p.IsPrime := hp
  obtain ⟨s, hsx⟩ := (IsLocalizedModule.eq_zero_iff p.primeCompl
    (LocalizedModule.mkLinearMap p.primeCompl M)).mp (h p hp hf)
  exact s.2 (hIp ((Submodule.mem_annihilator_span_singleton x s.1).mpr hsx))

/-- Let `M` be free of rank `r` at every prime `pS` with `f ∉ p`. Then the elements of the Fitting
ideal of `M` of index `r - 1` vanish away from `f`. -/
private theorem fittingIdeal_pred_away_eq_zero {R S : Type u} {M : Type v} [CommRing R]
    [CommRing S] [Algebra R S] [Module.Flat R S] [Module.Projective R S] [AddCommGroup M]
    [Module S M] [Module.Finite S M] (f : R) (r : ℕ)
    (hfibre : ∀ (p : Ideal R) (hp : p.IsPrime),
      letI := hp
      Algebra.IsGeometricallyIntegral p.ResidueField (p.Fiber S))
    (hrank : ∀ (p : Ideal R) (hp : p.IsPrime), f ∉ p →
      letI := hp
      let q := Ideal.map (algebraMap R S) p
      ∀ hq : q.IsPrime,
        letI := hq
        Nonempty
          (LocalizedModule q.primeCompl M ≃ₗ[Localization q.primeCompl]
            (Fin r → Localization q.primeCompl)))
    {x : S} (hx : x ∈ Module.fittingIdeal (R := S) (M := M) ((r : ℤ) - 1)) :
    LocalizedModule.mkLinearMap (Submonoid.powers f) S x = 0 := by
  classical
  refine mkLinearMap_away_eq_zero_of_atPrime_eq_zero f x fun p hp hf ↦ ?_
  have _ : p.IsPrime := hp
  have hdom : IsDomain (p.Fiber S) := isDomain_fiber_of_isGeometricallyIntegral p (hfibre p hp)
  have hq : (Ideal.map (algebraMap R S) p).IsPrime :=
    Ideal.isPrime_map_of_flat_of_isDomain_fiber p hdom
  have _ : (Ideal.map (algebraMap R S) p).IsPrime := hq
  have hmap : Ideal.map
      (algebraMap S (Localization (Ideal.map (algebraMap R S) p).primeCompl))
      (Module.fittingIdeal (R := S) (M := M) ((r : ℤ) - 1)) = ⊥ := by
    rw [← fittingIdeal_localizedModule_eq_map,
      Module.fittingIdeal_eq_of_linearEquiv_int (hrank p hp hf hq).some,
        Module.fittingIdeal_fin_eq_bot_or_top]
    simp
  refine mkLinearMap_atPrime_eq_zero_of_atExtended_eq_zero p hdom x ?_
  have hmem : (algebraMap S (Localization (Ideal.map (algebraMap R S) p).primeCompl)) x ∈
      Ideal.map (algebraMap S (Localization (Ideal.map (algebraMap R S) p).primeCompl))
        (Module.fittingIdeal (R := S) (M := M) ((r : ℤ) - 1)) :=
    Ideal.mem_map_of_mem _ hx
  rw [hmap] at hmem
  obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff
    (Ideal.map (algebraMap R S) p).primeCompl
    (Localization (Ideal.map (algebraMap R S) p).primeCompl) x).mp (Ideal.mem_bot.mp hmem)
  refine (IsLocalizedModule.eq_zero_iff (Ideal.map (algebraMap R S) p).primeCompl
    (LocalizedModule.mkLinearMap (Ideal.map (algebraMap R S) p).primeCompl S)).mpr ?_
  exact ⟨t, by simpa only [Submonoid.smul_def, smul_eq_mul] using ht⟩

/-- An ideal contained in `(b)` and containing `g * b` generates `(b)` in the localization away from
`g`. -/
private theorem map_ideal_eq_span_of_le_and_mul_mem {B T : Type*} [CommRing B] [CommRing T]
    [Algebra B T] (J : Ideal B) (b g : B) [IsLocalization.Away g T] (hJ : J ≤ Ideal.span {b})
    (hgb : g * b ∈ J) :
    Ideal.map (algebraMap B T) J = Ideal.span {algebraMap B T b} := by
  refine le_antisymm ?_ ?_
  · calc
      Ideal.map (algebraMap B T) J ≤ Ideal.map (algebraMap B T) (Ideal.span {b}) :=
        Ideal.map_mono hJ
      _ = Ideal.span {algebraMap B T b} := by rw [Ideal.map_span]; simp
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have hmul : algebraMap B T b * algebraMap B T g ∈ Ideal.map (algebraMap B T) J := by
      rw [← map_mul, mul_comm]
      exact Ideal.mem_map_of_mem (algebraMap B T) hgb
    exact ((Ideal.map (algebraMap B T) J).mul_unit_mem_iff_mem
      (IsLocalization.Away.algebraMap_isUnit g)).mp hmul

/-- An ideal whose elements vanish away from `f` generates the zero ideal of an algebra in which `f`
is a unit. -/
private theorem ideal_map_eq_bot_of_away_torsion {R S T : Type*} [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] (f : R)
    (J : Ideal S)
    (h : ∀ x ∈ J, LocalizedModule.mkLinearMap (Submonoid.powers f) S x = 0)
    (hunit : IsUnit (algebraMap R T f)) :
    Ideal.map (algebraMap S T) J = ⊥ := by
  refine (Ideal.map_eq_bot_iff_le_ker (algebraMap S T)).2 fun x hx ↦ ?_
  rw [RingHom.mem_ker]
  obtain ⟨s, hsx⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers f)
    (LocalizedModule.mkLinearMap (Submonoid.powers f) S)).mp (h x hx)
  obtain ⟨_, ⟨n, rfl⟩⟩ := s
  have hfx : (algebraMap R S f) ^ n * x = 0 := by
    simpa only [Submonoid.smul_def, Algebra.smul_def, map_pow] using hsx
  have hzero : (algebraMap R T f) ^ n * (algebraMap S T x) = 0 := by
    simpa only [map_mul, map_pow, map_zero, IsScalarTower.algebraMap_apply R S T] using
      congrArg (algebraMap S T) hfx
  exact (hunit.pow n).mul_right_eq_zero.mp hzero

/-- An ideal that vanishes in the localization away from a nonzerodivisor is zero. -/
private theorem ideal_eq_bot_of_map_away_eq_bot {R : Type*} [CommRing R] (a : R)
    (ha : a ∈ nonZeroDivisors R) (J : Ideal R)
    (hJ : Ideal.map (algebraMap R (Localization.Away a)) J = ⊥) :
    J = ⊥ := by
  have hinj : Function.Injective (algebraMap R (Localization.Away a)) :=
    IsLocalization.injectiveₛ (M := Submonoid.powers a) (Localization.Away a) (by
      intro c hc
      obtain ⟨n, hn⟩ := hc
      simpa [hn] using IsRegular.pow n (isRegular_iff_mem_nonZeroDivisors.mpr ha))
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  have hxmap : (algebraMap R (Localization.Away a)) x = 0 := by
    have hx' : (algebraMap R (Localization.Away a)) x ∈
        Ideal.map (algebraMap R (Localization.Away a)) J :=
      Ideal.mem_map_of_mem _ hx
    rw [hJ] at hx'
    exact Ideal.mem_bot.mp hx'
  exact Ideal.mem_bot.mpr (hinj (by simpa using hxmap))

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- If the fibres of `S` over `R` are geometrically integral, then the fibres of `S ⊗[R] A` over an
`R`-algebra `A` are domains. -/
theorem isDomain_fiber_baseChange {R S A : Type u} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A]
    (hfibre : ∀ (p : Ideal R) (hp : p.IsPrime),
      letI := hp
      Algebra.IsGeometricallyIntegral p.ResidueField (p.Fiber S))
    (p' : Ideal A) [p'.IsPrime] :
    letI : Algebra A (S ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
    IsDomain (p'.Fiber (S ⊗[R] A)) := by
  let B := S ⊗[R] A
  let : Algebra A B := Algebra.TensorProduct.rightAlgebra
  let p : Ideal R := p'.comap (algebraMap R A)
  let : p.IsPrime := Ideal.IsPrime.comap (algebraMap R A)
  let : Algebra p.ResidueField p'.ResidueField :=
    (Ideal.ResidueField.mapₐ p p' (Algebra.ofId R A) rfl).toRingHom.toAlgebra
  let : Module p.ResidueField p'.ResidueField :=
    (inferInstance : Algebra p.ResidueField p'.ResidueField).toModule
  let : IsScalarTower R p.ResidueField p'.ResidueField :=
    .of_algebraMap_eq fun x ↦
      ((Ideal.ResidueField.mapₐ p p' (Algebra.ofId R A) rfl).commutes x).symm
  let : Algebra.IsPushout R S A B := inferInstance
  let e : (p'.ResidueField ⊗[p.ResidueField] p.Fiber S) ≃+* p'.Fiber B :=
    (Algebra.TensorProduct.cancelBaseChange R p.ResidueField p'.ResidueField
      p'.ResidueField S).toRingEquiv.trans
      ((Algebra.TensorProduct.comm R p'.ResidueField S).toRingEquiv.trans
        ((Algebra.IsPushout.cancelBaseChangeAlg R S A B p'.ResidueField).symm.toRingEquiv.trans
          (Algebra.TensorProduct.comm A B p'.ResidueField).toRingEquiv))
  have hright : IsDomain (p.Fiber S ⊗[p.ResidueField] p'.ResidueField) :=
    (Algebra.isGeometricallyIntegral_iff_isDomain_tensorProduct
      p.ResidueField (p.Fiber S)).mp (hfibre p inferInstance) p'.ResidueField
  have hleft : IsDomain (p'.ResidueField ⊗[p.ResidueField] p.Fiber S) :=
    (Algebra.TensorProduct.comm p.ResidueField p'.ResidueField
      (p.Fiber S)).toRingEquiv.injective.isDomain _
  exact e.symm.injective.isDomain _

/-- Let `N → M` be surjective and bijective away from `f`, and let `p` be a prime of `R` with
`f ∉ p` such that `pS` is prime. If `M` is free of rank `r` at `pS`, then `pS` does not contain the
Fitting ideal of `N` of index `r`. -/
private theorem not_fittingIdeal_le_map {R S N : Type u} {M : Type v} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    [Module.Finite S N] (f : R) (r : ℕ) (p : Ideal R) (hf : f ∉ p)
    [hp : (Ideal.map (algebraMap R S) p).IsPrime] [p.IsPrime] (q : N →ₗ[S] M)
    (hq : Function.Surjective q)
    (hqf : Function.Bijective (LocalizedModule.map (Submonoid.powers (algebraMap R S f)) q))
    (hfree : Nonempty
      (LocalizedModule (Ideal.map (algebraMap R S) p).primeCompl M
        ≃ₗ[Localization (Ideal.map (algebraMap R S) p).primeCompl]
          (Fin r → Localization (Ideal.map (algebraMap R S) p).primeCompl))) :
    ¬ Module.fittingIdeal (R := S) (M := N) (r : ℤ) ≤ Ideal.map (algebraMap R S) p := by
  let 𝔮 := Ideal.map (algebraMap R S) p
  have hcomap : 𝔮.comap (algebraMap R S) = p :=
    comap_map_eq_of_flat_isPrime (algebraMap R S)
      (RingHom.flat_algebraMap_iff.mpr inferInstance) p hp
  have hf𝔮 : algebraMap R S f ∉ 𝔮 := fun h ↦ hf (by rwa [← hcomap])
  have hbij : Function.Bijective (LocalizedModule.map 𝔮.primeCompl q) :=
    bijective_localizedModule_map_of_le (Submonoid.powers (algebraMap R S f)) 𝔮.primeCompl
      (Submonoid.powers_le.mpr hf𝔮) q hq hqf
  refine not_le_of_map_localization_eq_top 𝔮.primeCompl _ 𝔮
    (Set.disjoint_left.mpr fun _ hx hxq ↦ hx hxq) ?_
  rw [← fittingIdeal_localizedModule_eq_map,
    Module.fittingIdeal_eq_of_linearEquiv_int ((LinearEquiv.ofBijective _ hbij).trans hfree.some),
    Module.fittingIdeal_fin_eq_bot_or_top]
  simp

/-- Let `C → P` be surjective and suppose that `b` is regular on `P`, that the Fitting ideal of `C`
of index `r` is contained in `(b)` and that it contains `g * b`. Then a prime without `g` does not
contain the Fitting ideal of `P` of index `r`. -/
private theorem not_fittingIdeal_le_of_surjective {B : Type u} {C : Type v} {P : Type w}
    [CommRing B] [AddCommGroup C] [Module B C] [AddCommGroup P] [Module B P] [Module.Finite B C]
    [Module.Finite B P] (r : ℕ) (b g : B)
    (hle : Module.fittingIdeal (R := B) (M := C) (r : ℤ) ≤ Ideal.span {b})
    (hg : g * b ∈ Module.fittingIdeal (R := B) (M := C) (r : ℤ)) (q : C →ₗ[B] P)
    (hq : Function.Surjective q) (hb : ∀ x : P, b • x = 0 → x = 0) (𝔮 : Ideal B) [𝔮.IsPrime]
    (hg𝔮 : g ∉ 𝔮) : ¬ Module.fittingIdeal (R := B) (M := P) (r : ℤ) ≤ 𝔮 := by
  let T := Localization.Away g
  have hC : Module.fittingIdeal (R := T) (M := LocalizedModule.Away g C) (r : ℤ) =
      Ideal.span {algebraMap B T b} := by
    rw [fittingIdeal_localizedModule_eq_map]
    exact map_ideal_eq_span_of_le_and_mul_mem _ b g hle hg
  have hbP (x : LocalizedModule.Away g P) (hx : algebraMap B T b • x = 0) : x = 0 := by
    refine smul_eq_zero_of_localizedModule (Submonoid.powers g) b hb x ?_
    simpa only [IsScalarTower.algebraMap_smul] using hx
  have hP : Module.fittingIdeal (R := T) (M := LocalizedModule.Away g P) (r : ℤ) = ⊤ :=
    fittingIdeal_eq_top_of_surjective_of_regular (LocalizedModule.map (Submonoid.powers g) q)
      (localizedModule_map_surjective (Submonoid.powers g) q hq) r (algebraMap B T b) hC hbP
  have hdisj : Disjoint (Submonoid.powers g : Set B) (𝔮 : Set B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hx
    exact hg𝔮 (Ideal.IsPrime.mem_of_pow_mem inferInstance n hx)
  refine not_le_of_map_localization_eq_top (Submonoid.powers g) _ 𝔮 hdisj ?_
  rw [← fittingIdeal_localizedModule_eq_map]
  exact hP

/-- Let `B` be an `S`-algebra in which the image `c` of `f * b` is regular. If the elements of the
Fitting ideal of `M` of index `r - 1` vanish away from `f`, then that Fitting ideal of `B ⊗[S] M`
modulo `c`-power torsion is zero. -/
private theorem fittingIdeal_pred_quotient_torsion_eq_bot {R S B : Type u} {M : Type v}
    [CommRing R] [CommRing S] [CommRing B] [Algebra R S] [Algebra S B] [Algebra R B]
    [IsScalarTower R S B] [AddCommGroup M] [Module S M] [Module.Finite S M] (f b : R) (r : ℕ)
    (hlow : ∀ x ∈ Module.fittingIdeal (R := S) (M := M) ((r : ℤ) - 1),
      LocalizedModule.mkLinearMap (Submonoid.powers f) S x = 0)
    (hreg : algebraMap S B (algebraMap R S (f * b)) ∈ nonZeroDivisors B) :
    Module.fittingIdeal (R := B) (M := (B ⊗[S] M) ⧸ Submodule.torsion' B (B ⊗[S] M)
      (Submonoid.powers (algebraMap S B (algebraMap R S (f * b))))) ((r : ℤ) - 1) = ⊥ := by
  let c := algebraMap S B (algebraMap R S (f * b))
  let T := Localization.Away c
  let U : Submodule B (B ⊗[S] M) := Submodule.torsion' B (B ⊗[S] M) (Submonoid.powers c)
  let e : (T ⊗[B] ((B ⊗[S] M) ⧸ U)) ≃ₗ[T] (T ⊗[S] M) :=
    baseChangeQuotEquiv (R := S) (A := B) (S := T) (M := M) c U le_rfl
  have hf : IsUnit (algebraMap R T f) := by
    have hc : IsUnit (algebraMap B T c) := IsLocalization.map_units T ⟨c, Submonoid.mem_powers c⟩
    have hmul : algebraMap B T c = algebraMap R T f * algebraMap R T b := by
      simp [c, map_mul, IsScalarTower.algebraMap_apply R S B, IsScalarTower.algebraMap_apply R B T]
    exact isUnit_of_mul_isUnit_left (hmul ▸ hc)
  refine ideal_eq_bot_of_map_away_eq_bot c hreg _ ?_
  rw [← fittingIdeal_tensor_eq_map, Module.fittingIdeal_eq_of_linearEquiv_int e,
    fittingIdeal_tensor_eq_map]
  exact ideal_map_eq_bot_of_away_torsion f _ hlow hf

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Let `I` be the ideal of coefficients of `J ⊆ S`. If `I` generates `(b)` in an `R`-algebra `A`,
then the extension of `J` to `S ⊗[R] A` is contained in `(b)`. -/
private theorem map_le_span_of_coefficientIdeal {R S A : Type u} [CommRing R] [CommRing S]
    [CommRing A] [Algebra R S] [Algebra R A] (J : Ideal S) (I : Ideal R)
    (hJ : J ≤ Ideal.map (algebraMap R S) I) (b : A)
    (hI : Ideal.map (algebraMap R A) I = Ideal.span {b}) :
    Ideal.map (algebraMap S (S ⊗[R] A)) J ≤ Ideal.span {algebraMap A (S ⊗[R] A) b} := by
  have hcomm : (algebraMap S (S ⊗[R] A)).comp (algebraMap R S) =
      (algebraMap A (S ⊗[R] A)).comp (algebraMap R A) :=
    Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
  refine (Ideal.map_mono hJ).trans (le_of_eq ?_)
  rw [Ideal.map_map, hcomm, ← Ideal.map_map, hI, Ideal.map_span, Set.image_singleton]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Let `I` be the ideal of coefficients of `J ⊆ S`. Suppose that `I` generates `(b)` in an
`R`-algebra `A` and that `b` is regular. For every proper ideal `p'` of `A` there is an element `g`
outside the extension of `p'` such that `g * b` is in the extension of `J`. -/
private theorem exists_notMem_map_mul_mem_map {R S A : Type u} [CommRing R] [CommRing S]
    [CommRing A] [Algebra R S] [Algebra R A] [Module.Projective R S] (J : Ideal S) (I : Ideal R)
    (hcontent : ∀ K : Ideal R, J ≤ Ideal.map (algebraMap R S) K ↔ I ≤ K) (b : A)
    (hb : b ∈ nonZeroDivisors A) (hI : Ideal.map (algebraMap R A) I = Ideal.span {b})
    (p' : Ideal A) (hp' : p' ≠ ⊤) :
    ∃ g : S ⊗[R] A, g ∉ Ideal.map (algebraMap A (S ⊗[R] A)) p' ∧
      g * algebraMap A (S ⊗[R] A) b ∈ Ideal.map (algebraMap S (S ⊗[R] A)) J := by
  by_contra hcon
  push Not at hcon
  have hJ : Ideal.map (algebraMap S (S ⊗[R] A)) J ≤
      Ideal.map (algebraMap A (S ⊗[R] A)) (Ideal.span {b} * p') := by
    intro y hy
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp
      (map_le_span_of_coefficientIdeal J I ((hcontent I).2 le_rfl) b hI hy)
    rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton]
    refine Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (not_not.mp fun hz ↦ ?_)
    exact hcon z hz (mul_comm z _ ▸ hy)
  obtain ⟨z, hz, hzb⟩ := Ideal.mem_span_singleton_mul.mp
    (coefficientIdeal_baseChange_le J I hcontent _ hJ (hI ▸ Ideal.mem_span_singleton_self b))
  have hz1 : z = 1 := by
    refine sub_eq_zero.mp ((mem_nonZeroDivisors_iff_left.mp hb) (z - 1) ?_)
    rw [mul_sub, mul_one, hzb, sub_self]
  exact hp' (p'.eq_top_iff_one.mpr (hz1 ▸ hz))

/-- If `S` is flat over `R`, then `S ⊗[R] A` is flat over an `R`-algebra `A`. -/
private theorem flat_tensorProduct_rightAlgebra {R S A : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] [CommRing A] [Algebra R A] :
    letI : Algebra A (S ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
    Module.Flat A (S ⊗[R] A) :=
  let : Algebra A (S ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
  let e : (A ⊗[R] S) ≃ₐ[A] S ⊗[R] A :=
    AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm R A S).toRingEquiv) fun _ ↦ rfl
  Module.Flat.of_linearEquiv e.symm.toLinearEquiv

/-- If `S` is flat over `R`, then a nonzerodivisor of an `R`-algebra `A` is one of `S ⊗[R] A`. -/
private theorem algebraMap_mem_nonZeroDivisors_tensorProduct {R S A : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [Module.Flat R S] [CommRing A] [Algebra R A] {a : A}
    (ha : a ∈ nonZeroDivisors A) :
    letI : Algebra A (S ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
    algebraMap A (S ⊗[R] A) a ∈ nonZeroDivisors (S ⊗[R] A) := by
  let : Algebra A (S ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
  have : Module.Flat A (S ⊗[R] A) := flat_tensorProduct_rightAlgebra
  have hreg : IsSMulRegular (S ⊗[R] A) (algebraMap A (S ⊗[R] A) a) :=
    IsSMulRegular.of_flat (S := S ⊗[R] A) (isRegular_iff_mem_nonZeroDivisors.mpr ha).left
  exact mem_nonZeroDivisors_iff_left.mpr fun x hx ↦
    (isSMulRegular_iff_right_eq_zero_of_smul.mp hreg) x hx

/-- If the Fitting ideal of a finite module `M` of index `r` is not contained in a prime `q` and
that of index `r - 1` is zero, then `M` is free of rank `r` away from some `h ∉ q`. -/
private theorem exists_away_linearEquiv_of_fittingIdeal {R : Type u} {M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (r : ℕ) (q : Ideal R) [q.IsPrime]
    (hr : ¬ Module.fittingIdeal (R := R) (M := M) (r : ℤ) ≤ q)
    (h0 : Module.fittingIdeal (R := R) (M := M) ((r : ℤ) - 1) = ⊥) :
    ∃ h : R, h ∉ q ∧ Nonempty (LocalizedModule (Submonoid.powers h) M ≃ₗ[Localization.Away h]
      (Fin r → Localization.Away h)) := by
  obtain ⟨h, hh, v, hv⟩ :=
    ((Module.fittingIdeal_local_generation_tfae (R := R) (M := M) r q).out 1 4).mp hr
  have h0' : Module.fittingIdeal (R := Localization.Away h)
      (M := LocalizedModule.Away h M) ((r : ℤ) - 1) = ⊥ := by
    rw [fittingIdeal_localizedModule_eq_map, h0, Ideal.map_bot]
  obtain ⟨basis⟩ := Module.basis_of_span_eq_top_of_fittingIdeal_eq_bot r v hv h0'
  exact ⟨h, hh, ⟨basis.repr.trans
    (Finsupp.linearEquivFunOnFinite (Localization.Away h) (Localization.Away h) (Fin r))⟩⟩

/-- Let `N → M` be surjective, let `I'` be the ideal of coefficients of the Fitting ideal of `N` of
index `r` and let `b ∈ I'`. Suppose that the elements of the Fitting ideal of `M` of index `r - 1`
vanish away from `f`. On the chart of the blowup of `f I'` at `f * b`, the strict transform of `M`
is free of rank `r` near the generic points of the fibres. -/
private theorem exists_away_basis_strictTransform {R S N : Type u} {M : Type v} [CommRing R]
    [CommRing S] [Algebra R S] [Module.Flat R S] [Module.Projective R S] [AddCommGroup M]
    [Module S M] [Module.Finite S M] [AddCommGroup N] [Module S N] [Module.Finite S N]
    (hfibre : ∀ (p : Ideal R) (hp : p.IsPrime),
      letI := hp
      Algebra.IsGeometricallyIntegral p.ResidueField (p.Fiber S))
    (I' : Ideal R) (f b : R) (r : ℕ) (hb : b ∈ I') (ha : f * b ∈ Ideal.span {f} * I')
    (hcontent : ∀ K : Ideal R, Module.fittingIdeal (R := S) (M := N) (r : ℤ) ≤
      Ideal.map (algebraMap R S) K ↔ I' ≤ K)
    (hlow : ∀ x ∈ Module.fittingIdeal (R := S) (M := M) ((r : ℤ) - 1),
      LocalizedModule.mkLinearMap (Submonoid.powers f) S x = 0)
    (q : N →ₗ[S] M) (hq : Function.Surjective q) :
    letI : Fact (f * b ∈ Ideal.span {f} * I') := ⟨ha⟩
    let R' := Blowup (Ideal.span {f} * I') (f * b)
    let S' := S ⊗[R] R'
    let M' := (S' ⊗[S] M) ⧸ Submodule.torsion' S' (S' ⊗[S] M)
      (Submonoid.powers (algebraMap S S' (algebraMap R S (f * b))))
    ∀ (p' : Ideal R') (_hp' : p'.IsPrime), ∃ g : S',
      g ∉ Ideal.map Algebra.TensorProduct.includeRight p' ∧
      Nonempty (LocalizedModule (Submonoid.powers g) M' ≃ₗ[Localization.Away g]
        (Fin r → Localization.Away g)) := by
  let : Fact (f * b ∈ Ideal.span {f} * I') := ⟨ha⟩
  intro A B P p' hp'
  let : Algebra A B := Algebra.TensorProduct.rightAlgebra
  have : Module.Flat A B := flat_tensorProduct_rightAlgebra
  let c := algebraMap S B (algebraMap R S (f * b))
  have hI' : Ideal.map (algebraMap R A) I' = Ideal.span {algebraMap R A b} :=
    blowup_map_eq_span_of_mul I' f b hb
  have hfb : algebraMap R A (f * b) ∈ nonZeroDivisors A :=
    blowup_image_a_mem_nonZeroDivisors _ (f * b) ha
  have hbreg : algebraMap R A b ∈ nonZeroDivisors A :=
    (mul_mem_nonZeroDivisors.mp (map_mul (algebraMap R A) f b ▸ hfb)).2
  have hc : c = algebraMap A B (algebraMap R A (f * b)) :=
    congrArg (fun h : R →+* B ↦ h (f * b))
      Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
  have hcreg : c ∈ nonZeroDivisors B := hc ▸ algebraMap_mem_nonZeroDivisors_tensorProduct hfb
  have hbP (x : P) (hx : algebraMap A B (algebraMap R A b) • x = 0) : x = 0 := by
    refine smul_eq_zero_of_quotient_torsion' (Submonoid.powers c) ⟨c, Submonoid.mem_powers _⟩ x ?_
    change c • x = 0
    rw [hc, map_mul (algebraMap R A), map_mul (algebraMap A B), mul_smul, hx, smul_zero]
  let 𝔮 : Ideal B := Ideal.map (algebraMap A B) p'
  have : 𝔮.IsPrime :=
    Ideal.isPrime_map_of_flat_of_isDomain_fiber p' (isDomain_fiber_baseChange hfibre p')
  obtain ⟨g, hg𝔮, hg⟩ := exists_notMem_map_mul_mem_map _ I' hcontent _ hbreg hI' p' hp'.ne_top
  have hle := map_le_span_of_coefficientIdeal _ I' ((hcontent I').2 le_rfl) _ hI'
  rw [← fittingIdeal_tensor_eq_map] at hg hle
  have hfit : ¬ Module.fittingIdeal (R := B) (M := P) (r : ℤ) ≤ 𝔮 :=
    not_fittingIdeal_le_of_surjective r _ g hle hg ((Submodule.mkQ _).comp (q.baseChange B))
      ((Submodule.mkQ_surjective _).comp (LinearMap.baseChange_surjective B hq)) hbP 𝔮 hg𝔮
  exact exists_away_linearEquiv_of_fittingIdeal r 𝔮 hfit
    (fittingIdeal_pred_quotient_torsion_eq_bot f b r hlow hcreg)

/-- Let `R → S` be flat and of finite presentation with geometrically integral fibres, let `S` be
projective over `R` and let `f : R`. Let `M` be a finite `S`-module that is of finite presentation
away from `f` and free of rank `r` at every prime `pS` with `f ∉ p`. Then there is a finitely
generated ideal `I` of `R` with `V(I) = V(f)` such that, for every `a ∈ I` with chart `R' = R[I/a]`
and `S' = S ⊗[R] R'`, the quotient of `S' ⊗[S] M` by its `a`-power torsion is free of rank `r` away
from some `g : S'` outside `p'S'`, for every prime `p'` of `R'`. -/
theorem exists_fg_ideal_forall_blowup_chart_exists_away_basis_of_projective
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S] [Module.Flat R S] [Module.Projective R S]
    (M : Type v) [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
    [Module.Finite S M] (f : R) (r : ℕ)
    (hfibre : ∀ (p : Ideal R) (hp : p.IsPrime),
      letI := hp
      Algebra.IsGeometricallyIntegral p.ResidueField (p.Fiber S))
    (hfp : Module.FinitePresentation (Localization.Away (algebraMap R S f))
      (LocalizedModule (Submonoid.powers (algebraMap R S f)) M))
    (hrank : ∀ (p : Ideal R) (hp : p.IsPrime), f ∉ p →
      letI := hp
      let q := Ideal.map (algebraMap R S) p
      ∀ hq : q.IsPrime,
        letI := hq
        Nonempty
          (LocalizedModule q.primeCompl M ≃ₗ[Localization q.primeCompl]
            (Fin r → Localization q.primeCompl))) :
    ∃ I : Ideal R, I.FG ∧
      (∀ (p : Ideal R), p.IsPrime → (f ∈ p ↔ I ≤ p)) ∧
      ∀ (a : R) (ha : a ∈ I),
        letI : Fact (a ∈ I) := ⟨ha⟩
        let R' := Blowup I a
        let S' := S ⊗[R] R'
        let N := S' ⊗[S] M
        let M' := N ⧸ Submodule.torsion' S' N
          (Submonoid.powers (algebraMap S S' (algebraMap R S a)))
        ∀ (p' : Ideal R') (_hp' : p'.IsPrime), ∃ g : S',
          g ∉ Ideal.map Algebra.TensorProduct.includeRight p' ∧
          Nonempty
            (LocalizedModule (Submonoid.powers g) M' ≃ₗ[Localization.Away g]
              (Fin r → Localization.Away g)) := by
  obtain ⟨n, K, hKfg, q, hq, hqf⟩ :=
    exists_finitePresentation_bijective_away (algebraMap R S f) hfp
  have : Module.FinitePresentation S ((Fin n → S) ⧸ K) :=
    Module.finitePresentation_of_free_of_surjective K.mkQ K.mkQ_surjective
      (K.ker_mkQ.symm ▸ hKfg)
  obtain ⟨I', hI'fg, hI'content⟩ := exists_fg_coefficientIdeal_of_projective (R := R) (S := S)
    (Module.fittingIdeal (R := S) (M := (Fin n → S) ⧸ K) (r : ℤ))
    ((Module.fittingIdeal_basic_properties.{u, u, u, u} (R := S)
      (M := (Fin n → S) ⧸ K)).2.2.2.1 inferInstance r)
  refine ⟨Ideal.span {f} * I', (Submodule.fg_span (Set.finite_singleton f)).mul hI'fg,
    fun p hp ↦ ⟨fun hfp ↦ Ideal.mul_le_left.trans
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfp)), fun hIp ↦ ?_⟩, fun a ha ↦ ?_⟩
  · by_contra hfn
    have hI'p : I' ≤ p :=
      (hp.mul_le.mp hIp).resolve_left fun h ↦ hfn (h (Ideal.mem_span_singleton_self f))
    have hqprime : (Ideal.map (algebraMap R S) p).IsPrime :=
      Ideal.isPrime_map_of_flat_of_isDomain_fiber p
        (isDomain_fiber_of_isGeometricallyIntegral p (hfibre p hp))
    exact not_fittingIdeal_le_map f r p hfn q hq hqf (hrank p hp hfn hqprime)
      ((hI'content p).2 hI'p)
  · obtain ⟨b, hb, rfl⟩ := Ideal.mem_span_singleton_mul.mp ha
    exact exists_away_basis_strictTransform hfibre I' f b r hb ha hI'content
      (fun _ hx ↦ fittingIdeal_pred_away_eq_zero f r hfibre hrank hx) q hq

/-- Geometric integrality is invariant under isomorphisms of algebras. -/
theorem Algebra.IsGeometricallyIntegral.of_algEquiv {k A B : Type u} [Field k] [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B)
    (h : Algebra.IsGeometricallyIntegral k A) :
    Algebra.IsGeometricallyIntegral k B := by
  rw [Algebra.isGeometricallyIntegral_iff_isDomain_tensorProduct] at h ⊢
  intro K _ _
  have _ : IsDomain (A ⊗[k] K) := h K
  exact (Algebra.TensorProduct.congr e.symm AlgEquiv.refl).toRingEquiv.toMulEquiv.isDomain _
