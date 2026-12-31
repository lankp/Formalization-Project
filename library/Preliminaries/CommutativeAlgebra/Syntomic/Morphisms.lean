/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Syntomic/Morphisms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Preliminaries.CommutativeAlgebra.Sequence.RegularLocus
public import Preliminaries.CommutativeAlgebra.Syntomic.SyntomicAt
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Relative
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.RelativeConormal
public import Preliminaries.CommutativeAlgebra.NaiveCotangent.Localization
public import Preliminaries.CommutativeAlgebra.RelativeDimension.BaseChange
public import Preliminaries.CommutativeAlgebra.RelativeDimension.Semicontinuity
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.LocalProperties.FinitePresentation

/-!
# Syntomic ring maps: descent, composition and lifting

## Main results

* `Algebra.IsRelativeGlobalCompleteIntersection.comp`, `Algebra.Syntomic.comp`: both classes of ring
  maps are stable under composition.
* `Algebra.Presentation.isRelativeGlobalCompleteIntersection_comp`: the composite of two
  presentations that are relative global complete intersections is one.
* `Algebra.Syntomic.exists_span_eq_top_algEquiv_quotient`: a syntomic algebra over `R/I` is locally
  the reduction modulo `I` of a relative global complete intersection over `R`.
* `ringKrullDim_le_add_of_ringKrullDim_fiber_le`: `dim B ≤ dim A + sup dim(κ(𝔮) ⊗_A B)` for a map
  `A → B` of Noetherian rings.

## References

* [Stacks Project, Tag 00SU](https://stacks.math.columbia.edu/tag/00SU)
* [Stacks Project, Tag 00SZ](https://stacks.math.columbia.edu/tag/00SZ)
* [Stacks Project, Tag 00T0](https://stacks.math.columbia.edu/tag/00T0)
* [Stacks Project, Tag 07BT](https://stacks.math.columbia.edu/tag/07BT)
-/

@[expose] public section

universe u v

open TensorProduct

/-! ### Dimension of fibres -/

/-- The preimage of the image of an ideal under a surjection is the ideal, if it contains the
kernel. -/
private theorem comap_map_eq_of_ker_le {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Surjective f) {I : Ideal R} (hker : RingHom.ker f ≤ I) :
    (I.map f).comap f = I := by
  rw [Ideal.comap_map_of_surjective _ hf, sup_eq_left, ← RingHom.ker_eq_comap_bot]
  exact hker

private theorem Ideal.height_map_quotient_le_ringKrullDim_fiber_aux {A B : Type*} [CommRing A]
    [CommRing B] [Algebra A B] {M : Ideal B} [M.IsPrime] :
    let 𝔮 := M.under A
    let J := 𝔮.map (algebraMap A B)
    ∀ [hP : (M.map (Ideal.Quotient.mk J)).IsPrime]
      (hcomap : comap (Quotient.mk J) (map (Quotient.mk J) M) = M),
    let x : PrimeSpectrum (B ⧸ J) := ⟨_, hP⟩
    let f : Set.Iic x → PrimeSpectrum (𝔮.Fiber B) := fun P ↦
      PrimeSpectrum.primesOverOrderIsoFiber A B 𝔮
        ⟨P.1.asIdeal.comap (Ideal.Quotient.mk J), Ideal.comap_isPrime _ _, ⟨le_antisymm
          (fun a ha ↦ by
            change algebraMap A B a ∈ P.1.asIdeal.comap (Ideal.Quotient.mk J)
            rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)]
            exact P.1.asIdeal.zero_mem)
          (fun a ha ↦ by
            have : P.1.asIdeal.comap (Ideal.Quotient.mk J) ≤ M :=
              hcomap ▸ Ideal.comap_mono P.2
            exact this ha)⟩⟩
    StrictMono f := by
  intro 𝔮 J hP hcomap x f P P' hlt
  refine (PrimeSpectrum.primesOverOrderIsoFiber A B 𝔮).strictMono ?_
  change P.1.asIdeal.comap (Ideal.Quotient.mk J) < P'.1.asIdeal.comap (Ideal.Quotient.mk J)
  refine lt_of_le_of_ne (Ideal.comap_mono (show P.1.asIdeal ≤ P'.1.asIdeal from hlt.le))
    fun h ↦ hlt.ne (Subtype.ext (PrimeSpectrum.ext ?_))
  have := congrArg (Ideal.map (Ideal.Quotient.mk J)) h
  rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at this

/-- Let `A → B` be a ring map, `M` a prime of `B` and `𝔮 = M ∩ A`. The height of `M/𝔮B` in `B/𝔮B` is
at most the dimension of the fibre `κ(𝔮) ⊗_A B`. -/
theorem Ideal.height_map_quotient_le_ringKrullDim_fiber {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (M : Ideal B) [M.IsPrime] :
    ((M.map (Ideal.Quotient.mk ((M.under A).map (algebraMap A B)))).height : WithBot ℕ∞) ≤
      ringKrullDim ((M.under A).Fiber B) := by
  set 𝔮 := M.under A
  set J := 𝔮.map (algebraMap A B)
  have hJM : J ≤ M := Ideal.map_le_iff_le_comap.mpr le_rfl
  have hker : RingHom.ker (Ideal.Quotient.mk J) ≤ M := by rwa [Ideal.mk_ker]
  have hP : (M.map (Ideal.Quotient.mk J)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hcomap := comap_map_eq_of_ker_le Ideal.Quotient.mk_surjective hker
  set x : PrimeSpectrum (B ⧸ J) := ⟨_, hP⟩
  let f : Set.Iic x → PrimeSpectrum (𝔮.Fiber B) := fun P ↦
    PrimeSpectrum.primesOverOrderIsoFiber A B 𝔮
      ⟨P.1.asIdeal.comap (Ideal.Quotient.mk J), Ideal.comap_isPrime _ _, ⟨le_antisymm
        (fun a ha ↦ by
          change algebraMap A B a ∈ P.1.asIdeal.comap (Ideal.Quotient.mk J)
          rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)]
          exact P.1.asIdeal.zero_mem)
        (fun a ha ↦ by
          have : P.1.asIdeal.comap (Ideal.Quotient.mk J) ≤ M :=
            hcomap ▸ Ideal.comap_mono P.2
          exact this ha)⟩⟩
  have hf : StrictMono f := Ideal.height_map_quotient_le_ringKrullDim_fiber_aux hcomap
  calc ((M.map (Ideal.Quotient.mk J)).height : WithBot ℕ∞)
      = (Order.height x : WithBot ℕ∞) := by rw [← PrimeSpectrum.height_eq_orderHeight]
    _ = Order.krullDim (Set.Iic x) := by rw [Order.height_eq_krullDim_Iic]
    _ ≤ Order.krullDim (PrimeSpectrum (𝔮.Fiber B)) := Order.krullDim_le_of_strictMono f hf
    _ = ringKrullDim (𝔮.Fiber B) := rfl

/-- Let `A → B` be a map of Noetherian rings with `dim A ≤ a` and fibre rings of dimension at most
`b`. Then `dim B ≤ a + b`. -/
theorem ringKrullDim_le_add_of_ringKrullDim_fiber_le {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [IsNoetherianRing A] [IsNoetherianRing B] {a b : ℕ∞} (hA : ringKrullDim A ≤ a)
    (hB : ∀ (𝔮 : Ideal A) [𝔮.IsPrime], ringKrullDim (𝔮.Fiber B) ≤ b) :
    ringKrullDim B ≤ ((a + b : ℕ∞) : WithBot ℕ∞) := by
  rw [ringKrullDim_le_iff_height_le]
  intro M hM
  have : M.LiesOver (M.under A) := ⟨rfl⟩
  have h1 := Ideal.height_le_height_add_of_liesOver (M.under A) M
  have h2 : ((M.under A).height : WithBot ℕ∞) ≤ a :=
    Ideal.height_le_ringKrullDim_of_isPrime.trans hA
  have h3 := (Ideal.height_map_quotient_le_ringKrullDim_fiber (A := A) M).trans (hB (M.under A))
  have h2' : (M.under A).height ≤ a := by exact_mod_cast h2
  have h3' : (M.map (Ideal.Quotient.mk ((M.under A).map (algebraMap A B)))).height ≤ b := by
    exact_mod_cast h3
  exact_mod_cast h1.trans (add_le_add h2' h3')

/-- A prime of the fibre ring `κ(𝔭) ⊗_R S` pulls back to a prime of `S` lying over `𝔭`. -/
private theorem under_comap_includeRight {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (x : PrimeSpectrum (p.Fiber S)) :
    (x.asIdeal.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S)).under R = p := by
  refine Eq.trans ?_ (Ideal.over_def x.asIdeal p).symm
  ext r
  rw [Ideal.under, Ideal.under, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap, AlgHom.commutes]

/-- The dimension of the fibre ring over `𝔭` is the supremum of the relative dimensions at the
primes over `𝔭`; in particular a bound on the latter bounds the former. -/
theorem Algebra.ringKrullDim_fiber_le_of_relativeDimensionAt_le {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] (p : Ideal R) [p.IsPrime] {N : WithBot ℕ∞}
    (hN : ∀ (q : Ideal S) [q.IsPrime], q.under R = p → Algebra.relativeDimensionAt R q ≤ N) :
    ringKrullDim (p.Fiber S) ≤ N := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    TopologicalSpace.topologicalKrullDim_eq_iSup_topologicalKrullDimAt]
  refine iSup_le fun x ↦ ?_
  rw [← Algebra.relativeDimensionAt_eq_topologicalKrullDimAt _ p (under_comap_includeRight p x)
    x.asIdeal rfl]
  exact hN _ (under_comap_includeRight p x)

/-- The fibre of `Spec S → Spec R` through a prime `𝔮` of `S` is nonempty. -/
private theorem nontrivial_fiber_under {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (q : Ideal S) [q.IsPrime] : Nontrivial ((q.under R).Fiber S) := by
  obtain ⟨Q, hQ, -⟩ := Ideal.Fiber.exists_comap_includeRight_eq q (q.under R) rfl
  exact ⟨0, 1, fun h ↦ hQ.ne_top ((Ideal.eq_top_iff_one _).mpr (h ▸ Q.zero_mem))⟩

/-- A nonempty fibre of a relative global complete intersection presentation has dimension
`n - c`, with `c ≤ n`. -/
private theorem le_and_ringKrullDim_fiber_eq {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n c : ℕ} (P : Algebra.Presentation R S (Fin n) (Fin c))
    [hP : P.IsRelativeGlobalCompleteIntersection] (p : Ideal R) [p.IsPrime]
    [Nontrivial (p.Fiber S)] :
    c ≤ n ∧ ringKrullDim (p.Fiber S) = ((n - c : ℕ) : WithBot ℕ∞) :=
  WithBot.le_and_eq_tsub_of_add_natCast_eq
    (by simpa using hP.ringKrullDim_fiber_add_card_eq_card p ‹_›)

/-! ### Descending a presentation along a ring map -/

/-- Two presentations with the same variables and the same relations present isomorphic
algebras: an algebra map carrying the generators of one to the generators of the other is
bijective. -/
theorem Algebra.Presentation.bijective_of_relation_eq {R S S' ι σ : Type*} [CommRing R]
    [CommRing S] [CommRing S'] [Algebra R S] [Algebra R S'] (P : Algebra.Presentation R S ι σ)
    (Q : Algebra.Presentation R S' ι σ) (hrel : Q.relation = P.relation) (Φ : S' →ₐ[R] S)
    (hΦ : ∀ i, Φ (Q.val i) = P.val i) : Function.Bijective Φ := by
  have hcomp (p : MvPolynomial ι R) : Φ (MvPolynomial.aeval Q.val p) =
      MvPolynomial.aeval P.val p := by
    rw [← AlgHom.comp_apply]
    congr 1
    exact MvPolynomial.algHom_ext fun i ↦ by simp [hΦ]
  have hker : Q.ker = P.ker := by
    rw [← Q.span_range_relation_eq_ker, ← P.span_range_relation_eq_ker, hrel]
  refine ⟨fun x y hxy ↦ ?_, fun s ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := Q.algebraMap_surjective x
    obtain ⟨p', rfl⟩ := Q.algebraMap_surjective y
    rw [Algebra.Generators.algebraMap_apply, Algebra.Generators.algebraMap_apply, hcomp,
      hcomp] at hxy
    have hmem : p - p' ∈ Q.ker := by
      rw [hker, Algebra.Generators.ker_eq_ker_aeval_val, RingHom.mem_ker, map_sub, hxy, sub_self]
    rw [Algebra.Generators.ker_eq_ker_aeval_val, RingHom.mem_ker, map_sub, sub_eq_zero] at hmem
    rw [Algebra.Generators.algebraMap_apply, Algebra.Generators.algebraMap_apply]
    exact hmem
  · obtain ⟨p, rfl⟩ := P.algebraMap_surjective s
    exact ⟨MvPolynomial.aeval Q.val p, by rw [hcomp, Algebra.Generators.algebraMap_apply]⟩

/-- If `S = R[x]/(f_1, …, f_c)` and each `f_k` is the image of `f⁰_k` under `R₀ → R`, then
`S = R ⊗_{R₀} R₀[x]/(f⁰_1, …, f⁰_c)`. -/
theorem Algebra.Presentation.isPushout_quotient_of_map_eq {R₀ R S ι σ : Type*} [CommRing R₀]
    [CommRing R] [CommRing S] [Algebra R₀ R] [Algebra R S] (P : Algebra.Presentation R S ι σ)
    (f : σ → MvPolynomial ι R₀)
    (hf : ∀ k, MvPolynomial.map (algebraMap R₀ R) (f k) = P.relation k) [Algebra R₀ S]
    [IsScalarTower R₀ R S] [Algebra (MvPolynomial ι R₀ ⧸ Ideal.span (Set.range f)) S]
    [IsScalarTower R₀ (MvPolynomial ι R₀ ⧸ Ideal.span (Set.range f)) S]
    (hT : ∀ i, algebraMap (MvPolynomial ι R₀ ⧸ Ideal.span (Set.range f)) S
      (Ideal.Quotient.mk _ (MvPolynomial.X i)) = P.val i) :
    Algebra.IsPushout R₀ R (MvPolynomial ι R₀ ⧸ Ideal.span (Set.range f)) S := by
  set T := MvPolynomial ι R₀ ⧸ Ideal.span (Set.range f)
  let Φ : R ⊗[R₀] T →ₐ[R] S := Algebra.TensorProduct.lift (Algebra.ofId R S)
    (IsScalarTower.toAlgHom R₀ T S) fun _ _ ↦ Commute.all _ _
  let Q := (Algebra.Presentation.naive (v := f)).baseChange R
  have hb : Function.Bijective Φ := by
    refine Algebra.Presentation.bijective_of_relation_eq P Q (funext fun k ↦ ?_) Φ fun i ↦ ?_
    · simp [Q, hf]
    · change Φ (1 ⊗ₜ[R₀] (Ideal.Quotient.mk _ (MvPolynomial.X i))) = _
      simp only [Φ, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      exact hT i
  refine ⟨IsBaseChange.of_equiv (AlgEquiv.ofBijective Φ hb).toLinearEquiv fun t ↦ ?_⟩
  change Φ (1 ⊗ₜ t) = algebraMap T S t
  simp [Φ]

/-! ### Coverings by relative global complete intersections -/

/-- Being a global complete intersection over a field is invariant under isomorphism. -/
theorem IsGlobalCompleteIntersection.of_algEquiv {k A B : Type*} [Field k] [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B)
    (h : IsGlobalCompleteIntersection k A) : IsGlobalCompleteIntersection k B := by
  rcases h with hsub | ⟨m, c, F, eA, hcm, hdim⟩
  · exact Or.inl e.toEquiv.symm.subsingleton
  · refine Or.inr ⟨m, c, F, e.symm.trans eA, hcm, ?_⟩
    rw [← ringKrullDim_eq_of_ringEquiv (e : A ≃+* B)]
    exact hdim

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The fibre ring of a principal localization `S_g` is the principal localization of the fibre
ring of `S` at `1 ⊗ g`. -/
noncomputable def Ideal.Fiber.awayAlgEquiv {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (p : Ideal R) [p.IsPrime] (g : S) :
    p.Fiber (Localization.Away g) ≃ₐ[p.ResidueField]
      Localization.Away (Algebra.TensorProduct.includeRight (R := R) (A := p.ResidueField) g) := by
  let K := p.ResidueField
  let Sg := Localization.Away g
  let : Algebra S (K ⊗[R] Sg) := ((algebraMap Sg (K ⊗[R] Sg)).comp (algebraMap S Sg)).toAlgebra
  let : Algebra (K ⊗[R] S) (K ⊗[R] Sg) :=
    (Algebra.TensorProduct.map (AlgHom.id R K) (IsScalarTower.toAlgHom R S Sg)).toRingHom.toAlgebra
  have : IsScalarTower S Sg (K ⊗[R] Sg) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower S (K ⊗[R] S) (K ⊗[R] Sg) := .of_algebraMap_eq fun s ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  have : IsScalarTower R (K ⊗[R] S) (K ⊗[R] Sg) := .of_algebraMap_eq fun r ↦
    ((Algebra.TensorProduct.map (.id R K) (IsScalarTower.toAlgHom R S Sg)).commutes r).symm
  have : IsScalarTower K (K ⊗[R] S) (K ⊗[R] Sg) := .of_algebraMap_eq fun r ↦
    ((Algebra.TensorProduct.map (.id K K) (IsScalarTower.toAlgHom R S Sg)).commutes r).symm
  have h1 : Algebra.IsPushout S Sg (K ⊗[R] S) (K ⊗[R] Sg) :=
    (Algebra.IsPushout.comp_iff R S K (T := Sg) (S' := K ⊗[R] S) (T' := K ⊗[R] Sg)).mp
      inferInstance
  have : IsLocalization (Algebra.algebraMapSubmonoid (K ⊗[R] S) (Submonoid.powers g))
      (K ⊗[R] Sg) := (Algebra.isLocalization_iff_isPushout (Submonoid.powers g) Sg).mpr h1.symm
  have hpow : Algebra.algebraMapSubmonoid (K ⊗[R] S) (Submonoid.powers g) =
      Submonoid.powers (Algebra.TensorProduct.includeRight (R := R) (A := K) g) := by
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
    simp [RingHom.algebraMap_toAlgebra]
  rw [hpow] at this
  exact (IsLocalization.algEquiv (Submonoid.powers
    (Algebra.TensorProduct.includeRight (R := R) (A := K) g)) (K ⊗[R] Sg) _).restrictScalars K

/-- If elements `g` generate the unit ideal of `S` and each `S_g` is a relative global complete
intersection over `R`, then `R → S` is syntomic. -/
theorem Algebra.Syntomic.of_span_eq_top_of_isRelativeGlobalCompleteIntersection {R S : Type*}
    [CommRing R] [CommRing S] [Algebra R S]
    (s : Set S) (hs : Ideal.span s = ⊤)
    (h : ∀ g ∈ s, Algebra.IsRelativeGlobalCompleteIntersection R (Localization.Away g)) :
    Algebra.Syntomic R S := by
  have hsyn (g : S) (hg : g ∈ s) : Algebra.Syntomic R (Localization.Away g) :=
    have := h g hg
    Algebra.Syntomic.of_isRelativeGlobalCompleteIntersection R _
  have : Module.Flat R S := Module.flat_of_isLocalized_span S S s hs
    (fun r ↦ Localization.Away r.1) (fun r ↦ Algebra.linearMap S _)
    fun r ↦ (hsyn r.1 r.2).flat
  have : Algebra.FinitePresentation R S :=
    Algebra.FinitePresentation.of_span_eq_top_target s hs fun g hg ↦ (hsyn g hg).finitePresentation
  refine ⟨inferInstance, inferInstance, fun p _ ↦ ?_⟩
  refine ⟨Algebra.TensorProduct.includeRight '' s, ?_, ?_⟩
  · rw [← Ideal.map_span, hs, Ideal.map_top]
  · rintro _ ⟨g, hg, rfl⟩
    have := h g hg
    obtain ⟨n, c, P, hP⟩ :=
      ‹Algebra.IsRelativeGlobalCompleteIntersection R (Localization.Away g)›.out
    exact (hP.isGlobalCompleteIntersection_fiber p).of_algEquiv (Ideal.Fiber.awayAlgEquiv p g)

/-- If `R → S` is syntomic and `𝔮` is a prime of `S`, then `S_g` is a relative global complete
intersection over `R` for some `g ∉ 𝔮`. -/
theorem Algebra.Syntomic.exists_notMem_isRelativeGlobalCompleteIntersection {R S : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [Algebra.Syntomic R S] (q : Ideal S) [q.IsPrime] :
    ∃ g ∉ q, Algebra.IsRelativeGlobalCompleteIntersection R (Localization.Away g) :=
  have := (Algebra.Syntomic.flat_localization_and_isCompleteIntersection_fiber (R := R) q).1
  Algebra.exists_notMem_isRelativeGlobalCompleteIntersection_of_flat q
    (Algebra.Syntomic.flat_localization_and_isCompleteIntersection_fiber (R := R) q).2

/-- If `R → S` is syntomic, the elements `g ∈ S` such that `S_g` is a relative global complete
intersection over `R` generate the unit ideal of `S`. -/
theorem Algebra.Syntomic.span_setOf_isRelativeGlobalCompleteIntersection_eq_top {R S : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [Algebra.Syntomic R S] :
    Ideal.span {g : S | Algebra.IsRelativeGlobalCompleteIntersection R (Localization.Away g)} =
      ⊤ := by
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨g, hg, hrgci⟩ := Algebra.Syntomic.exists_notMem_isRelativeGlobalCompleteIntersection
    (R := R) m
  exact hg (hle (Ideal.subset_span hrgci))

/-! ### Composition -/

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The fibres of the base change `A → A ⊗_S S'` of a relative global complete intersection
`S' = S[y_1, …, y_m]/(h_1, …, h_d)` have dimension at most `m - d`: relative dimension is
invariant under base change (Stacks 00QI). -/
private theorem ringKrullDim_fiber_tensorProduct_le {S S' A : Type*} [CommRing S] [CommRing S']
    [CommRing A] [Algebra S S'] [Algebra S A] {m d : ℕ}
    (Q : Algebra.Presentation S S' (Fin m) (Fin d)) [Q.IsRelativeGlobalCompleteIntersection]
    (𝔮 : Ideal A) [𝔮.IsPrime] :
    ringKrullDim (𝔮.Fiber (A ⊗[S] S')) ≤ ((m - d : ℕ) : WithBot ℕ∞) := by
  have := Q.finitePresentation_of_isFinite
  refine Algebra.ringKrullDim_fiber_le_of_relativeDimensionAt_le 𝔮 fun M _ _ ↦ ?_
  have h := Algebra.IsPushout.relativeDimensionAt_comap_eq S S' A (A ⊗[S] S') ⟨M, ‹_›⟩
  rw [← h]
  set q' := (PrimeSpectrum.comap (algebraMap S' (A ⊗[S] S')) ⟨M, ‹_›⟩).asIdeal
  refine (Algebra.relativeDimensionAt_le_ringKrullDim_fiber q').trans ?_
  have := nontrivial_fiber_under (R := S) q'
  exact (le_and_ringKrullDim_fiber_eq Q (q'.under S)).2.le

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The fibres of a composite of two relative global complete intersections
`S = R[x_1, …, x_n]/(f_1, …, f_c)` and `S' = S[y_1, …, y_m]/(h_1, …, h_d)` have dimension at most
`(n - c) + (m - d)`. The fibre `κ(𝔭) ⊗_R S'` is `A ⊗_S S'` for `A = κ(𝔭) ⊗_R S`, a Noetherian
ring of dimension `n - c` whose fibres in `A ⊗_S S'` have dimension at most `m - d`. -/
private theorem ringKrullDim_fiber_le_of_presentation {R S S' : Type*} [CommRing R] [CommRing S]
    [CommRing S'] [Algebra R S] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S']
    {n c m d : ℕ} (P : Algebra.Presentation R S (Fin n) (Fin c))
    [P.IsRelativeGlobalCompleteIntersection] (Q : Algebra.Presentation S S' (Fin m) (Fin d))
    [Q.IsRelativeGlobalCompleteIntersection] (p : Ideal R) [p.IsPrime]
    [Nontrivial (p.Fiber S')] :
    c ≤ n ∧ ringKrullDim (p.Fiber S') ≤ ((n - c + (m - d) : ℕ) : WithBot ℕ∞) := by
  have := P.finitePresentation_of_isFinite
  have := Q.finitePresentation_of_isFinite
  let e : p.Fiber S ⊗[S] S' ≃ₐ[p.ResidueField] p.Fiber S' :=
    Algebra.IsPushout.cancelBaseChangeAlg R p.ResidueField S (p.Fiber S) S'
  have : Nontrivial (p.Fiber S ⊗[S] S') := e.toEquiv.nontrivial
  have : Nontrivial (p.Fiber S) := (algebraMap (p.Fiber S) (p.Fiber S ⊗[S] S')).domain_nontrivial
  obtain ⟨hcn, hA⟩ := le_and_ringKrullDim_fiber_eq P p
  have : IsNoetherianRing (p.Fiber S) := Algebra.FiniteType.isNoetherianRing p.ResidueField _
  have : Algebra.FiniteType p.ResidueField (p.Fiber S ⊗[S] S') :=
    .trans (S := p.Fiber S) inferInstance inferInstance
  have : IsNoetherianRing (p.Fiber S ⊗[S] S') :=
    Algebra.FiniteType.isNoetherianRing p.ResidueField (p.Fiber S ⊗[S] S')
  refine ⟨hcn, ?_⟩
  rw [← ringKrullDim_eq_of_ringEquiv (R := p.Fiber S ⊗[S] S') e.toRingEquiv]
  have := ringKrullDim_le_add_of_ringKrullDim_fiber_le (A := p.Fiber S)
    (B := p.Fiber S ⊗[S] S') (a := ((n - c : ℕ) : ℕ∞)) (b := ((m - d : ℕ) : ℕ∞))
    (by rw [hA]; rfl) fun 𝔮 _ ↦ ringKrullDim_fiber_tensorProduct_le Q 𝔮
  exact_mod_cast this

/-- If `S = R[x]/(f)` and `S' = S[y]/(h)` are relative global complete intersections, so is
`S' = R[x, y]/(f, h')` for lifts `h'` of `h`. -/
theorem Algebra.Presentation.isRelativeGlobalCompleteIntersection_comp {R S S' : Type*}
    [CommRing R] [CommRing S]
    [CommRing S'] [Algebra R S] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S']
    {n c m d : ℕ} (P : Algebra.Presentation R S (Fin n) (Fin c))
    [P.IsRelativeGlobalCompleteIntersection] (Q : Algebra.Presentation S S' (Fin m) (Fin d))
    [Q.IsRelativeGlobalCompleteIntersection] :
    (Q.comp P).IsRelativeGlobalCompleteIntersection := by
  refine ⟨fun p _ hnt ↦ le_antisymm ?_ ?_⟩
  · obtain ⟨hcn, hle⟩ := ringKrullDim_fiber_le_of_presentation P Q p
    have hdm : d ≤ m := by
      obtain ⟨M, hM⟩ := Ideal.exists_maximal (p.Fiber S')
      set q' := M.comap (Algebra.TensorProduct.includeRight : S' →ₐ[R] p.Fiber S')
      have := nontrivial_fiber_under (R := S) q'
      exact (le_and_ringKrullDim_fiber_eq Q (q'.under S)).1
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    calc ringKrullDim (p.Fiber S') + ((d + c : ℕ) : WithBot ℕ∞)
        ≤ ((n - c + (m - d) : ℕ) : WithBot ℕ∞) + ((d + c : ℕ) : WithBot ℕ∞) := by gcongr
      _ = ((m + n : ℕ) : WithBot ℕ∞) := by norm_cast; lia
  · exact ((Q.comp P).baseChange p.ResidueField).natCard_le_ringKrullDim_add_natCard

/-- **Stacks 00SZ (2).** If `R → S` and `S → S'` are relative global complete intersections,
then so is `R → S'`. -/
@[stacks 00SZ "(2)"]
theorem Algebra.IsRelativeGlobalCompleteIntersection.comp (R S S' : Type*) [CommRing R]
    [CommRing S] [CommRing S'] [Algebra R S] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S']
    [Algebra.IsRelativeGlobalCompleteIntersection R S]
    [Algebra.IsRelativeGlobalCompleteIntersection S S'] :
    Algebra.IsRelativeGlobalCompleteIntersection R S' := by
  obtain ⟨n, c, P, hP⟩ := ‹Algebra.IsRelativeGlobalCompleteIntersection R S›.out
  obtain ⟨m, d, Q, hQ⟩ := ‹Algebra.IsRelativeGlobalCompleteIntersection S S'›.out
  have := Algebra.Presentation.isRelativeGlobalCompleteIntersection_comp P Q
  exact .of_presentation (Q.comp P)

/-- If `R → S_g` and `S → T` are relative global complete intersections, then so is `R → T_g`. -/
private theorem Algebra.IsRelativeGlobalCompleteIntersection.comp_localizationAway
    (R S T : Type*) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] (g : S)
    [Algebra.IsRelativeGlobalCompleteIntersection R (Localization.Away g)]
    [Algebra.IsRelativeGlobalCompleteIntersection S T] :
    Algebra.IsRelativeGlobalCompleteIntersection R (Localization.Away (algebraMap S T g)) := by
  set X := Localization.Away (algebraMap S T g)
  let : Algebra (Localization.Away g) X :=
    (IsLocalization.Away.map (Localization.Away g) X (algebraMap S T) g).toAlgebra
  have : IsScalarTower S (Localization.Away g) X := .of_algebraMap_eq fun x ↦ by
    rw [RingHom.algebraMap_toAlgebra, IsLocalization.Away.map, IsLocalization.map_eq,
      IsScalarTower.algebraMap_apply S T X]
  have : IsLocalization (Algebra.algebraMapSubmonoid T (Submonoid.powers g)) X := by
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
    exact Localization.isLocalization
  have : Algebra.IsPushout S T (Localization.Away g) X :=
    (Algebra.isLocalization_iff_isPushout (Submonoid.powers g) (Localization.Away g)).mp this
  have := Algebra.IsRelativeGlobalCompleteIntersection.baseChange S T (Localization.Away g) X
  have : IsScalarTower R S X := .to₁₂₄ R S T X
  have : IsScalarTower R (Localization.Away g) X := .to₁₃₄ R S (Localization.Away g) X
  exact .comp R (Localization.Away g) X

/-- **Stacks 00SZ (1).** If `R → S` and `S → S'` are syntomic, then so is `R → S'`. -/
@[stacks 00SZ "(1)"]
theorem Algebra.Syntomic.comp (R S S' : Type*) [CommRing R] [CommRing S] [CommRing S']
    [Algebra R S] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S'] [Algebra.Syntomic R S]
    [Algebra.Syntomic S S'] : Algebra.Syntomic R S' := by
  refine Algebra.Syntomic.of_span_eq_top_of_isRelativeGlobalCompleteIntersection
    {h : S' | Algebra.IsRelativeGlobalCompleteIntersection R (Localization.Away h)} ?_
    fun _ hh ↦ hh
  by_contra hne
  obtain ⟨q', hq', hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨g', hg', _⟩ :=
    Algebra.Syntomic.exists_notMem_isRelativeGlobalCompleteIntersection (R := S) q'
  obtain ⟨g, hg, _⟩ :=
    Algebra.Syntomic.exists_notMem_isRelativeGlobalCompleteIntersection (R := R) (q'.under S)
  set T := Localization.Away g'
  have hf : algebraMap S T g ∉ q'.map (algebraMap S' T) := fun hmem ↦ hg <| by
    rwa [IsScalarTower.algebraMap_apply S S' T, ← Ideal.mem_comap, ← Ideal.under_def,
      IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers g') T hq'.isPrime
        ((Ideal.disjoint_powers_iff_notMem_of_isPrime g').mpr hg')] at hmem
  have := Algebra.IsRelativeGlobalCompleteIntersection.comp_localizationAway R S T g
  obtain ⟨g'', hg'', hrgci⟩ :=
    Algebra.IsRelativeGlobalCompleteIntersection.exists_notMem_of_localizationAway (R := R) q'
      hg' hf
  exact hg'' (hle (Ideal.subset_span hrgci))

/-! ### Lifting along a quotient of the base -/

/-- If `S = (R/I)[x]/(f̄_1, …, f̄_c)` and the `f_k ∈ R[x]` lift the `f̄_k`, then the kernel of
`R[x]/(f_1, …, f_c) → S` is generated by `I`. -/
private theorem ker_eq_map_of_presentation_quotient {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) [Algebra (R ⧸ I) S] {ι σ : Type*} (P : Algebra.Presentation (R ⧸ I) S ι σ)
    (f : σ → MvPolynomial ι R)
    (hf : ∀ k, MvPolynomial.map (Ideal.Quotient.mk I) (f k) = P.relation k)
    (φ : MvPolynomial ι R ⧸ Ideal.span (Set.range f) →+* S)
    (hφ : ∀ F, φ (Ideal.Quotient.mk _ F) =
      MvPolynomial.aeval P.val (MvPolynomial.map (Ideal.Quotient.mk I) F)) :
    RingHom.ker φ = I.map (algebraMap R (MvPolynomial ι R ⧸ Ideal.span (Set.range f))) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker, hφ] at hx
    have h1 : MvPolynomial.map (Ideal.Quotient.mk I) F ∈
        Ideal.map (MvPolynomial.map (Ideal.Quotient.mk I)) (Ideal.span (Set.range f)) := by
      rw [Ideal.map_span, ← Set.range_comp,
        show (MvPolynomial.map (Ideal.Quotient.mk I)) ∘ f = P.relation from funext hf,
        P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
      exact hx
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective
      (MvPolynomial.map (σ := ι) (Ideal.Quotient.mk I))
      (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective), ← RingHom.ker_eq_comap_bot,
      MvPolynomial.ker_map, Ideal.mk_ker] at h1
    obtain ⟨j, hj, i, hi, rfl⟩ := Submodule.mem_sup.mp h1
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hj, zero_add]
    have : Ideal.map (Ideal.Quotient.mk _) (I.map MvPolynomial.C) =
        I.map (algebraMap R (MvPolynomial ι R ⧸ Ideal.span (Set.range f))) :=
      Ideal.map_map _ _
    rw [← this]
    exact Ideal.mem_map_of_mem _ hi
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, RingHom.mem_ker,
      show algebraMap R (MvPolynomial ι R ⧸ Ideal.span (Set.range f)) r =
        Ideal.Quotient.mk _ (MvPolynomial.C r) from rfl, hφ, MvPolynomial.map_C,
      MvPolynomial.aeval_C, Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]

/-- If `S = (R/I)[x]/(f̄_1, …, f̄_c)` and the `f_k ∈ R[x]` lift the `f̄_k`, then
`R[x]/(f_1, …, f_c) → S` is surjective with kernel generated by `I`. -/
private theorem exists_algHom_of_presentation_quotient {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) [Algebra R S] [Algebra (R ⧸ I) S] [IsScalarTower R (R ⧸ I) S] {ι σ : Type*}
    (P : Algebra.Presentation (R ⧸ I) S ι σ) (f : σ → MvPolynomial ι R)
    (hf : ∀ k, MvPolynomial.map (Ideal.Quotient.mk I) (f k) = P.relation k) :
    ∃ φ : (MvPolynomial ι R ⧸ Ideal.span (Set.range f)) →ₐ[R] S,
      (∀ F, φ (Ideal.Quotient.mk _ F) =
        MvPolynomial.aeval P.val (MvPolynomial.map (Ideal.Quotient.mk I) F)) ∧
      Function.Surjective φ ∧
      RingHom.ker φ = I.map (algebraMap R (MvPolynomial ι R ⧸ Ideal.span (Set.range f))) := by
  let ψ : MvPolynomial ι R →ₐ[R] S := MvPolynomial.aeval P.val
  have hψ (F) : ψ F = MvPolynomial.aeval P.val (MvPolynomial.map (Ideal.Quotient.mk I) F) := by
    rw [← Ideal.Quotient.algebraMap_eq, MvPolynomial.aeval_map_algebraMap]
  let φ : (MvPolynomial ι R ⧸ Ideal.span (Set.range f)) →ₐ[R] S := Ideal.Quotient.liftₐ _ ψ <|
    show Ideal.span (Set.range f) ≤ RingHom.ker ψ from Ideal.span_le.mpr <| by
      rintro _ ⟨k, rfl⟩
      exact (hψ _).trans (by simp [hf k, P.aeval_val_relation])
  have hφ (F) : φ (Ideal.Quotient.mk _ F) =
      MvPolynomial.aeval P.val (MvPolynomial.map (Ideal.Quotient.mk I) F) := hψ F
  refine ⟨φ, hφ, fun s ↦ ?_, ?_⟩
  · obtain ⟨F', rfl⟩ := P.algebraMap_surjective s
    obtain ⟨F, rfl⟩ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective F'
    exact ⟨Ideal.Quotient.mk _ F, by rw [hφ, Algebra.Generators.algebraMap_apply]⟩
  · exact ker_eq_map_of_presentation_quotient I P f hf φ hφ

/-- If `φ : A →ₐ[R] S` is surjective with kernel `I A` and `φ a = 1`, then
`A_a / I A_a ≃ₐ[R] S`. -/
private theorem Localization.Away.nonempty_algEquiv_quotient_of_ker_eq_map {R A S : Type*}
    [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S] {I : Ideal R} (φ : A →ₐ[R] S)
    (hsurj : Function.Surjective φ) (hker : RingHom.ker φ = I.map (algebraMap R A)) {a : A}
    (ha : φ a = 1) :
    Nonempty ((Localization.Away a ⧸ I.map (algebraMap R (Localization.Away a))) ≃ₐ[R] S) := by
  set T := Localization.Away a
  have hu : IsUnit (φ.toRingHom a) := show IsUnit (φ a) from ha ▸ isUnit_one
  let ψ : T →ₐ[R] S := IsLocalization.Away.liftAlgHom (f := φ) a hu
  have hψ (x : A) : ψ (algebraMap A T x) = φ x := IsLocalization.Away.lift_eq a hu x
  have hψsurj : Function.Surjective ψ := fun s ↦ by
    obtain ⟨x, rfl⟩ := hsurj s
    exact ⟨_, hψ x⟩
  have hkerψ : RingHom.ker ψ = I.map (algebraMap R T) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨k, y, hy⟩ := IsLocalization.Away.surj a x
      rw [← Ideal.mul_unit_mem_iff_mem _ ((IsLocalization.Away.algebraMap_isUnit a).pow k), hy]
      have hy' : y ∈ I.map (algebraMap R A) := hker ▸ RingHom.mem_ker.mpr (by
        rw [← hψ, ← hy, map_mul, RingHom.mem_ker.mp hx, zero_mul])
      have := Ideal.mem_map_of_mem (algebraMap A T) hy'
      rwa [Ideal.map_map, ← IsScalarTower.algebraMap_eq] at this
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.commutes, ← φ.commutes, ← RingHom.mem_ker, hker]
      exact Ideal.mem_map_of_mem _ hr
  exact ⟨(Ideal.quotientEquivAlgOfEq R hkerψ.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hψsurj)⟩

/-- Let `S = A ⊗_R R/I` with `A → S` surjective of kernel `I A`. If `S` has a relative global
complete intersection presentation over `R/I` with `n` variables and `c` relations, then every
nonempty fibre of `R → A` over a prime containing `I` has dimension at most `n - c`. -/
private theorem Algebra.ringKrullDim_fiber_add_le_of_isPushout_quotient {R A S : Type*}
    [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S] [Algebra A S] (I : Ideal R)
    [Algebra (R ⧸ I) S] [IsScalarTower R A S] [IsScalarTower R (R ⧸ I) S]
    [Algebra.IsPushout R A (R ⧸ I) S] [Algebra.FiniteType R A] {n c : ℕ}
    (P : Algebra.Presentation (R ⧸ I) S (Fin n) (Fin c))
    [hP : P.IsRelativeGlobalCompleteIntersection] (hsurj : Function.Surjective (algebraMap A S))
    (hker : RingHom.ker (algebraMap A S) = I.map (algebraMap R A)) (p : Ideal R) [p.IsPrime]
    (hIp : I ≤ p) [Nontrivial (p.Fiber A)] :
    ringKrullDim (p.Fiber A) + (c : WithBot ℕ∞) ≤ n := by
  -- the fibres of `R → A` over `V(I)`
  have key (q : Ideal A) [q.IsPrime] (hIq : I ≤ q.under R) :
      c ≤ n ∧ Algebra.relativeDimensionAt R q ≤ ((n - c : ℕ) : WithBot ℕ∞) := by
    have hkq : RingHom.ker (algebraMap A S) ≤ q := by
      rw [hker, Ideal.map_le_iff_le_comap]
      exact hIq
    have hq : (q.map (algebraMap A S)).IsPrime := Ideal.map_isPrime_of_surjective hsurj hkq
    have hcq : PrimeSpectrum.comap (algebraMap A S) ⟨q.map (algebraMap A S), hq⟩ = ⟨q, ‹_›⟩ :=
      PrimeSpectrum.ext (comap_map_eq_of_ker_le hsurj hkq)
    have hdim := Algebra.IsPushout.relativeDimensionAt_comap_eq R A (R ⧸ I) S
      ⟨q.map (algebraMap A S), hq⟩
    rw [hcq] at hdim
    change Algebra.relativeDimensionAt R q = _ at hdim
    have := nontrivial_fiber_under (R := R ⧸ I) (q.map (algebraMap A S))
    obtain ⟨hcn, hd⟩ := le_and_ringKrullDim_fiber_eq P ((q.map (algebraMap A S)).under (R ⧸ I))
    exact ⟨hcn, hdim ▸
      (Algebra.relativeDimensionAt_le_ringKrullDim_fiber (q.map (algebraMap A S))).trans hd.le⟩
  obtain ⟨x⟩ : Nonempty (PrimeSpectrum (p.Fiber A)) := inferInstance
  set q := x.asIdeal.comap (Algebra.TensorProduct.includeRight : A →ₐ[R] p.Fiber A)
  have hunder : q.under R = p := under_comap_includeRight p x
  have hcn := (key q (hunder ▸ hIp)).1
  have hle := Algebra.ringKrullDim_fiber_le_of_relativeDimensionAt_le (S := A) p
    (N := ((n - c : ℕ) : WithBot ℕ∞)) fun q _ hq ↦ (key q (hq ▸ hIp)).2
  calc ringKrullDim (p.Fiber A) + (c : WithBot ℕ∞)
      ≤ ((n - c : ℕ) : WithBot ℕ∞) + c := by gcongr
    _ = n := by norm_cast; lia

/-- A relative global complete intersection `S` over `R/I` is `T/IT` for a relative global complete
intersection `T` over `R`. -/
private theorem Algebra.IsRelativeGlobalCompleteIntersection.exists_algEquiv_quotient
    {R : Type u} [CommRing R] (I : Ideal R) {S : Type v} [CommRing S] [Algebra R S]
    [Algebra (R ⧸ I) S] [IsScalarTower R (R ⧸ I) S]
    [H : Algebra.IsRelativeGlobalCompleteIntersection (R ⧸ I) S] :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T),
      Algebra.IsRelativeGlobalCompleteIntersection R T ∧
        Nonempty ((T ⧸ I.map (algebraMap R T)) ≃ₐ[R] S) := by
  obtain ⟨n, c, P, hP⟩ := H.out
  choose f hf using fun k ↦ MvPolynomial.map_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective (P.relation k)
  set A := MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range f)
  obtain ⟨φ, hφ, hsurj, hker⟩ := exists_algHom_of_presentation_quotient I P f hf
  let : Algebra A S := φ.toRingHom.toAlgebra
  have : IsScalarTower R A S := .of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have : Algebra.IsPushout R A (R ⧸ I) S :=
    (Algebra.Presentation.isPushout_quotient_of_map_eq P f hf fun i ↦ by
      change φ _ = _
      rw [hφ]
      simp).symm
  have := P.finitePresentation_of_isFinite
  set Pn := Algebra.Presentation.naive (v := f)
  have := Pn.finitePresentation_of_isFinite
  have hI : ∀ (p : Ideal R) [p.IsPrime], I ≤ p → Nontrivial (p.Fiber A) →
      ringKrullDim (p.Fiber A) + ((Nat.card (Fin c) : ℕ) : WithBot ℕ∞) =
        ((Nat.card (Fin n) : ℕ) : WithBot ℕ∞) := by
    intro p _ hIp hnt
    refine le_antisymm ?_ (Pn.baseChange p.ResidueField).natCard_le_ringKrullDim_add_natCard
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
      Algebra.ringKrullDim_fiber_add_le_of_isPushout_quotient I P hsurj hker p hIp
  obtain ⟨h, hh1, hRG⟩ := Pn.exists_sub_one_mem_map_isRelativeGlobalCompleteIntersection I hI
  set a := algebraMap Pn.Ring A h
  set T := Localization.Away a
  have hφa : φ a = 1 := by simpa [sub_eq_zero] using hker.ge hh1
  exact ⟨T, inferInstance, inferInstance, .of_presentation (Pn.localizationAwayComp h T),
    Localization.Away.nonempty_algEquiv_quotient_of_ker_eq_map
      φ hsurj hker hφa⟩

/-- **Stacks 00T0.** Let `I ⊆ R` be an ideal and let `R/I → S̄` be syntomic. There are
elements `ḡ_i ∈ S̄` generating the unit ideal such that every `S̄_{ḡ_i}` is isomorphic to
`S_i/IS_i` for a relative global complete intersection `S_i` over `R`. -/
@[stacks 00T0]
theorem Algebra.Syntomic.exists_span_eq_top_algEquiv_quotient {R : Type u} [CommRing R]
    (I : Ideal R) {S : Type v} [CommRing S] [Algebra R S] [Algebra (R ⧸ I) S]
    [IsScalarTower R (R ⧸ I) S] [Algebra.Syntomic (R ⧸ I) S] :
    ∃ s : Set S, Ideal.span s = ⊤ ∧ ∀ g ∈ s, ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T),
      Algebra.IsRelativeGlobalCompleteIntersection R T ∧
        Nonempty ((T ⧸ I.map (algebraMap R T)) ≃ₐ[R] Localization.Away g) := by
  refine ⟨_, Algebra.Syntomic.span_setOf_isRelativeGlobalCompleteIntersection_eq_top
    (R := R ⧸ I), fun g hg ↦ ?_⟩
  have : Algebra.IsRelativeGlobalCompleteIntersection (R ⧸ I) (Localization.Away g) := hg
  have : IsScalarTower R (R ⧸ I) (Localization.Away g) := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R S (Localization.Away g),
      IsScalarTower.algebraMap_apply R (R ⧸ I) S,
      ← IsScalarTower.algebraMap_apply (R ⧸ I) S (Localization.Away g)]
  exact Algebra.IsRelativeGlobalCompleteIntersection.exists_algEquiv_quotient I
