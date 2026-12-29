/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/ZariskisMainTheorem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RingHom.Surjective
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.Tags.StacksAttribute

/-!
# Zariski's Main Theorem

Let `S` be a quasi-finite `R`-algebra of finite type and `S'` the integral closure of `R` in `S`.

## Main results

* `exists_awayMap_integralClosure_bijective`: every prime `q` of `S` has a `g ∈ S'` with `g ∉ q` and
  `S'_g → S_g` bijective.
* `isOpenEmbedding_comap_of_forall_exists_awayMap_bijective`: a ring map with this property induces
  an open embedding of spectra.
* `quasiFinite_exists_finite_subalgebra`: `S'` contains a finite `R`-subalgebra `S''` such that
  `Spec S → Spec S''` is an open embedding and `S''_g → S_g` is bijective for all `g` with `D(g)` in
  its image.

## References

* [Stacks Project, Tag 00QB](https://stacks.math.columbia.edu/tag/00QB)
-/

@[expose] public section

@[expose] public section

end

@[expose] public section

open Polynomial

end

@[expose] public section

end

@[expose] public section

open Polynomial

end

@[expose] public section

end

@[expose] public section

open Polynomial

end

end

@[expose] public section

open Topology

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- If the away-localization map of a ring hom `f : A →+* B` at `g : A` is bijective, then the
restriction of `comap f` to the basic open `D(f g) ⊆ Spec B` is an open topological embedding
(onto `D(g) ⊆ Spec A`). -/
private theorem restrict_comap_isOpenEmbedding {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (g : A)
    (hbij : Function.Bijective (Localization.awayMap f g)) :
    IsOpenEmbedding
      ((PrimeSpectrum.basicOpen (f g) : Set (PrimeSpectrum B)).domRestrict
        (PrimeSpectrum.comap f)) := by
  set A' := Localization.Away g
  set B' := Localization.Away (f g)
  set U : Set (PrimeSpectrum B) := (PrimeSpectrum.basicOpen (f g) : Set (PrimeSpectrum B))
  set e := PrimeSpectrum.comap (algebraMap B B') with he
  have he_emb : IsOpenEmbedding e := PrimeSpectrum.localization_away_isOpenEmbedding B' (f g)
  have he_range : Set.range e = U := PrimeSpectrum.localization_away_comap_range B' (f g)
  set i := PrimeSpectrum.comap (algebraMap A A') with hi
  set h := PrimeSpectrum.comap (Localization.awayMap f g) with hh
  have hi_emb : IsOpenEmbedding i := PrimeSpectrum.localization_away_isOpenEmbedding A' g
  let eqv : A' ≃+* B' := RingEquiv.ofBijective (Localization.awayMap f g) hbij
  have hh_emb : IsOpenEmbedding h := (PrimeSpectrum.homeomorphOfRingEquiv eqv).symm.isOpenEmbedding
  have hsq : (PrimeSpectrum.comap f) ∘ e = i ∘ h := by
    rw [he, hi, hh, ← PrimeSpectrum.comap_comp, ← PrimeSpectrum.comap_comp]
    congr 1
    unfold Localization.awayMap IsLocalization.Away.map
    rw [IsLocalization.map_comp]
  let hom : PrimeSpectrum B' ≃ₜ ↥U :=
    (he_emb.isEmbedding.toHomeomorph).trans (Homeomorph.setCongr he_range)
  have heq : U.domRestrict (PrimeSpectrum.comap f) = (i ∘ h) ∘ hom.symm := by
    ext x : 1
    obtain ⟨b, rfl⟩ := hom.surjective x
    rw [Function.comp_apply, hom.symm_apply_apply]
    exact congrFun hsq b
  rw [heq]
  exact (hi_emb.comp hh_emb).comp hom.symm.isOpenEmbedding

/-- If every point of `Spec B` lies in a basic open `D(f g)` with `A_g → B_g` bijective, then
`comap f : Spec B → Spec A` is an open embedding. -/
theorem isOpenEmbedding_comap_of_forall_exists_awayMap_bijective {A B : Type*} [CommRing A]
    [CommRing B] (f : A →+* B)
    (H : ∀ q : PrimeSpectrum B, ∃ g : A, f g ∉ q.asIdeal ∧
      Function.Bijective (Localization.awayMap f g)) :
    IsOpenEmbedding (PrimeSpectrum.comap f) := by
  refine IsLocalHomeomorph.isOpenEmbedding_of_injective ?_ fun q₁ q₂ heq ↦ ?_
  · rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
    intro q
    obtain ⟨g, hg, hgb⟩ := H q
    exact ⟨_, PrimeSpectrum.isOpen_basicOpen.mem_nhds hg, restrict_comap_isOpenEmbedding f g hgb⟩
  · obtain ⟨g, hg, hgb⟩ := H q₁
    have hg₂ : f g ∉ q₂.asIdeal := fun hc ↦
      hg (show g ∈ (PrimeSpectrum.comap f q₁).asIdeal by rw [heq]; exact hc)
    exact Subtype.ext_iff.mp
      ((restrict_comap_isOpenEmbedding f g hgb).injective (a₁ := ⟨q₁, hg⟩) (a₂ := ⟨q₂, hg₂⟩) heq)

/-- If `A_g → B_g` is surjective, then for every `x : B` there are `y : A` and `K M : ℕ` with
`f g ^ K * x = f g ^ M * f y`. -/
theorem exists_pow_mul_eq_of_awayMap_surjective {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (g : A) (hsurj : Function.Surjective (Localization.awayMap f g)) (x : B) :
    ∃ (y : A) (K M : ℕ), f g ^ K * x = f g ^ M * f y := by
  obtain ⟨z, hz⟩ := hsurj (algebraMap B (Localization.Away (f g)) x)
  obtain ⟨k, y, hky⟩ := IsLocalization.Away.surj g z
  have hcompat : ∀ w : A, Localization.awayMap f g (algebraMap A (Localization.Away g) w) =
      algebraMap B (Localization.Away (f g)) (f w) := fun w ↦ by
    rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
  have happ := congrArg (Localization.awayMap f g) hky
  rw [map_mul, map_pow, hcompat, hcompat, hz, ← map_pow, ← map_mul] at happ
  obtain ⟨⟨_, j, rfl⟩, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (f g)) _).mp happ
  exact ⟨y, j + k, j, by rw [pow_add]; linear_combination hc⟩

/-- A linear map `l` induces a surjection on localizations at `T` as soon as every element of the
target is, up to a unit of `T`, in the image of `l`. -/
theorem LocalizedModule.map_surjective_of_forall_exists_smul_eq {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (T : Submonoid R)
    (l : M →ₗ[R] N) (h : ∀ b : N, ∃ (a : M) (t : T), (t : R) • b = l a) :
    Function.Surjective (LocalizedModule.map T l) := by
  intro y
  induction y using LocalizedModule.induction_on with
  | _ b s =>
    obtain ⟨a, t, ht⟩ := h b
    refine ⟨LocalizedModule.mk a (s * t), ?_⟩
    rw [LocalizedModule.map_mk, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    have key : (s * t : T) • b = (s : T) • l a := by
      rw [Submonoid.smul_def, Submonoid.coe_mul, mul_smul, ← ht]; rfl
    simpa using key.symm

/-- Let `f : A →+* B` be injective and suppose every point of `Spec B` lies in a basic open
`D(f r)` with `A_r → B_r` bijective. If `D(g) ⊆ Spec A` lies in the image of `comap f`, then
`A_g → B_g` is bijective. -/
theorem awayMap_bijective_of_basicOpen_subset_range {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Injective f)
    (H : ∀ q : PrimeSpectrum B, ∃ r : A, f r ∉ q.asIdeal ∧
      Function.Bijective (Localization.awayMap f r))
    (g : A) (hg : (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum A)) ⊆
      Set.range (PrimeSpectrum.comap f)) :
    Function.Bijective (Localization.awayMap f g) := by
  set φ := Localization.awayMap f g with hφ
  let : Algebra (Localization.Away g) (Localization.Away (f g)) := φ.toAlgebra
  set A' := Localization.Away g
  set B' := Localization.Away (f g)
  set algA := algebraMap A A' with halgA
  have hcompat : ∀ w : A, φ (algA w) = algebraMap B B' (f w) := fun w ↦ by
    rw [hφ, halgA, Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
  have hφ_inj : Function.Injective φ := by
    rw [hφ]
    unfold Localization.awayMap IsLocalization.Away.map
    exact IsLocalization.map_injective_of_injective _ _ _ hf
  change Function.Bijective (Algebra.linearMap A' B')
  apply bijective_of_localized_maximal
  intro J hJ
  refine ⟨LocalizedModule.map_injective J.primeCompl _ hφ_inj,
    LocalizedModule.map_surjective_of_forall_exists_smul_eq _ _ fun b ↦ ?_⟩
  have := hJ.isPrime
  have hgJ : algA g ∉ J := fun hc ↦
    hJ.ne_top (Ideal.eq_top_of_isUnit_mem _ hc (IsLocalization.Away.algebraMap_isUnit g))
  obtain ⟨Q, hQ⟩ := hg (show (⟨J.comap algA, Ideal.IsPrime.comap algA⟩ : PrimeSpectrum A) ∈
    PrimeSpectrum.basicOpen g from hgJ)
  obtain ⟨g', hg'Q, hg'bij⟩ := H Q
  have hg'J : algA g' ∉ J := fun hc ↦
    hg'Q (show g' ∈ (PrimeSpectrum.comap f Q).asIdeal by rw [hQ]; exact hc)
  obtain ⟨n, x, hbeq⟩ := IsLocalization.Away.surj (f g) b
  obtain ⟨y, K, M, hy⟩ := exists_pow_mul_eq_of_awayMap_surjective f g' hg'bij.surjective x
  refine ⟨algA g' ^ M * algA y,
    ⟨algA g' ^ K * algA g ^ n, J.primeCompl.mul_mem (pow_mem hg'J K) (pow_mem hgJ n)⟩, ?_⟩
  change φ (algA g' ^ K * algA g ^ n) * b = φ (algA g' ^ M * algA y)
  have hy' := congrArg (algebraMap B B') hy
  simp only [map_mul, map_pow, hcompat] at hy' ⊢
  linear_combination algebraMap B B' (f g') ^ K * hbeq + hy'

/-- For every prime `q` of `S` there is `g` in the integral closure `S'` with `g ∉ q` and
`S'_g → S_g` bijective. -/
theorem exists_awayMap_integralClosure_bijective [Algebra.FiniteType R S]
    [Algebra.QuasiFinite R S] (q : PrimeSpectrum S) :
    ∃ g : integralClosure R S, (g : S) ∉ q.asIdeal ∧
      Function.Bijective (Localization.awayMap (integralClosure R S).val.toRingHom g) :=
  have : Algebra.QuasiFiniteAt R q.asIdeal :=
    Algebra.QuasiFinite.instLocalization q.asIdeal.primeCompl
  Algebra.ZariskisMainProperty.of_finiteType (R := R) q.asIdeal

/-- If `S''` contains `gi` and for every algebra generator `s` of `S` there are `y ∈ S''` and
`K M` with `gi^K s = gi^M y` in `S`, then the away map `S''_{gi} → S_{gi}` is surjective. -/
private theorem st2_surj_lemma (S'' : Subalgebra R S) (gi : S'')
    (gens : Finset S) (hgens : Algebra.adjoin R (gens : Set S) = ⊤)
    (hwit : ∀ s ∈ gens, ∃ (y : S'') (K M : ℕ),
        (gi : S) ^ K * s = (gi : S) ^ M * (y : S)) :
    Function.Surjective (Localization.awayMap S''.val.toRingHom gi) := by
  set Sgi := Localization.Away (S''.val.toRingHom gi)
  set φ := Localization.awayMap S''.val.toRingHom gi with hφ
  have hcompat : ∀ w : S'', φ (algebraMap S'' (Localization.Away gi) w)
      = algebraMap S Sgi (w : S) := fun w ↦ by
    rw [hφ, Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]; rfl
  have mem : ∀ a ∈ S'', algebraMap S Sgi a ∈ φ.range := fun a ha ↦ ⟨_, hcompat ⟨a, ha⟩⟩
  set u := φ (IsLocalization.Away.invSelf (S := Localization.Away gi) gi)
  have hu : u * algebraMap S Sgi (gi : S) = 1 := by
    rw [mul_comm, ← hcompat, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have hu_mem : u ∈ φ.range := ⟨_, rfl⟩
  have key : ∀ a : S, algebraMap S Sgi a ∈ φ.range := by
    intro a
    have ha : a ∈ Algebra.adjoin R (gens : Set S) := by rw [hgens]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem s hs =>
      obtain ⟨y, K, M, hy⟩ := hwit s hs
      have hy' := congrArg (algebraMap S Sgi) hy
      simp only [map_mul, map_pow] at hy'
      have huK : (u * algebraMap S Sgi gi) ^ K = 1 := by rw [hu, one_pow]
      have : algebraMap S Sgi s = u ^ K * (algebraMap S Sgi gi ^ M * algebraMap S Sgi y) := by
        linear_combination -algebraMap S Sgi s * huK + u ^ K * hy'
      rw [this]
      exact mul_mem (pow_mem hu_mem K) (mul_mem (pow_mem (mem _ gi.2) M) (mem _ y.2))
    | algebraMap r => exact mem _ (S''.algebraMap_mem r)
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  intro b
  obtain ⟨n, a, hna⟩ := IsLocalization.Away.surj (S''.val.toRingHom gi) b
  change b * algebraMap S Sgi (gi : S) ^ n = _ at hna
  have hb : b = algebraMap S Sgi a * u ^ n := by
    rw [← hna, mul_assoc, ← mul_pow, mul_comm (algebraMap S Sgi (gi : S)), hu, one_pow, mul_one]
  exact hb ▸ mul_mem (key a) (pow_mem hu_mem n)

/-- There are finitely many `t ∈ S'` with `S'_t → S_t` bijective whose basic opens `D(t)` cover
`Spec S`. -/
theorem exists_finset_awayMap_integralClosure_bijective [Algebra.FiniteType R S]
    [Algebra.QuasiFinite R S] :
    ∃ T : Finset (integralClosure R S),
      (∀ t ∈ T, Function.Bijective (Localization.awayMap (integralClosure R S).val.toRingHom t)) ∧
      ∀ q : PrimeSpectrum S, ∃ t ∈ T, (t : S) ∉ q.asIdeal := by
  classical
  choose G hGq hGbij using exists_awayMap_integralClosure_bijective (R := R) (S := S)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun q ↦ (PrimeSpectrum.basicOpen (G q : S) : Set (PrimeSpectrum S)))
    (fun _ ↦ PrimeSpectrum.isOpen_basicOpen) fun q _ ↦ Set.mem_iUnion.2 ⟨q, hGq q⟩
  refine ⟨t.image G, Finset.forall_mem_image.2 fun q _ ↦ hGbij q, fun q ↦ ?_⟩
  obtain ⟨p, hp, hq⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ q))
  exact ⟨G p, Finset.mem_image_of_mem G hp, hq⟩

/-- Given finitely many `t ∈ S'` with `S'_t → S_t` bijective, there is a module-finite
`R`-subalgebra `S'' ⊆ S'` containing every `t` with `S''_t → S_t` still bijective. -/
theorem exists_finite_subalgebra_awayMap_bijective [Algebra.FiniteType R S]
    (T : Finset (integralClosure R S))
    (hT : ∀ t ∈ T,
      Function.Bijective (Localization.awayMap (integralClosure R S).val.toRingHom t)) :
    ∃ S'' : Subalgebra R S, S'' ≤ integralClosure R S ∧ Module.Finite R S'' ∧
      ∀ t ∈ T, ∃ ht : (t : S) ∈ S'',
        Function.Bijective (Localization.awayMap S''.val.toRingHom ⟨t, ht⟩) := by
  classical
  obtain ⟨gens, hgens⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra R S).FG)
  choose y K M hy using fun (t : T) (s : gens) ↦
    exists_pow_mul_eq_of_awayMap_surjective _ _ (hT t t.2).surjective (s : S)
  set gset : Set S := Set.range (fun t : T ↦ ((t : integralClosure R S) : S)) ∪
    Set.range (fun p : T × gens ↦ (y p.1 p.2 : S))
  have hint : gset ⊆ integralClosure R S := by
    rintro x (⟨t, rfl⟩ | ⟨p, rfl⟩) <;> exact SetLike.coe_mem _
  refine ⟨Algebra.adjoin R gset, Algebra.adjoin_le hint,
    Algebra.finite_adjoin_of_finite_of_isIntegral ((Set.finite_range _).union (Set.finite_range _))
      hint, fun t ht ↦ ⟨Algebra.subset_adjoin (Or.inl ⟨⟨t, ht⟩, rfl⟩), ?_, ?_⟩⟩
  · unfold Localization.awayMap IsLocalization.Away.map
    exact IsLocalization.map_injective_of_injective _ _ _ Subtype.val_injective
  · exact st2_surj_lemma _ _ gens hgens fun s hs ↦
      ⟨⟨y ⟨t, ht⟩ ⟨s, hs⟩, Algebra.subset_adjoin (Or.inr ⟨(⟨t, ht⟩, ⟨s, hs⟩), rfl⟩)⟩,
        K ⟨t, ht⟩ ⟨s, hs⟩, M ⟨t, ht⟩ ⟨s, hs⟩, hy ⟨t, ht⟩ ⟨s, hs⟩⟩

/-- There is an `R`-subalgebra `S''` of `S`, contained in the integral closure `S'` and finite as
an `R`-module, such that `Spec(S) → Spec(S'')` is an open topological embedding and
`S''_g → S_g` is bijective for every `g ∈ S''` whose basic open `D(g)` lies in the image of that
map. -/
@[stacks 00QB "(3)",
  ega "III 4.4.3" "affine case, X=X'",
  ega "IV 8.12.6" "affine case",
  ega "IV 18.12.13" "affine case",
  ega "III 4.4.6" "special case",
  ega "IV 8.12.9" "Affine case",
  sga "1 VIII 6.4" "affine case"]
theorem quasiFinite_exists_finite_subalgebra
    [Algebra.FiniteType R S] [Algebra.QuasiFinite R S] :
    ∃ S'' : Subalgebra R S, S'' ≤ integralClosure R S ∧ Module.Finite R S'' ∧
      IsOpenEmbedding (PrimeSpectrum.comap S''.val.toRingHom) ∧
      ∀ g : S'', (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum S'')) ⊆
          Set.range (PrimeSpectrum.comap S''.val.toRingHom) →
        Function.Bijective (Localization.awayMap S''.val.toRingHom g) := by
  obtain ⟨T, hTbij, hTcov⟩ := exists_finset_awayMap_integralClosure_bijective (R := R) (S := S)
  obtain ⟨S'', hle, hfin, hS''⟩ := exists_finite_subalgebra_awayMap_bijective T hTbij
  have H : ∀ q : PrimeSpectrum S, ∃ r : S'', S''.val.toRingHom r ∉ q.asIdeal ∧
      Function.Bijective (Localization.awayMap S''.val.toRingHom r) := fun q ↦ by
    obtain ⟨t, htT, htq⟩ := hTcov q
    obtain ⟨ht, hbij⟩ := hS'' t htT
    exact ⟨⟨t, ht⟩, htq, hbij⟩
  exact ⟨S'', hle, hfin, isOpenEmbedding_comap_of_forall_exists_awayMap_bijective _ H,
    awayMap_bijective_of_basicOpen_subset_range _ Subtype.val_injective H⟩

end
