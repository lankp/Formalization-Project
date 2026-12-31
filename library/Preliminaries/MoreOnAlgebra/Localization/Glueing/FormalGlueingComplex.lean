/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Localization/Glueing/FormalGlueingComplex/Basic.lean
StacksFrontier/RingTheory/Localization/Glueing/FormalGlueingComplex/Exact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Lie.OfAssociative
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingFlatIsomorphism
public import Preliminaries.Tags.StacksAttribute

/-!
# The glueing complex of a module

Let `R → S` be a ring map, let `f = (f₁, …, fₜ)` be a finite family in `R`, and let `M` be an
`R`-module.  This file constructs the complex

`M → (M ⊗[R] S) × ∏ i, M_{fᵢ} → (∏ i, (M ⊗[R] S)_{fᵢ}) × ∏ i < j, M_{fᵢ fⱼ}`

and proves that it is exact, at `M` too, if `R → S` is flat and induces an isomorphism
`R / I ≅ S / IS` for `I = (f₁, …, fₜ)`.

The products over indices and over pairs of indices are products over the subsets of `Fin t` with
one and two elements.  The component of the second map at `{i, j}`, `i < j`, is `mᵢ - mⱼ`, the
negative of the Čech differential.

## Main definitions

* `FormalGlueing.glueingAlpha`, `FormalGlueing.glueingBeta`: the two maps of the complex.

## Main results

* `FormalGlueing.glueingBeta_comp_glueingAlpha`: the composite is zero.
* `FormalGlueing.glueingComplex_exact`: the complex is exact.

## References

* [Stacks Project, Tag 05EJ](https://stacks.math.columbia.edu/tag/05EJ)
* [Stacks Project, Tag 05EK](https://stacks.math.columbia.edu/tag/05EK)
-/

@[expose] public section

namespace FormalGlueing

open Cech TensorProduct Function

universe u v w

variable {R : Type u} [CommRing R] (S : Type v) [CommRing S] [Algebra R S]
variable {r : ℕ} (f : Fin r → R) (M : Type w) [AddCommGroup M] [Module R M]

/-! ### The maps -/

/-- The product of the localizations of `N` at the products of `p` distinct members of `f`.  In
degrees one and two these are `∏ i, N_{fᵢ}` and `∏ i < j, N_{fᵢ fⱼ}`.  It is an abbreviation
because its elements are used as functions. -/
abbrev GlueingTerm (N : Type*) [AddCommGroup N] [Module R N] (p : ℕ) :=
  (s : {s : Finset (Fin r) // s.card = p}) → cechMod f N s.1

/-- Removing a member from a set of `p + 1` indices gives a set of `p` indices. -/
def eraseIndex (p : ℕ) (T : {s : Finset (Fin r) // s.card = p + 1}) (k : T.1) :
    {s : Finset (Fin r) // s.card = p} :=
  ⟨T.1.erase k, by rw [Finset.card_erase_of_mem k.2, T.2]; lia⟩

/-- The diagonal map `N → ∏ i, N_{fᵢ}`. -/
noncomputable def localizationDiagonal (N : Type*) [AddCommGroup N] [Module R N] :
    N →ₗ[R] GlueingTerm f N 1 :=
  LinearMap.pi fun s ↦ LocalizedModule.mkLinearMap (cechSub f s.1) N

/-- The localizations of the map `M → M ⊗[R] S`, `m ↦ m ⊗ 1`, at the products of members of
`f`. -/
noncomputable def localizationTensorMap (p : ℕ) :
    GlueingTerm f M p →ₗ[R] GlueingTerm f (TensorProduct R M S) p :=
  LinearMap.pi fun s ↦
    ((LocalizedModule.map (cechSub f s.1) ((TensorProduct.mk R M S).flip 1)).restrictScalars R).comp
      (LinearMap.proj s : GlueingTerm f M p →ₗ[R] cechMod f M s.1)

/-- The alternating Čech differential on products of localizations. -/
noncomputable def glueingDifferential (N : Type*) [AddCommGroup N] [Module R N] (p : ℕ) :
    GlueingTerm f N p →ₗ[R] GlueingTerm f N (p + 1) :=
  LinearMap.pi fun T ↦
    ∑ k ∈ T.1.attach, cechSign T.1 k •
      (cechι f N (Finset.erase_subset _ _)).comp (LinearMap.proj (eraseIndex p T k))

/-- The first map of the glueing complex: `m` goes to `m ⊗ 1` and the family of the `m / 1`. -/
noncomputable def glueingAlpha : M →ₗ[R] TensorProduct R M S × GlueingTerm f M 1 :=
  LinearMap.prod ((TensorProduct.mk R M S).flip 1) (localizationDiagonal f M)

/-- The second map of the glueing complex: its components are `m' / 1 - mᵢ ⊗ 1` and, for `i < j`,
`mᵢ - mⱼ`. -/
noncomputable def glueingBeta :
    TensorProduct R M S × GlueingTerm f M 1 →ₗ[R]
      GlueingTerm f (TensorProduct R M S) 1 × GlueingTerm f M 2 :=
  LinearMap.prod
    ((localizationDiagonal f (TensorProduct R M S)).comp
        (LinearMap.fst R (TensorProduct R M S) (GlueingTerm f M 1)) -
      (localizationTensorMap S f M 1).comp
        (LinearMap.snd R (TensorProduct R M S) (GlueingTerm f M 1)))
    (-(glueingDifferential f M 1).comp
      (LinearMap.snd R (TensorProduct R M S) (GlueingTerm f M 1)))

/-! ### Cocycles -/

variable {M}

/-- The set `{i}` as an index of `GlueingTerm f M 1`.  It is an abbreviation so that `x {i}` has
its components in `M_{fᵢ}`. -/
abbrev singletonIndex (i : Fin r) : {s : Finset (Fin r) // s.card = 1} :=
  ⟨{i}, Finset.card_singleton i⟩

private theorem restricted_component_congr {p : ℕ} (x : GlueingTerm f M p)
    {s t : {s : Finset (Fin r) // s.card = p}} (hst : s = t) {T : Finset (Fin r)}
    (hs : s.val ⊆ T) (ht : t.val ⊆ T) : cechι f M hs (x s) = cechι f M ht (x t) := by
  subst t
  rfl

/-- The component of the Čech differential at `{i, j}`, `i < j`, is the difference of the
restrictions of the components at `j` and at `i`. -/
theorem glueingDifferential_apply_pair (x : GlueingTerm f M 1) {i j : Fin r} (hij : i < j) :
    glueingDifferential f M 1 x ⟨{i, j}, by simp [ne_of_lt hij]⟩ =
      cechι f M (show ({j} : Finset (Fin r)) ⊆ {i, j} by simp) (x (singletonIndex j)) -
        cechι f M (show ({i} : Finset (Fin r)) ⊆ {i, j} by simp) (x (singletonIndex i)) := by
  let T : {s : Finset (Fin r) // s.card = 2} := ⟨{i, j}, by simp [ne_of_lt hij]⟩
  let a : T.val := ⟨i, by simp [T]⟩
  let b : T.val := ⟨j, by simp [T]⟩
  have hT : T.val.attach = {a, b} := by
    ext ⟨k, hk⟩
    have : k = i ∨ k = j := by simpa [T] using hk
    simpa [a, b, Subtype.ext_iff] using this
  have ha : eraseIndex 1 T a = singletonIndex j :=
    Subtype.ext (Finset.erase_insert (by simpa using hij.ne))
  have hb : eraseIndex 1 T b = singletonIndex i :=
    Subtype.ext (by simp [eraseIndex, T, b, Finset.pair_comm i j, hij.ne'])
  have hsa : cechSign T.val a.val = 1 := by
    simp [cechSign, T, a, Finset.filter_insert, Finset.filter_singleton, hij.not_gt]
  have hsb : cechSign T.val b.val = -1 := by
    simp [cechSign, T, b, Finset.filter_insert, Finset.filter_singleton, hij]
  change glueingDifferential f M 1 x T = _
  simp only [glueingDifferential, LinearMap.pi_apply, LinearMap.sum_apply]
  rw [hT, Finset.sum_pair (fun h ↦ hij.ne (congrArg Subtype.val h)), hsa, hsb]
  simp only [one_smul, neg_smul, LinearMap.neg_apply, ← sub_eq_add_neg]
  exact congrArg₂ (· - ·) (restricted_component_congr f x ha (Finset.erase_subset _ _) _)
    (restricted_component_congr f x hb (Finset.erase_subset _ _) _)

/-- An element of `∏ i, M_{fᵢ}` is a cocycle if and only if any two of its components agree on the
overlap. -/
theorem glueingDifferential_eq_zero_iff (x : GlueingTerm f M 1) :
    glueingDifferential f M 1 x = 0 ↔
      ∀ i j : Fin r,
        cechι f M (show ({i} : Finset (Fin r)) ⊆ {i, j} by simp) (x (singletonIndex i)) =
          cechι f M (show ({j} : Finset (Fin r)) ⊆ {i, j} by simp) (x (singletonIndex j)) := by
  constructor
  · intro hx i j
    have key (a b : Fin r) (hab : a < b) :
        cechι f M (show ({a} : Finset (Fin r)) ⊆ {a, b} by simp) (x (singletonIndex a)) =
          cechι f M (show ({b} : Finset (Fin r)) ⊆ {a, b} by simp) (x (singletonIndex b)) :=
      (sub_eq_zero.1 ((glueingDifferential_apply_pair f x hab).symm.trans (congrFun hx _))).symm
    rcases lt_trichotomy i j with h | rfl | h
    · exact key i j h
    · rfl
    · have h' : ∀ (hi : ({i} : Finset (Fin r)) ⊆ {j, i}) (hj : ({j} : Finset (Fin r)) ⊆ {j, i}),
          cechι f M hi (x (singletonIndex i)) = cechι f M hj (x (singletonIndex j)) :=
        fun _ _ ↦ (key j i h).symm
      rw [Finset.pair_comm j i] at h'
      exact h' _ _
  · intro hx
    have key (T) (hT : Finset.card T = 2) (a b : Fin r) (hab : a < b) (h : T = {a, b}) :
        glueingDifferential f M 1 x ⟨T, hT⟩ = 0 := by
      subst h
      exact (glueingDifferential_apply_pair f x hab).trans (sub_eq_zero.2 (hx a b).symm)
    funext ⟨T, hT⟩
    obtain ⟨i, j, hij, h⟩ := Finset.card_eq_two.1 hT
    exact hij.lt_or_gt.elim (key T hT i j · h) (key T hT j i · (h.trans (Finset.pair_comm i j)))

variable (M) in
/-- The maps `glueingAlpha` and `glueingBeta` form a complex. -/
@[stacks 05EJ]
theorem glueingBeta_comp_glueingAlpha : (glueingBeta S f M).comp (glueingAlpha S f M) = 0 := by
  ext m : 1
  refine Prod.ext ?_ (neg_eq_zero.2 ((glueingDifferential_eq_zero_iff f _).2 fun i j ↦ ?_))
  · funext T
    simp [glueingBeta, glueingAlpha, localizationDiagonal, localizationTensorMap]
  · exact (cechι_mk f M _ m).trans (cechι_mk f M _ m).symm

/-- A cocycle that vanishes at `i` is killed by a power of `fᵢ`. -/
private theorem exists_pow_smul_eq_zero_of_apply_eq_zero {x : GlueingTerm f M 1}
    (hx : glueingDifferential f M 1 x = 0) {i : Fin r} (hi : x (singletonIndex i) = 0)
    (j : Fin r) : ∃ n : ℕ, f i ^ n • x (singletonIndex j) = 0 := by
  by_cases hij : i = j
  · subst j
    exact ⟨0, by rw [hi, smul_zero]⟩
  obtain ⟨⟨m, ⟨_, e, rfl⟩⟩, hm⟩ := IsLocalizedModule.surj (cechSub f {j})
    (LocalizedModule.mkLinearMap (cechSub f {j}) M) (x (singletonIndex j))
  simp only [Finset.prod_singleton, Submonoid.mk_smul] at hm
  have h0 : LocalizedModule.mkLinearMap (cechSub f {i, j}) M m = 0 := by
    rw [← cechι_mk f M (s := {j}) (by simp), ← hm, map_smul,
      ← (glueingDifferential_eq_zero_iff f x).1 hx i j, hi, map_zero, smul_zero]
  obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero_of_isLocalizedModule (a := ∏ k ∈ {i, j}, f k) _ h0
  rw [Finset.prod_pair hij, mul_pow] at hn
  refine ⟨n, IsLocalizedModule.smul_injective (S := cechSub f {j})
    (LocalizedModule.mkLinearMap (cechSub f {j}) M) ⟨_, n + e, rfl⟩ ?_⟩
  change (∏ k ∈ {j}, f k) ^ (n + e) • (f i ^ n • x (singletonIndex j)) =
    (∏ k ∈ {j}, f k) ^ (n + e) • 0
  rw [Finset.prod_singleton, smul_zero, smul_comm, pow_add, mul_smul, hm, smul_smul, ← map_smul,
    hn, map_zero]

/-- A cocycle is `I`-power torsion modulo the image of `M`. -/
private theorem exists_pow_smul_mem_range_localizationDiagonal {x : GlueingTerm f M 1}
    (hx : glueingDifferential f M 1 x = 0) (i : Fin r) :
    ∃ n : ℕ, f i ^ n • x ∈ LinearMap.range (localizationDiagonal f M) := by
  obtain ⟨⟨m, ⟨_, e, rfl⟩⟩, hm⟩ := IsLocalizedModule.surj (cechSub f {i})
    (LocalizedModule.mkLinearMap (cechSub f {i}) M) (x (singletonIndex i))
  simp only [Finset.prod_singleton, Submonoid.mk_smul] at hm
  have hz : glueingDifferential f M 1 (f i ^ e • x - localizationDiagonal f M m) = 0 := by
    rw [map_sub, map_smul, hx, smul_zero, zero_sub]
    exact congrArg Prod.snd (LinearMap.congr_fun (glueingBeta_comp_glueingAlpha R f M) m)
  choose n hn using exists_pow_smul_eq_zero_of_apply_eq_zero f hz (i := i) (sub_eq_zero.2 hm)
  refine ⟨(∑ j, n j) + e, f i ^ (∑ j, n j) • m, ?_⟩
  rw [map_smul, pow_add, mul_smul, eq_comm, ← sub_eq_zero, ← smul_sub]
  funext ⟨s, hs⟩
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 hs
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (f := n)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
  rw [hk, pow_add, mul_smul]
  exact (congrArg (f i ^ k • ·) (hn j)).trans (smul_zero _)

/-! ### Exactness -/

/-- Localization commutes with `- ⊗[R] S`. -/
private theorem exists_localizationTensorEquiv (T : Submonoid R) :
    ∃ e : LocalizedModule T (M ⊗[R] S) ≃ₗ[R] S ⊗[R] LocalizedModule T M,
      (∀ y, e (LocalizedModule.mkLinearMap T _ y) =
        (LocalizedModule.mkLinearMap T M).lTensor S (TensorProduct.comm R M S y)) ∧
      ∀ x, e (LocalizedModule.map T ((TensorProduct.mk R M S).flip 1) x) = 1 ⊗ₜ x := by
  let l := LocalizedModule.mkLinearMap T M
  have : IsLocalizedModule T (l.rTensor S) :=
    (inferInstance : IsLocalizedModule T (AlgebraTensorModule.rTensor R S l))
  let e := (IsLocalizedModule.linearEquiv T (LocalizedModule.mkLinearMap T (M ⊗[R] S))
    (l.rTensor S)).trans (TensorProduct.comm R _ S)
  have he y : e (LocalizedModule.mkLinearMap T _ y) = l.lTensor S (TensorProduct.comm R M S y) :=
    (congrArg _ (IsLocalizedModule.linearEquiv_apply T _ _ y)).trans
      (LinearMap.lTensor_comm _ _).symm
  have := IsLocalizedModule.of_linearEquiv T (l.rTensor S) (TensorProduct.comm R _ S)
  have h : e.toLinearMap ∘ₗ
      (LocalizedModule.map T ((TensorProduct.mk R M S).flip 1)).restrictScalars R =
        TensorProduct.mk R S _ 1 := by
    refine IsLocalizedModule.linearMap_ext T l
      ((TensorProduct.comm R _ S).toLinearMap ∘ₗ l.rTensor S) (LinearMap.ext fun m ↦ ?_)
    refine (congrArg e (LocalizedModule.map_mk _ _ _ _)).trans ((he (m ⊗ₜ 1)).trans ?_)
    simp [l]
  exact ⟨e, he, LinearMap.congr_fun h⟩

/-- If `R → S` is flat and induces an isomorphism modulo the ideal generated by `f`, then the
glueing complex of every `R`-module is exact, including at its initial term. -/
@[stacks 05EK]
theorem glueingComplex_exact
    (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
    {r : ℕ} (f : Fin r → R) (M : Type w) [AddCommGroup M] [Module R M]
    (hflat : Module.Flat R S)
    (hq : Function.Bijective
      (Ideal.quotientMap
        ((Ideal.span (Set.range f)).map (algebraMap R S))
        (algebraMap R S) Ideal.le_comap_map)) :
    Function.Injective (glueingAlpha S f M) ∧
      Function.Exact (glueingAlpha S f M) (glueingBeta S f M) := by
  have hker m (hm : localizationDiagonal f M m = 0) i : ∃ n : ℕ, f i ^ n • m = 0 := by
    simpa using exists_pow_smul_eq_zero_of_isLocalizedModule (a := ∏ k ∈ {i}, f k)
      (LocalizedModule.mkLinearMap (cechSub f {i}) M) (congrFun hm (singletonIndex i))
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun m hm ↦ ?_
    refine eq_zero_of_one_tmul_eq_zero (S := S) hq (hker m (congrArg Prod.snd hm)) ?_
    exact (TensorProduct.comm R S M).injective
      ((congrArg Prod.fst hm).trans (map_zero (TensorProduct.comm R S M)).symm)
  · refine LinearMap.exact_of_comp_of_mem_range (glueingBeta_comp_glueingAlpha S f M) ?_
    rintro ⟨y, x⟩ hxy
    have hd : glueingDifferential f M 1 x = 0 := neg_eq_zero.1 (congrArg Prod.snd hxy)
    have hy : (localizationDiagonal f M).lTensor S (TensorProduct.comm R M S y) = 1 ⊗ₜ x := by
      apply (TensorProduct.piRight R R S _).injective
      funext s
      obtain ⟨e, he, he'⟩ := exists_localizationTensorEquiv (M := M) S (cechSub f s.1)
      have h : localizationDiagonal f (M ⊗[R] S) y = localizationTensorMap S f M 1 x :=
        sub_eq_zero.1 (congrArg Prod.fst hxy)
      exact (piRight_lTensor_pi _ _ _ s).trans
        ((he y).symm.trans ((congrArg e (congrFun h s)).trans (he' (x s))))
    obtain ⟨m, hm, hmy⟩ := exists_of_lTensor_eq_one_tmul hq _ hker
      (exists_pow_smul_mem_range_localizationDiagonal f hd) hy
    exact ⟨m, Prod.ext ((TensorProduct.comm R M S).injective hmy) hm⟩

end FormalGlueing
