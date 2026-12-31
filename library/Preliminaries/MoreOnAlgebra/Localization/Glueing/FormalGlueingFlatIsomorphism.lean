/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Localization/Glueing/FormalGlueingFlatIsomorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.IPowerTorsion.Resolution
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion
public import Preliminaries.Tags.StacksAttribute

/-!
# Flat ring maps that are isomorphisms modulo an ideal

Let `R → S` be a flat map of commutative rings, let `I = (f₁, …, fₜ)` be an ideal of `R`, and
suppose that `R / I → S / IS` is an isomorphism.  Then `M → S ⊗[R] M` is an isomorphism for every
`I`-power torsion module `M`.  This file draws the consequences that formal glueing needs.

An element `m` is killed by a power of `I` if and only if each `fᵢ` has a power that kills it; the
hypotheses below are stated in the second form.

## Main results

* `FormalGlueing.exists_of_lTensor_eq_one_tmul`: a map with `I`-power torsion kernel and cokernel
  makes a Cartesian square with its base change.
* `FormalGlueing.liftBaseChange_bijective_of_isPullback`: the pullback `H` of `Z → S ⊗[R] Z` along
  an `S`-linear map `G → S ⊗[R] Z` with `I`-power torsion kernel and cokernel satisfies
  `S ⊗[R] H ≅ G`.
* `FormalGlueing.exists_shortExactSequence_lift_of_flat_baseChange`: an extension over `S` of
  `S ⊗[R] M` by `S ⊗[R] N`, with `M` an `I`-power torsion module, comes from one over `R`.

## References

* [Stacks Project, Tag 05E9](https://stacks.math.columbia.edu/tag/05E9)
* [Stacks Project, Tag 05EC](https://stacks.math.columbia.edu/tag/05EC)
* [Stacks Project, Tag 05EG](https://stacks.math.columbia.edu/tag/05EG)
-/

@[expose] public section

open TensorProduct Function

namespace FormalGlueing

universe u v w x y

add_to_stacks 05E9 "the base-change criterion on ideal-power torsion modules"
  IPowerTorsion.baseChange_bijective_iff_quotientMap_bijective

add_to_stacks 05EC "the torsion-submodule isomorphism and the equivalence of subcategories"
  IPowerTorsion.baseChange_equiv_of_quotientMap_bijective

/-! ### Localization at one element -/

section Localization

variable {R : Type*} [CommRing R] {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [Module R A] [Module R B] [Module R C] {a : R}

/-- If `g` has `a`-power torsion kernel and cokernel, then the composite of `g` with a
localization at `a` is a localization at `a`. -/
theorem isLocalizedModule_comp_of_torsion {g : A →ₗ[R] B} (p : B →ₗ[R] C)
    [IsLocalizedModule (Submonoid.powers a) p] (hk : ∀ x, g x = 0 → ∃ n : ℕ, a ^ n • x = 0)
    (hr : ∀ b, ∃ n : ℕ, a ^ n • b ∈ LinearMap.range g) :
    IsLocalizedModule (Submonoid.powers a) (p ∘ₗ g) where
  map_units := IsLocalizedModule.map_units p
  surj c := by
    obtain ⟨⟨b, s⟩, hs⟩ := IsLocalizedModule.surj (Submonoid.powers a) p c
    obtain ⟨n, x, hx⟩ := hr b
    refine ⟨⟨x, ⟨a ^ n, n, rfl⟩ * s⟩, ?_⟩
    rw [LinearMap.comp_apply, hx, map_smul, ← hs, mul_smul]
    exact Submonoid.smul_def _ _
  exists_of_eq {x y} h := by
    obtain ⟨s, hs⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers a) (f := p) h
    obtain ⟨n, hn⟩ := hk (s • (x - y)) (by
      rw [smul_sub, map_sub, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, hs,
        sub_self])
    refine ⟨⟨a ^ n, n, rfl⟩ * s, sub_eq_zero.1 ?_⟩
    rw [← smul_sub, mul_smul]
    exact hn

/-- The kernel of a localization at `a` is `a`-power torsion. -/
theorem exists_pow_smul_eq_zero_of_isLocalizedModule (p : A →ₗ[R] C)
    [IsLocalizedModule (Submonoid.powers a) p] {x : A} (hx : p x = 0) :
    ∃ n : ℕ, a ^ n • x = 0 := by
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers a)
    (hx.trans (map_zero p).symm)
  exact ⟨n, hn.trans (smul_zero _)⟩

variable {g : A →ₗ[R] B}

/-- If `p` and `p ∘ g` are localizations at `a`, then the cokernel of `g` is `a`-power
torsion. -/
theorem exists_pow_smul_mem_range_of_isLocalizedModule_comp (p : B →ₗ[R] C)
    [IsLocalizedModule (Submonoid.powers a) p] [IsLocalizedModule (Submonoid.powers a) (p ∘ₗ g)]
    (b : B) : ∃ n : ℕ, a ^ n • b ∈ LinearMap.range g := by
  obtain ⟨⟨x, ⟨_, m, rfl⟩⟩, hx⟩ := IsLocalizedModule.surj (Submonoid.powers a) (p ∘ₗ g) (p b)
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers a) (f := p)
    (x₁ := a ^ m • b) (x₂ := g x) ((map_smul p _ _).trans hx)
  refine ⟨n + m, a ^ n • x, ?_⟩
  rw [map_smul, pow_add, mul_smul]
  exact hn.symm

end Localization

/-- An element is killed by a power of `(f₁, …, fₜ)` if and only if each `fᵢ` has a power that
kills it. -/
theorem mem_primaryComponent_span_range_iff {R ι M : Type*} [CommRing R] [Finite ι]
    (f : ι → R) [AddCommGroup M] [Module R M] {m : M} :
    m ∈ Ideal.primaryComponent M (Ideal.span (Set.range f)) ↔ ∀ i, ∃ n : ℕ, f i ^ n • m = 0 := by
  simp only [Ideal.primaryComponent_mem, Submodule.mem_torsionBySet_iff, SetLike.coe_sort_coe,
    Subtype.forall]
  refine ⟨fun ⟨n, h⟩ i ↦
    ⟨n, h _ (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) n)⟩, fun h ↦ ?_⟩
  let J : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R M m)
  have hle : Ideal.span (Set.range f) ≤ J.radical :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle
    (Submodule.fg_span (Set.finite_range f))
  exact ⟨n, fun a ha ↦ hn ha⟩

/-- The components of the base change of a map to a finite product are the base changes of its
components. -/
theorem piRight_lTensor_pi {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] (S : Type*)
    [AddCommGroup S] [Module R S] {M : Type*} [AddCommGroup M] [Module R M] {N : ι → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] (l : ∀ i, M →ₗ[R] N i) (z : S ⊗[R] M)
    (i : ι) : TensorProduct.piRight R R S N ((LinearMap.pi l).lTensor S z) i =
      (l i).lTensor S z := by
  induction z using TensorProduct.inductionOn with
  | tmul s m => simp
  | add x y hx hy => simp only [map_add, hx, hy, Pi.add_apply]

/-- The base change of the `i`-th projection of a finite product is the `i`-th projection of the
product of the base changes. -/
theorem lTensor_proj_apply {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] (S : Type*)
    [AddCommGroup S] [Module R S] {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (i : ι) (z : S ⊗[R] ∀ i, N i) :
    (LinearMap.proj i : (∀ i, N i) →ₗ[R] N i).lTensor S z = TensorProduct.piRight R R S N z i := by
  induction z using TensorProduct.inductionOn with
  | tmul s m => simp
  | add x y hx hy => simp only [map_add, hx, hy, Pi.add_apply]

section FlatBaseChange

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
  {t : ℕ} {f : Fin t → R}
  (hq : Bijective (Ideal.quotientMap ((Ideal.span (Set.range f)).map (algebraMap R S))
    (algebraMap R S) Ideal.le_comap_map))
include hq

/-- The unit `M → S ⊗[R] M` is bijective if every element of `M` is killed by a power of each
`fᵢ`. -/
theorem one_tmul_bijective {M : Type w} [AddCommGroup M] [Module R M]
    (hM : ∀ (m : M) i, ∃ n : ℕ, f i ^ n • m = 0) : Bijective (TensorProduct.mk R S M 1) := by
  let e : ULift.{max u v} M ≃ₗ[R] M := ULift.moduleEquiv
  have h := IPowerTorsion.one_tmul_bijective <|
    (IPowerTorsion.baseChange_bijective_iff_quotientMap_bijective R S _ inferInstance).2 hq
      (ULift.{max u v} M) <| IPowerTorsion.isIPowerTorsion_of_mem_primaryComponent _ fun m ↦
        (mem_primaryComponent_span_range_iff f).2 fun i ↦ (hM (e m) i).imp fun n hn ↦
          e.injective ((map_smul e _ _).trans (hn.trans (map_zero e).symm))
  convert (e.lTensor S).bijective.comp (h.comp e.symm.bijective) using 1
  ext m
  simp

/-- An element of `S ⊗[R] M` that is killed by a power of each `fᵢ` is `1 ⊗ m` for such an
element `m`. -/
theorem exists_one_tmul_eq {M : Type w} [AddCommGroup M] [Module R M] {z : S ⊗[R] M}
    (hz : ∀ i, ∃ n : ℕ, f i ^ n • z = 0) :
    ∃ m : M, (∀ i, ∃ n : ℕ, f i ^ n • m = 0) ∧ (1 : S) ⊗ₜ[R] m = z := by
  let e : ULift.{max u v} M ≃ₗ[R] M := ULift.moduleEquiv
  obtain ⟨g, hg⟩ := IPowerTorsion.primaryComponent_baseChange_equiv.{u, v, w} (S := S) _
    (Submodule.fg_span (Set.finite_range f)) inferInstance hq (ULift.{max u v} M)
  have hz' : (e.lTensor S).symm z ∈ Ideal.primaryComponent (S ⊗[R] ULift.{max u v} M)
      ((Ideal.span (Set.range f)).map (algebraMap R S)) := by
    rw [Ideal.map_span, ← Set.range_comp, mem_primaryComponent_span_range_iff]
    refine fun i ↦ (hz i).imp fun n hn ↦ ?_
    rw [comp_apply, ← map_pow, algebraMap_smul, ← map_smul, hn, map_zero]
  obtain ⟨m, hm⟩ := g.surjective ⟨_, hz'⟩
  refine ⟨e m.1, fun i ↦ ((mem_primaryComponent_span_range_iff f).1 m.2 i).imp fun n hn ↦
    (map_smul e _ _).symm.trans ((congrArg e hn).trans (map_zero e)),
    (e.lTensor S).symm.injective ?_⟩
  exact (by simp : (e.lTensor S).symm (1 ⊗ₜ e m.1) = (1 : S) ⊗ₜ[R] m.1).trans
    ((hg m).symm.trans (congrArg Subtype.val hm))

/-- An element `m` that is killed by a power of each `fᵢ` is zero if `1 ⊗ m` is. -/
theorem eq_zero_of_one_tmul_eq_zero {M : Type w} [AddCommGroup M] [Module R M] {m : M}
    (hm : ∀ i, ∃ n : ℕ, f i ^ n • m = 0) (h : (1 : S) ⊗ₜ[R] m = 0) : m = 0 := by
  let N := Ideal.primaryComponent M (Ideal.span (Set.range f))
  have hN := one_tmul_bijective hq (M := N) fun x i ↦
    ((mem_primaryComponent_span_range_iff f).1 x.2 i).imp fun n hn ↦ Subtype.ext hn
  let x : N := ⟨m, (mem_primaryComponent_span_range_iff f).2 hm⟩
  exact congrArg Subtype.val (hN.1 (a₁ := x) (a₂ := 0)
    (Module.Flat.lTensor_preserves_injective_linearMap (M := S) N.subtype N.subtype_injective
      (h.trans (by simp))))

variable {N : Type w} {P : Type x} [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
  (φ : N →ₗ[R] P)

/-- Modulo the image of `S ⊗[R] N`, an element of `S ⊗[R] P` that is torsion there is `1 ⊗ x` for
an element `x` of `P` that is torsion modulo the image of `N`. -/
theorem exists_eq_one_tmul_add_lTensor {z : S ⊗[R] P}
    (hz : ∀ i, ∃ n : ℕ, f i ^ n • z ∈ LinearMap.range (φ.lTensor S)) :
    ∃ (x : P) (y : S ⊗[R] N), (∀ i, ∃ n : ℕ, f i ^ n • x ∈ LinearMap.range φ) ∧
      z = 1 ⊗ₜ[R] x + φ.lTensor S y := by
  have hex := _root_.lTensor_exact S (LinearMap.exact_map_mkQ_range φ)
    (LinearMap.range φ).mkQ_surjective
  obtain ⟨q, hq', h⟩ := exists_one_tmul_eq hq (z := (LinearMap.range φ).mkQ.lTensor S z) fun i ↦
    (hz i).imp fun n hn ↦ (map_smul _ _ _).symm.trans ((hex _).2 hn)
  obtain ⟨x, rfl⟩ := (LinearMap.range φ).mkQ_surjective q
  obtain ⟨y, hy⟩ := (hex (z - 1 ⊗ₜ x)).1 (by rw [map_sub, ← h, LinearMap.lTensor_tmul, sub_self])
  exact ⟨x, y, fun i ↦ (hq' i).imp fun n hn ↦ (Submodule.Quotient.mk_eq_zero _).1 hn,
    by rw [hy, add_sub_cancel]⟩

/-- Let the kernel of `φ : N → P` be `I`-power torsion.  If `x : P` is `I`-power torsion modulo
the image of `φ` and `1 ⊗ x` is the image of `y : S ⊗[R] N`, then `x` and `y` come from one
element of `N`. -/
theorem exists_of_lTensor_eq_one_tmul (hφ : ∀ m, φ m = 0 → ∀ i, ∃ n : ℕ, f i ^ n • m = 0)
    {x : P} (hx : ∀ i, ∃ n : ℕ, f i ^ n • x ∈ LinearMap.range φ) {y : S ⊗[R] N}
    (hy : φ.lTensor S y = 1 ⊗ₜ x) : ∃ m, φ m = x ∧ (1 : S) ⊗ₜ[R] m = y := by
  have hex := _root_.lTensor_exact S (LinearMap.exact_map_mkQ_range φ)
    (LinearMap.range φ).mkQ_surjective
  have h0 : (LinearMap.range φ).mkQ x = 0 := by
    refine eq_zero_of_one_tmul_eq_zero (S := S) hq (fun i ↦ (hx i).imp fun n hn ↦ ?_) ?_
    · rw [← map_smul]
      exact (Submodule.Quotient.mk_eq_zero _).2 hn
    · exact (LinearMap.lTensor_tmul _ _ _ _).symm.trans ((hex _).2 ⟨y, hy⟩)
  obtain ⟨m, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 h0
  obtain ⟨z, hz⟩ := (Module.Flat.lTensor_exact S φ.exact_subtype_ker_map (y - 1 ⊗ₜ m)).1
    (by rw [map_sub, hy, LinearMap.lTensor_tmul, sub_self])
  obtain ⟨k, rfl⟩ := (one_tmul_bijective hq (M := LinearMap.ker φ) fun k i ↦
    (hφ k.1 k.2 i).imp fun n hn ↦ Subtype.ext hn).2 z
  refine ⟨m + k.1, by rw [map_add, k.2, add_zero], ?_⟩
  rw [tmul_add, ← eq_sub_iff_add_eq', ← hz]
  exact (LinearMap.lTensor_tmul S (LinearMap.ker φ).subtype 1 k).symm

/-- Let `c : G → S ⊗[R] Z` be `S`-linear with `I`-power torsion kernel and cokernel, and let `H`,
with maps `a : H → G` and `b : H → Z`, be the pullback of `c` and `Z → S ⊗[R] Z`.  Then `a`
induces an isomorphism `S ⊗[R] H ≅ G`. -/
theorem liftBaseChange_bijective_of_isPullback {G : Type x} {Z : Type y} {H : Type w}
    [AddCommGroup G] [Module R G] [Module S G] [IsScalarTower R S G]
    [AddCommGroup Z] [Module R Z] [AddCommGroup H] [Module R H]
    (c : G →ₗ[S] S ⊗[R] Z) (a : H →ₗ[R] G) (b : H →ₗ[R] Z) (hab : ∀ h, c (a h) = 1 ⊗ₜ b h)
    (hinj : ∀ h, a h = 0 → b h = 0 → h = 0)
    (hpb : ∀ g z, c g = 1 ⊗ₜ z → ∃ h, a h = g ∧ b h = z)
    (hker : ∀ g, c g = 0 → ∀ i, ∃ n : ℕ, f i ^ n • g = 0)
    (hcok : ∀ z i, ∃ n : ℕ, ∃ g, c g = f i ^ n • 1 ⊗ₜ z) : Bijective (a.liftBaseChange S) := by
  have hc (s : S ⊗[R] H) : c (a.liftBaseChange S s) = b.lTensor S s := by
    induction s using TensorProduct.inductionOn with
    | tmul s h => simp [hab, smul_tmul']
    | add s t hs ht => simp only [map_add, hs, ht]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro s hs
    obtain ⟨z, rfl⟩ := (Module.Flat.lTensor_exact S b.exact_subtype_ker_map s).1
      ((hc s).symm.trans (by rw [hs, map_zero]))
    obtain ⟨k, rfl⟩ := (one_tmul_bijective hq (M := LinearMap.ker b) fun k i ↦
      (hker (a k.1) (by rw [hab, k.2, tmul_zero]) i).imp fun n hn ↦ Subtype.ext <|
        hinj _ (by simpa using hn) (by simp)).2 z
    have hk : k.1 = 0 := hinj _ (by simpa using hs) k.2
    simp [hk]
  · have hr (w : S ⊗[R] Z) i : ∃ n : ℕ, f i ^ n • w ∈ LinearMap.range (b.lTensor S) := by
      induction w using TensorProduct.inductionOn with
      | tmul s z =>
        obtain ⟨n, g, hg⟩ := hcok z i
        obtain ⟨h, -, hh⟩ := hpb g (f i ^ n • z) (hg.trans (tmul_smul _ _ _).symm)
        exact ⟨n, s ⊗ₜ h, by rw [LinearMap.lTensor_tmul, hh, tmul_smul]⟩
      | add x y hx hy =>
        obtain ⟨n, hn⟩ := hx
        obtain ⟨m, hm⟩ := hy
        refine ⟨m + n, ?_⟩
        rw [smul_add, pow_add, mul_smul, mul_comm, mul_smul]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hn) (Submodule.smul_mem _ _ hm)
    intro g
    obtain ⟨z, s, -, hz⟩ := exists_eq_one_tmul_add_lTensor hq b (hr (c g))
    obtain ⟨h, hh, -⟩ := hpb (g - a.liftBaseChange S s) z (by rw [map_sub, hc, hz]; abel)
    exact ⟨1 ⊗ₜ h + s, by simp [hh]⟩

omit [Module.Flat R S] hq in
/-- The projections of the map `N → ∏ i, N_{fᵢ}` after base change to `S`, extended along an
injection `i` of `S ⊗[R] N` with `I`-power torsion cokernel. -/
private theorem exists_extend_localization (i : S ⊗[R] N →ₗ[R] P) (hi : Injective i)
    (hr : ∀ z j, ∃ n : ℕ, f j ^ n • z ∈ LinearMap.range i) :
    ∃ c : P →ₗ[R] S ⊗[R] (∀ j, LocalizedModule (Submonoid.powers (f j)) N),
      ∀ y, c (i y) = (LinearMap.pi fun j ↦ LocalizedModule.mkLinearMap
        (Submonoid.powers (f j)) N).lTensor S y := by
  let l j := LocalizedModule.mkLinearMap (Submonoid.powers (f j)) N
  let q j := LocalizedModule.mkLinearMap (Submonoid.powers (f j)) P
  have h₁ j : IsLocalizedModule (Submonoid.powers (f j)) ((l j).lTensor S) := by
    rw [← LinearMap.comm_comp_rTensor_comp_comm_eq]
    have : IsLocalizedModule (Submonoid.powers (f j)) ((l j).rTensor S) :=
      (inferInstance : IsLocalizedModule _ (AlgebraTensorModule.rTensor R S (l j)))
    exact IsLocalizedModule.of_linearEquiv _ _ (TensorProduct.comm R _ S)
  have h₂ j : IsLocalizedModule (Submonoid.powers (f j)) (q j ∘ₗ i) :=
    isLocalizedModule_comp_of_torsion (q j)
      (fun x hx ↦ ⟨0, by rw [hi (hx.trans (map_zero i).symm), smul_zero]⟩) (hr · j)
  let e j := IsLocalizedModule.linearEquiv (Submonoid.powers (f j)) (q j ∘ₗ i) ((l j).lTensor S)
  let π := TensorProduct.piRight R R S fun j ↦ LocalizedModule (Submonoid.powers (f j)) N
  refine ⟨π.symm.toLinearMap ∘ₗ LinearMap.pi fun j ↦ (e j).toLinearMap ∘ₗ q j, fun y ↦ ?_⟩
  refine π.symm_apply_eq.2 (funext fun j ↦ ?_)
  exact (IsLocalizedModule.linearEquiv_apply _ _ _ y).trans (piRight_lTensor_pi S l y j).symm

end FlatBaseChange

/-- The middle of an exact sequence with small ends is small. -/
private theorem small_of_exact {R : Type*} [Ring R] {N E M : Type*} [AddCommGroup N]
    [AddCommGroup E] [AddCommGroup M] [Module R N] [Module R E] [Module R M] [Small.{y} N]
    [Small.{y} M] (a : N →ₗ[R] E) (b : E →ₗ[R] M) (hab : Exact a b) (hb : Surjective b) :
    Small.{y} E :=
  small_of_surjective (f := fun x : N × M ↦ a x.1 + surjInv hb x.2) fun z ↦ by
    obtain ⟨n, hn⟩ := (hab (z - surjInv hb (b z))).1 (by rw [map_sub, surjInv_eq hb, sub_self])
    exact ⟨(n, b z), by simp [hn]⟩

/-- If `N → E' → M` is exact after base change to `S` and `M` is `r`-power torsion with
`M → S ⊗[R] M` surjective, then the cokernel of `S ⊗[R] N → E'` is `r`-power torsion. -/
private theorem exists_pow_smul_mem_range_of_exact {R S N M E' : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M] [AddCommGroup E']
    [Module R E'] [Module S E'] [IsScalarTower R S E'] (i : S ⊗[R] N →ₗ[S] E')
    (p : E' →ₗ[S] S ⊗[R] M) (hip : Exact i p) (hη : Surjective (TensorProduct.mk R S M 1)) {r : R}
    (hM : ∀ m : M, ∃ n : ℕ, r ^ n • m = 0) (z : E') :
    ∃ n : ℕ, r ^ n • z ∈ LinearMap.range (i.restrictScalars R) := by
  obtain ⟨m, hm⟩ := hη (p z)
  refine (hM m).imp fun n hn ↦ (hip _).1 ?_
  rw [← algebraMap_smul S, map_smul, ← hm, algebraMap_smul, ← map_smul, hn, map_zero]

section GlueingSubmodule

variable {R S N N' P : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup N] [Module R N]
  [AddCommGroup N'] [Module R N'] [AddCommGroup P] [Module R P] {t : ℕ} (f : Fin t → R)
  (φ : N →ₗ[R] N') (c : P →ₗ[R] S ⊗[R] N')

/-- The pairs `(x, z)` in `P × N'` with equal images in `S ⊗[R] N'` and `z` torsion modulo the image
of `N`. -/
private def glueingSubmodule : Submodule R (P × N') :=
  LinearMap.eqLocus (c ∘ₗ .fst R _ _) (TensorProduct.mk R S _ 1 ∘ₗ .snd R _ _) ⊓
    (Ideal.primaryComponent _ (Ideal.span (Set.range f))).comap
      ((LinearMap.range φ).mkQ ∘ₗ .snd R _ _)

private theorem mem_glueingSubmodule_iff (x : P) (z : N') :
    (x, z) ∈ glueingSubmodule f φ c ↔
      c x = 1 ⊗ₜ z ∧ ∀ j, ∃ n : ℕ, f j ^ n • z ∈ LinearMap.range φ :=
  and_congr Iff.rfl <| (mem_primaryComponent_span_range_iff f).trans <|
    forall_congr' fun _ ↦ exists_congr fun _ ↦ Submodule.Quotient.mk_eq_zero _

variable {f c}

/-- If `S ⊗[R] N → P` has torsion cokernel and `c` extends the base change of `φ` to `P`, then every
element of `P` is the first component of such a pair modulo the image of `S ⊗[R] N`. -/
private theorem exists_mem_glueingSubmodule_of_forall_range [Module.Flat R S]
    (hq : Bijective (Ideal.quotientMap ((Ideal.span (Set.range f)).map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map))
    {i : S ⊗[R] N →ₗ[R] P} (hr : ∀ z j, ∃ n : ℕ, f j ^ n • z ∈ LinearMap.range i)
    (hc : ∀ y, c (i y) = φ.lTensor S y) (x : P) :
    ∃ y z, (x - i y, z) ∈ glueingSubmodule f φ c := by
  have hx j : ∃ n : ℕ, f j ^ n • c x ∈ LinearMap.range (φ.lTensor S) := by
    obtain ⟨n, y, hy⟩ := hr x j
    exact ⟨n, y, by rw [← hc, hy, map_smul]⟩
  obtain ⟨z, y, hz', hz⟩ := exists_eq_one_tmul_add_lTensor hq φ hx
  exact ⟨y, z, (mem_glueingSubmodule_iff f φ c _ _).2
    ⟨by rw [map_sub, hc, hz, add_sub_cancel_right], hz'⟩⟩

end GlueingSubmodule

/-- Theorem `exists_shortExactSequence_lift_of_flat_baseChange`, with the extension in the universe
where the proof finds it: the pairs `(x, z)` in `E' × ∏ i, N_{fᵢ}` with equal images in
`S ⊗[R] ∏ i, N_{fᵢ}` and `z` torsion modulo `N`. -/
private theorem exists_shortExactSequence_lift
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    {t : ℕ} (f : Fin t → R)
    (hq : Bijective (Ideal.quotientMap ((Ideal.span (Set.range f)).map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map))
    (M : Type w) [AddCommGroup M] [Module R M]
    (N : Type x) [AddCommGroup N] [Module R N]
    (hM : ∀ (m : M) j, ∃ n : ℕ, f j ^ n • m = 0)
    (E' : Type y) [AddCommGroup E'] [Module R E'] [Module S E'] [IsScalarTower R S E']
    (i : TensorProduct R S N →ₗ[S] E')
    (p : E' →ₗ[S] TensorProduct R S M)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hexact : Function.Exact i p) :
    ∃ (E : Type (max u x y)) (_ : AddCommGroup E) (_ : Module R E)
      (a : N →ₗ[R] E) (b : E →ₗ[R] M) (c : E →ₗ[R] E'),
      Function.Injective a ∧ Function.Exact a b ∧ Function.Surjective b ∧
        c.comp a = (i.restrictScalars R).comp ((TensorProduct.mk R S N) 1) ∧
        ((TensorProduct.mk R S M) 1).comp b = (p.restrictScalars R).comp c := by
  let η : M ≃ₗ[R] S ⊗[R] M := .ofBijective (TensorProduct.mk R S M 1) (one_tmul_bijective hq hM)
  let φ : N →ₗ[R] ∀ j, LocalizedModule (Submonoid.powers (f j)) N :=
    LinearMap.pi fun j ↦ LocalizedModule.mkLinearMap (Submonoid.powers (f j)) N
  have hφ m (h : φ m = 0) j : ∃ n : ℕ, f j ^ n • m = 0 :=
    exists_pow_smul_eq_zero_of_isLocalizedModule (LocalizedModule.mkLinearMap _ N) (congrFun h j)
  have hr (z : E') j := exists_pow_smul_mem_range_of_exact i p hexact η.surjective (hM · j) z
  obtain ⟨c, hc⟩ := exists_extend_localization (i.restrictScalars R) hi hr
  let E := glueingSubmodule f φ c
  have hE (x : E') (z) := mem_glueingSubmodule_iff f φ c x z
  let a : N →ₗ[R] E := LinearMap.codRestrict E
    ((i.restrictScalars R ∘ₗ TensorProduct.mk R S N 1).prod φ)
    fun n ↦ (hE _ _).2 ⟨(hc _).trans (LinearMap.lTensor_tmul _ _ _ _), fun j ↦ ⟨0, n, by simp⟩⟩
  let b : E →ₗ[R] M := η.symm.toLinearMap ∘ₗ p.restrictScalars R ∘ₗ .fst R _ _ ∘ₗ E.subtype
  have ha : Injective a := (injective_iff_map_eq_zero a).2 fun n hn ↦
    eq_zero_of_one_tmul_eq_zero (S := S) hq (hφ n (congrArg (·.1.2) hn)) <|
      hi ((congrArg (·.1.1) hn).trans (map_zero i).symm)
  have hab : Exact a b := by
    refine fun ⟨⟨x, z⟩, hz⟩ ↦ (η.symm.map_eq_zero_iff.trans (hexact x)).trans
      ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ⟨1 ⊗ₜ n, congrArg (·.1.1) hn⟩⟩
    subst hy
    obtain ⟨n, hn, hy⟩ := exists_of_lTensor_eq_one_tmul hq φ hφ ((hE _ _).1 hz).2
      ((hc y).symm.trans ((hE _ _).1 hz).1)
    exact ⟨n, Subtype.ext (Prod.ext (congrArg i hy) hn)⟩
  have hb : Surjective b := fun m ↦ by
    obtain ⟨x, hx⟩ := hp (η m)
    obtain ⟨y, z, hyz⟩ := exists_mem_glueingSubmodule_of_forall_range φ hq hr hc x
    refine ⟨⟨(x - i y, z), hyz⟩, η.symm_apply_eq.2 (?_ : p (x - i y) = η m)⟩
    rw [map_sub, hx, hexact.apply_apply_eq_zero, sub_zero]
  exact ⟨E, inferInstance, inferInstance, a, b, .fst R _ _ ∘ₗ E.subtype, ha, hab, hb, rfl,
    LinearMap.ext fun z ↦ η.apply_symm_apply _⟩

/-- Let `R → S` be flat and an isomorphism modulo the finitely generated ideal `I`, and let `M` be
`I`-power torsion.  Every extension of `S ⊗[R] M` by `S ⊗[R] N` over `S` receives a map from an
extension of `M` by `N` over `R` that is the unit on `N` and on `M`. -/
@[stacks 05EG]
theorem exists_shortExactSequence_lift_of_flat_baseChange
    (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal R) (hI : I.FG) (hflat : Module.Flat R S)
    (hq : Function.Bijective
      (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map))
    (M : Type w) [AddCommGroup M] [Module R M]
    (N : Type x) [AddCommGroup N] [Module R N]
    (hM : Module.IsIPowerTorsion R M I)
    (E' : Type y) [AddCommGroup E'] [Module R E'] [Module S E'] [IsScalarTower R S E']
    (i : TensorProduct R S N →ₗ[S] E')
    (p : E' →ₗ[S] TensorProduct R S M)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hexact : Function.Exact i p) :
    ∃ (E : Type (max x (max w y))) (_ : AddCommGroup E) (_ : Module R E)
      (a : N →ₗ[R] E) (b : E →ₗ[R] M) (c : E →ₗ[R] E'),
      Function.Injective a ∧ Function.Exact a b ∧ Function.Surjective b ∧
        c.comp a = (i.restrictScalars R).comp ((TensorProduct.mk R S N) 1) ∧
        ((TensorProduct.mk R S M) 1).comp b = (p.restrictScalars R).comp c := by
  obtain ⟨t, f, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hI
  obtain ⟨E, _, _, a, b, c, ha, hab, hb, hca, hbc⟩ := exists_shortExactSequence_lift f hq M N
    (fun m ↦ (mem_primaryComponent_span_range_iff f).1
      (IPowerTorsion.mem_primaryComponent_of_isIPowerTorsion _ hM m)) E' i p hi hp hexact
  have := small_of_exact.{max x (max w y)} a b hab hb
  let e : Shrink.{max x (max w y)} E ≃ₗ[R] E := Shrink.linearEquiv R E
  refine ⟨Shrink.{max x (max w y)} E, inferInstance, inferInstance, e.symm.toLinearMap ∘ₗ a,
    b ∘ₗ e.toLinearMap, c ∘ₗ e.toLinearMap, e.symm.injective.comp ha, fun z ↦ ?_,
    hb.comp e.surjective, ?_, ?_⟩
  · exact (hab (e z)).trans (exists_congr fun n ↦ e.symm_apply_eq.symm)
  · rw [← hca]
    ext n
    simp
  · rw [← LinearMap.comp_assoc, hbc, LinearMap.comp_assoc]

end FormalGlueing
