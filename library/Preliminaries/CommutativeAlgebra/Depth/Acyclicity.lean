/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Depth/Acyclicity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Depth.ShortExact

/-!
# The acyclicity lemma

## Main results

* `Module.one_le_depth_homology_of_forall_le_depth_of_isGreatest_not_exactAt`: let `R` be a
  Noetherian local ring and let `0 → M_e → ⋯ → M_0` be a complex of finite `R`-modules with
  `depth(M_i) ≥ i`. If `i > 0` is the largest index at which it is not exact, the homology at `M_i`
  has depth at least `1`.

## Implementation notes

The complex is a `ChainComplex (ModuleCat R) ℕ` that vanishes above degree `e`. Exactness at `0` is
surjectivity of `M_1 → M_0`, which the condition `i > 0` leaves free.

## References

* [Stacks Project, Tag 00N0](https://stacks.math.columbia.edu/tag/00N0)
-/

@[expose] public section

universe v' u' v u

namespace DCAG.Depth.AcyclicityLemma

open CategoryTheory Limits IsLocalRing

/-- In `ℕ∞`, which has no additive cancellation, `a + 1 ≤ b` still implies `a ≤ b - 1`. -/
private theorem le_sub_one_of_add_one_le {a b : ℕ∞} (h : a + 1 ≤ b) : a ≤ b - 1 := by
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp [ENat.top_sub_one]
  · lift b to ℕ using hb
    have ha : a ≠ ⊤ := by rintro rfl; simp at h
    lift a to ℕ using ha
    have h' : a + 1 ≤ b := by exact_mod_cast h
    calc (a : ℕ∞) = ((a : ℕ) : ℕ∞) := rfl
      _ ≤ ((b - 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.le_sub_one_of_lt (by lia)
      _ = (b : ℕ∞) - 1 := by rw [ENat.natCast_sub]; norm_num

section Depth

variable {R : Type*} [CommRing R] (I : Ideal R)
variable [IsNoetherianRing R] {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- The depth of `M/p` is at least `min (depth M) (depth p - 1)`. -/
private theorem min_depth_le_depth_quotient (p : Submodule R M) :
    min (Module.depth R I M) (Module.depth R I p - 1) ≤ Module.depth R I (M ⧸ p) :=
  (Module.min_depth_le_depth_of_exact I (LinearMap.exact_subtype_mkQ p) p.injective_subtype
    p.mkQ_surjective).2.1

/-- The depth of `p` is at least `min (depth M) (depth (M/p) + 1)`. -/
private theorem min_depth_le_depth_submodule (p : Submodule R M) :
    min (Module.depth R I M) (Module.depth R I (M ⧸ p) + 1) ≤ Module.depth R I p :=
  (Module.min_depth_le_depth_of_exact I (LinearMap.exact_subtype_mkQ p) p.injective_subtype
    p.mkQ_surjective).2.2

/-- If `depth M ≥ k` and `depth (Ker f) ≥ k + 1`, then `depth (Im f) ≥ k`. -/
private theorem le_depth_range {N : Type*} [AddCommGroup N] [Module R N] {k : ℕ∞}
    (f : M →ₗ[R] N) (hM : k ≤ Module.depth R I M)
    (hK : k + 1 ≤ Module.depth R I (LinearMap.ker f)) :
    k ≤ Module.depth R I (LinearMap.range f) :=
  le_trans (le_min hM (le_sub_one_of_add_one_le hK))
    (Module.min_depth_le_depth_of_exact I (f := (LinearMap.ker f).subtype) (g := f.rangeRestrict)
      (LinearMap.exact_iff.2 (by rw [LinearMap.ker_rangeRestrict, Submodule.range_subtype]))
      (LinearMap.ker f).injective_subtype f.surjective_rangeRestrict).2.1

/-- A submodule of a module of positive depth has positive depth. -/
private theorem one_le_depth_submodule (p : Submodule R M)
    (h : 1 ≤ Module.depth R I M) : 1 ≤ Module.depth R I p :=
  le_trans (le_min h le_add_self) (min_depth_le_depth_submodule I p)

end Depth

/-- In a complex `M_•` of modules the image of `M_{n+2}` lies in the kernel of `M_{n+1} → M_n`. -/
theorem _root_.ChainComplex.hom_d_mem_ker {R : Type u} [Ring R]
    (C : ChainComplex (ModuleCat.{v} R) ℕ) (n : ℕ) (x : C.X (n + 2)) :
    (C.d (n + 2) (n + 1)).hom x ∈ LinearMap.ker (C.d (n + 1) n).hom :=
  DFunLike.congr_fun (ModuleCat.hom_ext_iff.1 (C.d_comp_d (n + 2) (n + 1) n)) x

/-- The homology of a complex `M_•` of modules in degree `n + 1` is the quotient of the kernel of
`M_{n+1} → M_n` by the image of `M_{n+2}`. -/
noncomputable def _root_.ChainComplex.homologySuccLinearEquiv {R : Type u} [Ring R]
    (C : ChainComplex (ModuleCat.{v} R) ℕ) (n : ℕ) :
    C.homology (n + 1) ≃ₗ[R] LinearMap.ker (C.d (n + 1) n).hom ⧸ LinearMap.range
      ((C.d (n + 2) (n + 1)).hom.codRestrict (LinearMap.ker (C.d (n + 1) n).hom)
        (C.hom_d_mem_ker n)) :=
  ((C.homologyIsoSc' (n + 2) (n + 1) n (by simp) (by simp)).trans
    (C.sc' (n + 2) (n + 1) n).moduleCatHomologyIso).toLinearEquiv

open CategoryTheory Limits in
/-- Let `M_•` be a complex of finite modules with `depth(M_j) ≥ j` for all `j`, zero in degrees
above `e` and exact in degrees above `i`. Then `ker(M_{m+1} → M_m)` has depth at least `m + 2` for
`m ≥ i`. -/
private theorem add_two_le_depth_ker {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    (C : ChainComplex (ModuleCat.{v} R) ℕ) [∀ j, Module.Finite R (C.X j)] {e i : ℕ}
    (hC : ∀ j, e < j → Subsingleton (C.X j)) (hX : ∀ j : ℕ, (j : ℕ∞) ≤ Module.depth R I (C.X j))
    (hex : ∀ j, i < j → C.ExactAt j) (k : ℕ) :
    ∀ m, e ≤ m + k → i ≤ m →
      (m : ℕ∞) + 2 ≤ Module.depth R I (LinearMap.ker (C.d (m + 1) m).hom) := by
  have base (m : ℕ) (hm : e ≤ m) :
      (m : ℕ∞) + 2 ≤ Module.depth R I (LinearMap.ker (C.d (m + 1) m).hom) := by
    have := hC (m + 1) (by lia)
    simp [Module.depth_eq_top_of_subsingleton]
  induction k with
  | zero => exact fun m hm _ ↦ base m hm
  | succ k ih =>
    intro m hm hmi
    rcases le_or_gt e m with h | -
    · exact base m h
    · have h := hex (m + 1) (by lia)
      rw [C.exactAt_iff' (m + 2) (m + 1) m (by simp) (by simp)] at h
      have h' : LinearMap.range (C.d (m + 2) (m + 1)).hom = LinearMap.ker (C.d (m + 1) m).hom :=
        h.moduleCat_range_eq_ker
      rw [← h']
      exact le_depth_range I _ (le_trans (le_of_eq (by push_cast; ring)) (hX (m + 2)))
        (le_trans (le_of_eq (by push_cast; ring)) (ih (m + 1) (by lia) (by lia)))

open CategoryTheory Limits in
private theorem _root_.Module.one_le_depth_homology_of_forall_le_depth_of_isGreatest_not_exactAt_aux
    {R : Type u} [CommRing R] [IsNoetherianRing R] {C : ChainComplex (ModuleCat.{v} R) ℕ}
    [∀ (j : ℕ), Module.Finite R ↑(C.X j)] {𝔪 : Ideal R}
    (hX : ∀ j : ℕ, (j : ℕ∞) ≤ Module.depth R 𝔪 (C.X j)) {n : ℕ}
    (hZ : ∀ (m : ℕ), n + 1 ≤ m → ↑m + 2 ≤ Module.depth R 𝔪 ↥(ModuleCat.Hom.hom (C.d (m + 1) m)).ker)
    {f : ↑(C.X (n + 2)) →ₗ[R] ↥(ModuleCat.Hom.hom (C.d (n + 1) n)).ker} (hf : f =
      LinearMap.codRestrict (ModuleCat.Hom.hom (C.d (n + 1) n)).ker
        (ModuleCat.Hom.hom (C.d (n + 2) (n + 1))) (ChainComplex.hom_d_mem_ker C n)) :
    2 ≤ Module.depth R 𝔪 (LinearMap.range f) := by
  have h3 : (3 : ℕ∞) ≤ Module.depth R 𝔪 (LinearMap.ker f) := by
    rw [hf, LinearMap.ker_codRestrict]
    refine le_trans ?_ (hZ (n + 1) (by lia))
    exact_mod_cast (show (3 : ℕ) ≤ n + 1 + 2 by lia)
  exact le_depth_range 𝔪 f
    (le_trans (by exact_mod_cast (show (2 : ℕ) ≤ n + 2 by lia)) (hX (n + 2)))
    (le_trans (by norm_num) h3)

open CategoryTheory Limits in
/-- **Stacks 00N0** (acyclicity lemma). Let `R` be a Noetherian local ring and let
`0 → M_e → M_{e-1} → ⋯ → M_0` be a complex of finite `R`-modules with `depth(M_i) ≥ i`. If `i > 0`
is the largest index at which the complex is not exact, then its homology at `M_i` has depth at
least `1`. -/
@[stacks 00N0]
theorem _root_.Module.one_le_depth_homology_of_forall_le_depth_of_isGreatest_not_exactAt
    {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (C : ChainComplex (ModuleCat.{v} R) ℕ) [∀ j, Module.Finite R (C.X j)] (e : ℕ)
    (hC : ∀ j, e < j → IsZero (C.X j))
    (hdepth : ∀ j ≤ e, (j : ℕ∞) ≤ Module.depth R (IsLocalRing.maximalIdeal R) (C.X j))
    {i : ℕ} (hi : IsGreatest {j : ℕ | ¬ C.ExactAt j} i) (hi0 : 0 < i) :
    1 ≤ Module.depth R (IsLocalRing.maximalIdeal R) (C.homology i) := by
  set 𝔪 := IsLocalRing.maximalIdeal R
  have hzero (j : ℕ) (hj : e < j) : Subsingleton (C.X j) :=
    ModuleCat.isZero_iff_subsingleton.1 (hC j hj)
  have hX : ∀ j : ℕ, (j : ℕ∞) ≤ Module.depth R 𝔪 (C.X j) := by
    intro j
    rcases le_or_gt j e with h | h
    · exact hdepth j h
    · have := hzero j h
      simp [Module.depth_eq_top_of_subsingleton]
  have hex : ∀ j : ℕ, i < j → C.ExactAt j := by
    intro j hj
    by_contra h
    exact absurd (hi.2 h) (by lia)
  have hZ (m : ℕ) (hm : i ≤ m) := add_two_le_depth_ker 𝔪 C hzero hX hex e m (by lia) hm
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by lia⟩
  set f : C.X (n + 2) →ₗ[R] LinearMap.ker (C.d (n + 1) n).hom :=
    (C.d (n + 2) (n + 1)).hom.codRestrict (LinearMap.ker (C.d (n + 1) n).hom)
      (C.hom_d_mem_ker n) with hf
  have hB : 2 ≤ Module.depth R 𝔪 (LinearMap.range f) :=
    _root_.Module.one_le_depth_homology_of_forall_le_depth_of_isGreatest_not_exactAt_aux
      hX hZ hf
  have hZi : 1 ≤ Module.depth R 𝔪 (LinearMap.ker (C.d (n + 1) n).hom) :=
    one_le_depth_submodule 𝔪 _
      (le_trans (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by lia)) (hX (n + 1)))
  rw [Module.depth_eq_depth_of_linearEquiv 𝔪 (C.homologySuccLinearEquiv n)]
  exact le_trans (le_min hZi (le_sub_one_of_add_one_le (le_trans (by norm_num) hB)))
    (min_depth_le_depth_quotient 𝔪 (LinearMap.range f))

end DCAG.Depth.AcyclicityLemma
