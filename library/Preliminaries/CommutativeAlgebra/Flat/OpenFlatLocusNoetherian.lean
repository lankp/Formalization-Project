/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/OpenFlatLocusNoetherian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.FiberExactLocus
public import Preliminaries.CommutativeAlgebra.Flat.SyzygyFreeLocus
public import Preliminaries.DerivedCategories.Resolution.Syzygies

/-!
# Openness of the flat locus over a polynomial ring

Let `R` be a Noetherian ring, `P = R[x_1, …, x_n]` and `M` a `P`-module of finite presentation.

## Main definitions

* `LinearMap.clampFin`, `LinearMap.clampFinEquiv`: the map `S^a → S^b` on the common coordinates.
* `FreeComplexTruncation.truncD`: the maps of the complex `0 → P^r → F_m → ⋯ → F_0` that a finite
  free resolution of `M` and a map from `P^r` to its syzygy define.

## Main results

In the namespace `DCAG.Flatness.OpenFlatLocus`:

* `exists_away_flat_of_flat_atPrime_mvPolynomial_of_isNoetherianRing`: if `M_𝔮` is flat over `R`,
  then `M_g` is flat over `R` for some `g ∉ 𝔮`.
* `isOpen_setOf_flat_localizedModule_atPrime_mvPolynomial`: the set of primes `𝔮` with `M_𝔮` flat
  over `R` is open.

## Implementation notes

The terms of the truncated complex are the modules `Fin (truncRank i) → P`, so that the cases are
made in the rank and not in the type. The complex is cut at `m = n + 1`, which makes `F_1 → F_0` a
map of it for all `n`.

## References

* [StacksProject 00MH](https://stacks.math.columbia.edu/tag/00MH)
* [StacksProject 00MI](https://stacks.math.columbia.edu/tag/00MI)
* [StacksProject 00RB](https://stacks.math.columbia.edu/tag/00RB)
* [StacksProject 00RC](https://stacks.math.columbia.edu/tag/00RC)

## Tags

flat locus, openness of flatness, free resolution, syzygy, truncated complex, polynomial ring,
fibre, local criterion for flatness
-/

@[expose] public section

open TensorProduct

universe u v

namespace LinearMap
open DCAG.RegularSequence.FibrewiseLocus

/-! ### Reindexing standard free modules -/

/-- The map `(Fin a → S) → (Fin b → S)` that keeps the common coordinates and is zero in the
others. -/
def clampFin (S : Type*) [CommRing S] (a b : ℕ) : (Fin a → S) →ₗ[S] (Fin b → S) where
  toFun w x := if h : (x : ℕ) < a then w ⟨x, h⟩ else 0
  map_add' v w := by funext x; by_cases h : (x : ℕ) < a <;> simp [h]
  map_smul' t w := by funext x; by_cases h : (x : ℕ) < a <;> simp [h]

/-- `LinearMap.clampFin` sends `w` to the function which is `w x` at indices `x < a` and `0`
elsewhere. -/
theorem clampFin_apply {S : Type*} [CommRing S] {a b : ℕ} (w : Fin a → S) (x : Fin b) :
    clampFin S a b w x = if h : (x : ℕ) < a then w ⟨x, h⟩ else 0 := rfl

/-- `LinearMap.clampFin` between two equal ranks is the identity. -/
@[simp] theorem clampFin_self (S : Type*) [CommRing S] (a : ℕ) :
    clampFin S a a = LinearMap.id :=
  LinearMap.ext fun w ↦ funext fun x ↦ by simp [clampFin_apply, x.isLt]

/-- For `a = b`, `LinearMap.clampFin S b a` is a left inverse of `LinearMap.clampFin S a b`. -/
theorem clampFin_clampFin {S : Type*} [CommRing S] {a b : ℕ} (h : a = b) (w : Fin a → S) :
    clampFin S b a (clampFin S a b w) = w := by subst h; simp

/-- `LinearMap.clampFin` as an isomorphism, for two ranks that agree. -/
def clampFinEquiv (S : Type*) [CommRing S] {a b : ℕ} (h : a = b) :
    (Fin a → S) ≃ₗ[S] (Fin b → S) :=
  LinearEquiv.ofLinearMap (clampFin S a b) (clampFin S b a) (by subst h; simp) (by subst h; simp)

/-- `LinearMap.clampFinEquiv` acts as `LinearMap.clampFin`. -/
@[simp] theorem clampFinEquiv_apply {S : Type*} [CommRing S] {a b : ℕ} (h : a = b)
    (w : Fin a → S) : clampFinEquiv S h w = clampFin S a b w := rfl

/-- The inverse of `LinearMap.clampFinEquiv` acts as `LinearMap.clampFin` in the other
direction. -/
@[simp] theorem clampFinEquiv_symm_apply {S : Type*} [CommRing S] {a b : ℕ} (h : a = b)
    (w : Fin b → S) : (clampFinEquiv S h).symm w = clampFin S b a w := rfl

/-- The underlying linear map of `LinearMap.clampFinEquiv` is `LinearMap.clampFin`. -/
@[simp] theorem coe_clampFinEquiv {S : Type*} [CommRing S] {a b : ℕ} (h : a = b) :
    (clampFinEquiv S h : (Fin a → S) →ₗ[S] (Fin b → S)) = clampFin S a b := rfl

/-- The underlying linear map of the inverse of `LinearMap.clampFinEquiv` is
`LinearMap.clampFin` in the other direction. -/
@[simp] theorem coe_clampFinEquiv_symm {S : Type*} [CommRing S] {a b : ℕ} (h : a = b) :
    ((clampFinEquiv S h).symm : (Fin b → S) →ₗ[S] (Fin a → S)) = clampFin S b a := rfl

/-- A commuting square of `S`-modules whose verticals are isomorphisms stays commuting after base
change to an `S`-algebra `T`. -/
theorem baseChange_comp_coe_baseChange {S : Type*} [CommRing S] {X X' Y Y' : Type*}
    [AddCommGroup X] [Module S X] [AddCommGroup X'] [Module S X'] [AddCommGroup Y] [Module S Y]
    [AddCommGroup Y'] [Module S Y'] (T : Type*) [CommRing T] [Algebra S T] {u : X →ₗ[S] Y}
    {v : X' →ₗ[S] Y'} {e₁ : X' ≃ₗ[S] X} {e₂ : Y' ≃ₗ[S] Y} (h : u ∘ₗ ↑e₁ = ↑e₂ ∘ₗ v) :
    LinearMap.baseChange T u ∘ₗ ↑(e₁.baseChange S T X' X) =
      ↑(e₂.baseChange S T Y' Y) ∘ₗ LinearMap.baseChange T v := by
  rw [DCAG.Flatness.FibreExactnessLocus.coe_baseChange_linearEquiv,
      DCAG.Flatness.FibreExactnessLocus.coe_baseChange_linearEquiv,
    ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, h]

end LinearMap

namespace FreeComplexTruncation
open DCAG.RegularSequence.FibrewiseLocus

/-! ### The truncated complex `0 → S^r → F_m → ⋯ → F_0` in coordinates -/

variable {S : Type u} [CommRing S] {F : ℕ → Type u} [∀ i, AddCommGroup (F i)]
  [∀ i, Module S (F i)] (c : ℕ → ℕ) (E : ∀ i, F i ≃ₗ[S] (Fin (c i) → S))
  (dd : ∀ i, F (i + 1) →ₗ[S] F i) (m r : ℕ) (psi : (Fin r → S) →ₗ[S] F m)

/-- The ranks of the truncated complex `0 → S^r → F_m → ⋯ → F_0`: `c i` for `i ≤ m`, then `r`, then
`0`. -/
def truncRank (i : ℕ) : ℕ := if i ≤ m then c i else if i = m + 1 then r else 0

/-- For `i ≤ m`, `truncRank c m r i` is `c i`. -/
theorem truncRank_of_le {i : ℕ} (h : i ≤ m) : truncRank c m r i = c i := by
  rw [truncRank, ite_eq_left_of_eq_true _ _ (eq_true h)]

/-- `truncRank c m r (m + 1)` is `r`. -/
theorem truncRank_succ : truncRank c m r (m + 1) = r := by
  rw [truncRank, ite_eq_right_of_eq_false _ _ (eq_false (by lia)),
    ite_eq_left_of_eq_true _ _ (eq_true rfl)]

/-- The differentials of the truncated complex, in coordinates: the `i`-th differential of the
resolution read in the chosen bases for `i < m`, the map `psi` at `i = m`, and `0` above. The
`LinearMap.clampFin`s absorb the fact that `truncRank i` is only propositionally `c i`. -/
noncomputable def truncD (i : ℕ) :
    (Fin (truncRank c m r (i + 1)) → S) →ₗ[S] (Fin (truncRank c m r i) → S) :=
  if i < m then
    LinearMap.clampFin S (c i) (truncRank c m r i) ∘ₗ
      ((E i).toLinearMap ∘ₗ dd i ∘ₗ (E (i + 1)).symm.toLinearMap) ∘ₗ
      LinearMap.clampFin S (truncRank c m r (i + 1)) (c (i + 1))
  else if i = m then
    LinearMap.clampFin S (c m) (truncRank c m r i) ∘ₗ ((E m).toLinearMap ∘ₗ psi) ∘ₗ
      LinearMap.clampFin S (truncRank c m r (i + 1)) r
  else 0

/-- For `i < m`, `truncD` is the `i`-th differential of the resolution read in the chosen bases. -/
theorem truncD_of_lt {i : ℕ} (h : i < m) :
    truncD c E dd m r psi i =
      LinearMap.clampFin S (c i) (truncRank c m r i) ∘ₗ
        ((E i).toLinearMap ∘ₗ dd i ∘ₗ (E (i + 1)).symm.toLinearMap) ∘ₗ
        LinearMap.clampFin S (truncRank c m r (i + 1)) (c (i + 1)) := by
  rw [truncD, ite_eq_left_of_eq_true _ _ (eq_true h)]

/-- At `i = m`, `truncD` is the map `psi` read in the chosen basis of `F m`. -/
theorem truncD_top :
    truncD c E dd m r psi m =
      LinearMap.clampFin S (c m) (truncRank c m r m) ∘ₗ ((E m).toLinearMap ∘ₗ psi) ∘ₗ
        LinearMap.clampFin S (truncRank c m r (m + 1)) r := by
  rw [truncD, ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl m)),
    ite_eq_left_of_eq_true _ _ (eq_true rfl)]

/-- The identification `F i ≅ S^{truncRank i}` for `i ≤ m`. -/
noncomputable def truncEquiv {i : ℕ} (h : i ≤ m) : F i ≃ₗ[S] (Fin (truncRank c m r i) → S) :=
  (E i).trans (LinearMap.clampFinEquiv S (truncRank_of_le c m r h).symm)

/-- `truncEquiv` applies the chosen basis `E i` and then reindexes by `LinearMap.clampFin`. -/
theorem truncEquiv_apply {i : ℕ} (h : i ≤ m) (x : F i) :
    truncEquiv c E m r h x = LinearMap.clampFin S (c i) (truncRank c m r i) (E i x) := rfl

/-- The ladder square identifying the `i`-th differential of the truncated complex with the `i`-th
differential of the resolution, for `i < m`. -/
theorem truncD_comp_truncEquiv {i : ℕ} (h : i < m) :
    truncD c E dd m r psi i ∘ₗ ↑(truncEquiv c E m r (Nat.succ_le_of_lt h)) =
      ↑(truncEquiv c E m r h.le) ∘ₗ dd i := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    truncD_of_lt c E dd m r psi h, truncEquiv_apply, truncEquiv_apply]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [LinearMap.clampFin_clampFin (truncRank_of_le c m r (Nat.succ_le_of_lt h)).symm,
    LinearEquiv.symm_apply_apply]

/-- The ladder square identifying the top differential of the truncated complex with `psi`. -/
theorem truncD_comp_clampFinEquiv :
    truncD c E dd m r psi m ∘ₗ ↑(LinearMap.clampFinEquiv S (truncRank_succ c m r).symm) =
      ↑(truncEquiv c E m r le_rfl) ∘ₗ psi := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    truncD_top c E dd m r psi, truncEquiv_apply]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.clampFinEquiv_apply]
  rw [LinearMap.clampFin_clampFin (truncRank_succ c m r).symm]

/-- The truncated complex is a complex, below the top. -/
theorem truncD_comp_truncD_of_succ_lt (hd : ∀ i, dd i ∘ₗ dd (i + 1) = 0) {k : ℕ}
    (hk : k + 1 < m) :
    truncD c E dd m r psi k ∘ₗ truncD c E dd m r psi (k + 1) = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := (truncEquiv c E m r (Nat.succ_le_of_lt hk)).surjective x
  have h2 := LinearMap.congr_fun (truncD_comp_truncEquiv c E dd m r psi hk) y
  have h1 := LinearMap.congr_fun
    (truncD_comp_truncEquiv c E dd m r psi (by lia : k < m)) (dd (k + 1) y)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at h1 h2 ⊢
  rw [h2, h1, ← LinearMap.comp_apply, hd k]
  simp

/-- The truncated complex is a complex at the top, where it is that `psi` lands in the kernel of the
differential below it. The length is spelled `k + 1` so that the hypothesis on `psi` typechecks. -/
theorem truncD_comp_truncD_top {k r : ℕ} (psi : (Fin r → S) →ₗ[S] F (k + 1))
    (hpsi : dd k ∘ₗ psi = 0) :
    truncD c E dd (k + 1) r psi k ∘ₗ truncD c E dd (k + 1) r psi (k + 1) = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ :=
    (LinearMap.clampFinEquiv S (truncRank_succ c (k + 1) r).symm).surjective x
  have h1 := LinearMap.congr_fun (truncD_comp_clampFinEquiv c E dd (k + 1) r psi) y
  have h2 := LinearMap.congr_fun
    (truncD_comp_truncEquiv c E dd (k + 1) r psi (Nat.lt_succ_self k)) (psi y)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at h1 h2 ⊢
  rw [h1, h2, ← LinearMap.comp_apply, hpsi]
  simp

end FreeComplexTruncation

namespace DCAG.Flatness.OpenFlatLocus
open DCAG.RegularSequence.FibrewiseLocus

open DCAG.Flatness.FibreExactnessLocus FreeComplexTruncation

/-! ### Composite base changes -/

section TwoStep

variable {S : Type*} [CommRing S] {X Y Z : Type*} [AddCommGroup X] [Module S X]
  [AddCommGroup Y] [Module S Y] [AddCommGroup Z] [Module S Z]
  (A : Type*) [CommRing A] [Algebra S A] (T : Type*) [CommRing T] [Algebra S T] [Algebra A T]
  [IsScalarTower S A T]

/-- Injectivity after base change to `T` may be read in two steps, through an intermediate
`S`-algebra `A`. -/
theorem injective_baseChange_iff_baseChange (f : X →ₗ[S] Y) :
    Function.Injective (LinearMap.baseChange T f) ↔
      Function.Injective (LinearMap.baseChange T (LinearMap.baseChange A f)) :=
  injective_iff_of_ladder_linearEquiv (baseChange_comp_cancelBaseChange A T f)

/-- Exactness after base change to `T` may be read in two steps, through an intermediate
`S`-algebra `A`. -/
theorem exact_baseChange_iff_baseChange (f : X →ₗ[S] Y) (g : Y →ₗ[S] Z) :
    Function.Exact (LinearMap.baseChange T f) (LinearMap.baseChange T g) ↔
      Function.Exact (LinearMap.baseChange T (LinearMap.baseChange A f))
        (LinearMap.baseChange T (LinearMap.baseChange A g)) :=
  Function.Exact.iff_of_ladder_linearEquiv (baseChange_comp_cancelBaseChange A T f)
    (baseChange_comp_cancelBaseChange A T g)

end TwoStep

/-! ### Splicing a family of short exact sequences -/

/-- If `0 → K (i+1) →[f i] F i →[g i] K i → 0` is short exact for every `i`, then the spliced
complex `⋯ → F (i+1) →[f i ∘ g (i+1)] F i → ⋯` is exact. -/
theorem exact_comp_comp_of_forall_shortExact {B : Type*} [CommRing B] {K F : ℕ → Type*}
    [∀ i, AddCommGroup (K i)] [∀ i, Module B (K i)] [∀ i, AddCommGroup (F i)]
    [∀ i, Module B (F i)] (f : ∀ i, K (i + 1) →ₗ[B] F i) (g : ∀ i, F i →ₗ[B] K i)
    (hf : ∀ i, Function.Injective (f i)) (hfg : ∀ i, Function.Exact (f i) (g i))
    (hg : ∀ i, Function.Surjective (g i)) (i : ℕ) :
    Function.Exact (f (i + 1) ∘ₗ g (i + 2)) (f i ∘ₗ g (i + 1)) := by
  rw [LinearMap.exact_iff, LinearMap.ker_comp, LinearMap.range_comp,
    LinearMap.ker_eq_bot.mpr (hf i), Submodule.comap_bot,
    LinearMap.range_eq_top.mpr (hg (i + 2)), Submodule.map_top,
    ← LinearMap.exact_iff.mp (hfg (i + 1))]

/-! ### The fibre-exactness condition of the truncated complex -/

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- The fibre complex of the truncated complex `0 → S^r → F_m → ⋯ → F_0` is exact at `𝔮`:
the top differential becomes injective and the complex becomes exact at `F̄_m, …, F̄_1` after
`(S_𝔮/𝔭S_𝔮) ⊗_S -`. -/
def TruncFibreExact {F : ℕ → Type u} [∀ i, AddCommGroup (F i)] [∀ i, Module S (F i)] (c : ℕ → ℕ)
    (E : ∀ i, F i ≃ₗ[S] (Fin (c i) → S)) (dd : ∀ i, F (i + 1) →ₗ[S] F i) (m r : ℕ)
    (psi : (Fin r → S) →ₗ[S] F m) (q : Ideal S) [q.IsPrime] : Prop :=
  Function.Injective
      (LinearMap.baseChange (fiberLocalRing R q) (truncD c E dd m r psi m)) ∧
    ∀ k < m, Function.Exact
      (LinearMap.baseChange (fiberLocalRing R q) (truncD c E dd m r psi (k + 1)))
      (LinearMap.baseChange (fiberLocalRing R q) (truncD c E dd m r psi k))

/-! ### Openness of the fibre-exact locus of the truncated complex -/

/-- If the fibre complex of `0 → S^r → F_m → ⋯ → F_0` is exact at `𝔮`, it is exact at every prime of
a basic open neighbourhood of `𝔮`. -/
theorem exists_basicOpen_truncFibreExact [IsNoetherianRing R] [Algebra.FiniteType R S]
    [Module.Flat R S] (d : ℕ)
    (hfib : ∀ (p : Ideal R) [p.IsPrime], Nontrivial (p.Fiber S) →
      (∀ (Q : Ideal (p.Fiber S)) [Q.IsPrime],
          Module.IsMaximalCohenMacaulay (Localization.AtPrime Q) (Localization.AtPrime Q)) ∧
        TopologicalSpace.Equidimensional (PrimeSpectrum (p.Fiber S)) ∧
        ringKrullDim (p.Fiber S) = (d : WithBot ℕ∞))
    {F : ℕ → Type u} [∀ i, AddCommGroup (F i)] [∀ i, Module S (F i)] (c : ℕ → ℕ)
    (E : ∀ i, F i ≃ₗ[S] (Fin (c i) → S)) (dd : ∀ i, F (i + 1) →ₗ[S] F i) (m r : ℕ)
    (psi : (Fin r → S) →ₗ[S] F m)
    (hcomp : ∀ k < m, truncD c E dd m r psi k ∘ₗ truncD c E dd m r psi (k + 1) = 0)
    (q : Ideal S) [hqp : q.IsPrime] (hq : TruncFibreExact (R := R) c E dd m r psi q) :
    ∃ g ∉ q, ∀ q' : PrimeSpectrum S, q' ∈ PrimeSpectrum.basicOpen g →
      TruncFibreExact (R := R) c E dd m r psi q'.asIdeal := by
  have hopen :=
    Algebra.isOpen_setOf_exact_baseChange_fiber_of_isMaximalCohenMacaulay
      (R := R) (S := S) d hfib m (fun i ↦ Fin (truncRank c m r i) → S)
      (truncD c E dd m r psi) hcomp
  obtain ⟨g, hgq, hg⟩ :=
    exists_basicOpen_subset_of_isOpen hopen (q := (⟨q, hqp⟩ : PrimeSpectrum S)) hq
  exact ⟨g, hgq, fun q' hq' ↦ hg hq'⟩

/-! ### The fibre complex of the truncated resolution is exact at a point of flatness -/

section AtPrime

variable {F K : ℕ → Type u} [∀ i, AddCommGroup (F i)] [∀ i, Module S (F i)]
  [∀ i, AddCommGroup (K i)] [∀ i, Module S (K i)]

/-- The range of a composite with a surjection is the range of the outer map. -/
theorem range_comp_of_surjective {B X Y Z : Type*} [CommRing B] [AddCommGroup X] [Module B X]
    [AddCommGroup Y] [Module B Y] [AddCommGroup Z] [Module B Z] (u : Y →ₗ[B] Z) {v : X →ₗ[B] Y}
    (hv : Function.Surjective v) : LinearMap.range (u ∘ₗ v) = LinearMap.range u := by
  rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hv, Submodule.map_top]

variable (c : ℕ → ℕ) (E : ∀ i, F i ≃ₗ[S] (Fin (c i) → S)) (incl : ∀ i, K (i + 1) →ₗ[S] F i)
  (proj : ∀ i, F i →ₗ[S] K i)

/-- If `0 → K' → F' → K'' → 0` is exact and `K''_𝔮` is flat over `R`, then the sequence stays exact
at the fibre `S_𝔮 ⧸ 𝔭S_𝔮`. -/
private theorem exact_fiber_of_flat {K' F' K'' : Type u} [AddCommGroup K'] [Module S K']
    [AddCommGroup F'] [Module S F'] [AddCommGroup K''] [Module S K''] {i : K' →ₗ[S] F'}
    {p : F' →ₗ[S] K''} (hi : Function.Injective i) (hip : Function.Exact i p)
    (hp : Function.Surjective p) (q : Ideal S) [q.IsPrime]
    [Module.Flat R (Localization.AtPrime q ⊗[S] K'')] :
    Function.Injective ((i.baseChange (Localization.AtPrime q)).baseChange (fiberLocalRing R q)) ∧
      Function.Exact ((i.baseChange (Localization.AtPrime q)).baseChange (fiberLocalRing R q))
        ((p.baseChange (Localization.AtPrime q)).baseChange (fiberLocalRing R q)) := by
  have hi' : Function.Injective (i.baseChange (Localization.AtPrime q)) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hi
  have hip' : Function.Exact (i.baseChange (Localization.AtPrime q))
    (p.baseChange (Localization.AtPrime q)) := Module.Flat.lTensor_exact _ hip
  have hp' := LinearMap.baseChange_surjective (Localization.AtPrime q) hp
  exact ⟨LinearMap.injective_baseChange_quotient_of_exact_of_flat _ hi' hip' hp',
    lTensor_exact _ hip' hp'⟩

/-- At the fibre, the truncated complex is exact below the top if and only if the complex with the
terms `F i` is. -/
private theorem exact_fiber_truncD_iff (d : ∀ i, F (i + 1) →ₗ[S] F i) {m r : ℕ}
    (t : (Fin r → S) →ₗ[S] F m) (q : Ideal S) [q.IsPrime] {k : ℕ} (hk : k + 1 < m) :
    Function.Exact ((truncD c E d m r t (k + 1)).baseChange (fiberLocalRing R q))
        ((truncD c E d m r t k).baseChange (fiberLocalRing R q)) ↔
      Function.Exact (((d (k + 1)).baseChange (Localization.AtPrime q)).baseChange
        (fiberLocalRing R q)) (((d k).baseChange (Localization.AtPrime q)).baseChange
          (fiberLocalRing R q)) := by
  rw [Function.Exact.iff_of_ladder_linearEquiv
      (LinearMap.baseChange_comp_coe_baseChange (fiberLocalRing R q)
        (truncD_comp_truncEquiv c E d m r t hk))
      (LinearMap.baseChange_comp_coe_baseChange (fiberLocalRing R q)
        (truncD_comp_truncEquiv c E d m r t (Nat.lt_of_succ_lt hk))),
    exact_baseChange_iff_baseChange (Localization.AtPrime q) (fiberLocalRing R q)]

/-- At the fibre, the truncated complex is exact at its last but one term if and only if
`S^r → F (k+1) → F k` is. -/
private theorem exact_fiber_truncD_top_iff (d : ∀ i, F (i + 1) →ₗ[S] F i) {k r : ℕ}
    (t : (Fin r → S) →ₗ[S] F (k + 1)) (q : Ideal S) [q.IsPrime] :
    Function.Exact ((truncD c E d (k + 1) r t (k + 1)).baseChange (fiberLocalRing R q))
        ((truncD c E d (k + 1) r t k).baseChange (fiberLocalRing R q)) ↔
      Function.Exact ((t.baseChange (Localization.AtPrime q)).baseChange (fiberLocalRing R q))
        (((d k).baseChange (Localization.AtPrime q)).baseChange (fiberLocalRing R q)) := by
  rw [Function.Exact.iff_of_ladder_linearEquiv
      (LinearMap.baseChange_comp_coe_baseChange (fiberLocalRing R q)
        (truncD_comp_clampFinEquiv c E d (k + 1) r t))
      (LinearMap.baseChange_comp_coe_baseChange (fiberLocalRing R q)
        (truncD_comp_truncEquiv c E d (k + 1) r t k.lt_succ_self)),
    exact_baseChange_iff_baseChange (Localization.AtPrime q) (fiberLocalRing R q)]

/-- Let `0 → K (i+1) → F i → K i → 0` be exact with `(K i)_𝔮` flat over `R` for all `i` and let
`β : S^r → K (m+1)` be an isomorphism at `𝔮`. Then the fibre at `𝔮` of the complex
`0 → S^r → F_m → ⋯ → F_0` is exact. -/
theorem truncFibreExact_of_forall_flat [Module.Flat R S]
    (hincl : ∀ i, Function.Injective (incl i))
    (hmid : ∀ i, Function.Exact (incl i) (proj i))
    (hproj : ∀ i, Function.Surjective (proj i))
    (q : Ideal S) [q.IsPrime]
    (hKflat : ∀ i, Module.Flat R (Localization.AtPrime q ⊗[S] K i))
    {m r : ℕ} (β : (Fin r → S) →ₗ[S] K (m + 1))
    (hβ : Function.Bijective (LinearMap.baseChange (Localization.AtPrime q) β)) :
    TruncFibreExact (R := R) c E (fun i ↦ incl i ∘ₗ proj (i + 1)) m r (incl m ∘ₗ β) q := by
  have h (i : ℕ) := have := hKflat i; exact_fiber_of_flat (R := R) (hincl i) (hmid i) (hproj i) q
  have hsurj (i : ℕ) : Function.Surjective
      (((proj i).baseChange (Localization.AtPrime q)).baseChange (fiberLocalRing R q)) :=
    LinearMap.baseChange_surjective _ (LinearMap.baseChange_surjective _ (hproj i))
  have hβ' : Function.Bijective
      ((β.baseChange (Localization.AtPrime q)).baseChange (fiberLocalRing R q)) :=
    ((LinearEquiv.ofBijective _ hβ).baseChange (Localization.AtPrime q)
      (fiberLocalRing R q) _ _).bijective
  have hspl := exact_comp_comp_of_forall_shortExact
    (fun i ↦ ((incl i).baseChange (Localization.AtPrime q)).baseChange (fiberLocalRing R q))
    (fun i ↦ ((proj i).baseChange (Localization.AtPrime q)).baseChange (fiberLocalRing R q))
    (fun i ↦ (h i).1) (fun i ↦ (h i).2) hsurj
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [injective_iff_of_ladder_linearEquiv (LinearMap.baseChange_comp_coe_baseChange
        (fiberLocalRing R q) (truncD_comp_clampFinEquiv c E _ m r _)),
      injective_baseChange_iff_baseChange (Localization.AtPrime q) (fiberLocalRing R q),
      LinearMap.baseChange_comp, LinearMap.baseChange_comp]
    exact (h m).1.comp hβ'.1
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hkm
    · rw [exact_fiber_truncD_top_iff]
      simp only [LinearMap.baseChange_comp]
      rw [LinearMap.exact_iff, range_comp_of_surjective _ hβ'.2]
      exact (LinearMap.exact_iff.mp (hspl k)).trans (range_comp_of_surjective _ (hsurj (k + 2)))
    · rw [exact_fiber_truncD_iff c E _ _ q hkm]
      simp only [LinearMap.baseChange_comp]
      exact hspl k

end AtPrime

/-! ### The complex condition for the spliced truncated complex -/

section Spliced

variable {F K : ℕ → Type u} [∀ i, AddCommGroup (F i)] [∀ i, Module S (F i)]
  [∀ i, AddCommGroup (K i)] [∀ i, Module S (K i)]
  (c : ℕ → ℕ) (E : ∀ i, F i ≃ₗ[S] (Fin (c i) → S)) (incl : ∀ i, K (i + 1) →ₗ[S] F i)
  (proj : ∀ i, F i →ₗ[S] K i)

/-- Below the top this is the splicing relation `proj ∘ incl = 0`, and at the top it is that the top
differential factors through `incl m`. -/
theorem truncD_comp_truncD_spliced (hmid : ∀ i, Function.Exact (incl i) (proj i)) {m r : ℕ}
    (β : (Fin r → S) →ₗ[S] K (m + 1)) {k : ℕ} (hk : k < m) :
    truncD c E (fun i ↦ incl i ∘ₗ proj (i + 1)) m r (incl m ∘ₗ β) k ∘ₗ
      truncD c E (fun i ↦ incl i ∘ₗ proj (i + 1)) m r (incl m ∘ₗ β) (k + 1) = 0 := by
  have hz : ∀ i y, proj i (incl i y) = 0 := fun i ↦ (hmid i).apply_apply_eq_zero
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hkm | hkm
  · subst hkm
    exact truncD_comp_truncD_top c E _ _ (LinearMap.ext fun x ↦ by simp [hz])
  · exact truncD_comp_truncD_of_succ_lt c E _ _ _ _
      (fun i ↦ LinearMap.ext fun x ↦ by simp [hz]) hkm

end Spliced

/-! ### The cokernel of the bottom differential -/

section Coker

variable {F K : ℕ → Type u} [∀ i, AddCommGroup (F i)] [∀ i, Module S (F i)]
  [∀ i, AddCommGroup (K i)] [∀ i, Module S (K i)]
  (c : ℕ → ℕ) (E : ∀ i, F i ≃ₗ[S] (Fin (c i) → S)) (incl : ∀ i, K (i + 1) →ₗ[S] F i)
  (proj : ∀ i, F i →ₗ[S] K i)

/-- The exactness in the middle of the short exact sequences base changed along `S → A`. -/
theorem exact_baseChange_incl_proj (A : Type*) [CommRing A] [Algebra S A] [Module.Flat S A]
    (hmid : ∀ i, Function.Exact (incl i) (proj i)) (i : ℕ) :
    Function.Exact (LinearMap.baseChange A (incl i)) (LinearMap.baseChange A (proj i)) := by
  exact Module.Flat.lTensor_exact _ (hmid i)

/-- The surjectivity of the projections base changed along `S → A`. -/
theorem surjective_baseChange_proj (A : Type*) [CommRing A] [Algebra S A]
    (hproj : ∀ i, Function.Surjective (proj i)) (i : ℕ) :
    Function.Surjective (LinearMap.baseChange A (proj i)) := by
  exact LinearMap.baseChange_surjective _ (hproj i)

/-- The range of the bottom differential of the truncated complex is the range of `incl 0`, read
across the chosen identification of `F 0` with a standard free module. -/
theorem range_baseChange_truncD_zero (A : Type*) [CommRing A] [Algebra S A]
    (hproj : ∀ i, Function.Surjective (proj i)) {m r : ℕ} (hm : 0 < m)
    (β : (Fin r → S) →ₗ[S] K (m + 1)) :
    Submodule.map
        ((truncEquiv c E m r (Nat.zero_le m)).baseChange S A (F 0)
          (Fin (truncRank c m r 0) → S)).toLinearMap
        (LinearMap.range (LinearMap.baseChange A (incl 0))) =
      LinearMap.range (LinearMap.baseChange A
        (truncD c E (fun i ↦ incl i ∘ₗ proj (i + 1)) m r (incl m ∘ₗ β) 0)) := by
  have hlad := LinearMap.baseChange_comp_coe_baseChange (S := S) A
    (truncD_comp_truncEquiv c E (fun i ↦ incl i ∘ₗ proj (i + 1)) m r (incl m ∘ₗ β) hm)
  have h1 : LinearMap.range (LinearMap.baseChange A
        (truncD c E (fun i ↦ incl i ∘ₗ proj (i + 1)) m r (incl m ∘ₗ β) 0)) =
      Submodule.map
        ((truncEquiv c E m r (Nat.zero_le m)).baseChange S A (F 0)
          (Fin (truncRank c m r 0) → S)).toLinearMap
        (LinearMap.range (LinearMap.baseChange A (incl 0 ∘ₗ proj 1))) := by
    rw [← range_comp_of_surjective _
      ((truncEquiv c E m r (Nat.succ_le_of_lt hm)).baseChange S A (F 1)
        (Fin (truncRank c m r 1) → S)).surjective, hlad, LinearMap.range_comp]
  have h2 : LinearMap.range (LinearMap.baseChange A (incl 0 ∘ₗ proj 1)) =
      LinearMap.range (LinearMap.baseChange A (incl 0)) := by
    rw [LinearMap.baseChange_comp (A := A) (proj 1) (incl 0)]
    exact range_comp_of_surjective _ (surjective_baseChange_proj proj A hproj 1)
  rw [h1, h2]

/-- For a resolution, `K 0` is the module being resolved, so this identifies the cokernel with its
base change. -/
noncomputable def cokerTruncDZeroEquiv (A : Type*) [CommRing A] [Algebra S A] [Module.Flat S A]
    (hmid : ∀ i, Function.Exact (incl i) (proj i))
    (hproj : ∀ i, Function.Surjective (proj i)) {m r : ℕ} (hm : 0 < m)
    (β : (Fin r → S) →ₗ[S] K (m + 1)) :
    ((A ⊗[S] (Fin (truncRank c m r 0) → S)) ⧸
        LinearMap.range (LinearMap.baseChange A
          (truncD c E (fun i ↦ incl i ∘ₗ proj (i + 1)) m r (incl m ∘ₗ β) 0))) ≃ₗ[A]
      (A ⊗[S] K 0) :=
  (Submodule.Quotient.equiv (LinearMap.range (LinearMap.baseChange A (incl 0))) _
      ((truncEquiv c E m r (Nat.zero_le m)).baseChange S A (F 0)
        (Fin (truncRank c m r 0) → S))
      (range_baseChange_truncD_zero c E incl proj A hproj hm β)).symm.trans
    ((Submodule.quotEquivOfEq _ _
        (LinearMap.exact_iff.mp (exact_baseChange_incl_proj incl proj A hmid 0)).symm).trans
      (LinearMap.quotKerEquivOfSurjective _ (surjective_baseChange_proj proj A hproj 0)))

end Coker

/-! ### The local criterion for flatness at one index, over `R_𝔭 → S_𝔮` -/

section LocalCriterion

attribute [local instance] Ideal.algebraLocalizationAtPrimeUnder
  Ideal.isScalarTower_localizationAtPrimeUnder
  Ideal.isLocalHom_algebraMap_localizationAtPrimeUnder

/-- Let `X →[g] Y →[f] Z` be a complex of `S_𝔮`-modules with `Y` finite and `Z` free that is exact
modulo `𝔭 = R ∩ 𝔮`. Then `Z/f(Y)` is flat over `R`. -/
theorem flat_quotient_range_of_exact_baseChange_fiber {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [IsNoetherianRing R] [IsNoetherianRing S] [Module.Flat R S] (q : Ideal S)
    [q.IsPrime] {X Y Z : Type*} [AddCommGroup X] [Module (Localization.AtPrime q) X]
    [AddCommGroup Y] [Module (Localization.AtPrime q) Y]
    [Module.Finite (Localization.AtPrime q) Y] [AddCommGroup Z] [Module R Z]
    [Module (Localization.AtPrime q) Z] [IsScalarTower R (Localization.AtPrime q) Z]
    [Module.Free (Localization.AtPrime q) Z] (g : X →ₗ[Localization.AtPrime q] Y)
    (f : Y →ₗ[Localization.AtPrime q] Z) (hfg : f ∘ₗ g = 0)
    (hex : Function.Exact (LinearMap.baseChange (fiberLocalRing R q) g)
      (LinearMap.baseChange (fiberLocalRing R q) f)) :
    Module.Flat R (Z ⧸ LinearMap.range f) := by
  let Rp := Localization.AtPrime (q.under R)
  let A := Localization.AtPrime q
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing q.primeCompl _ inferInstance
  have : Module.Flat Rp A := (Module.flat_iff_of_isLocalization Rp (q.under R).primeCompl A).mpr
    (Module.Flat.trans R S A)
  let : Module Rp Y := Module.compHom Y (algebraMap Rp A)
  let : Module Rp Z := Module.compHom Z (algebraMap Rp A)
  have : IsScalarTower Rp A Y := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower Rp A Z := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R Rp Z := .to₁₂₄ R Rp A Z
  have : Module.Flat Rp Z := .trans Rp A Z
  have hex' : Function.Exact
      (g.baseChange (A ⧸ (IsLocalRing.maximalIdeal Rp).map (algebraMap Rp A)))
      (f.baseChange (A ⧸ (IsLocalRing.maximalIdeal Rp).map (algebraMap Rp A))) := by
    rw [Ideal.map_maximalIdeal_eq_map_under q]
    exact hex
  have h := (Module.Flat.ker_eq_range_and_flat_quotient_range_of_mem_sup_smul_top (R := Rp) g f hfg
    (fun y hy ↦ mem_sup_range_of_exact_baseChange _ g f hex' y hy)).2
  exact (Module.flat_iff_of_isLocalization Rp (q.under R).primeCompl (Z ⧸ LinearMap.range f)).mp h

end LocalCriterion

/-! ### Flatness of the resolved module at a prime where the fibre complex is exact -/

section Flatness

variable {F K : ℕ → Type u} [∀ i, AddCommGroup (F i)] [∀ i, Module S (F i)]
  [∀ i, AddCommGroup (K i)] [∀ i, Module S (K i)]
  (c : ℕ → ℕ) (E : ∀ i, F i ≃ₗ[S] (Fin (c i) → S)) (incl : ∀ i, K (i + 1) →ₗ[S] F i)
  (proj : ∀ i, F i →ₗ[S] K i)

/-- This is `flat_quotient_range_of_exact_baseChange_fiber` at the bottom index, together with the
identification of the cokernel there with the base change of `K 0`. -/
theorem flat_baseChange_zero_of_truncFibreExact [IsNoetherianRing R] [IsNoetherianRing S]
    [Module.Flat R S] (hmid : ∀ i, Function.Exact (incl i) (proj i))
    (hproj : ∀ i, Function.Surjective (proj i)) {m r : ℕ} (hm : 0 < m)
    (β : (Fin r → S) →ₗ[S] K (m + 1)) (q : Ideal S) [q.IsPrime]
    (hq : TruncFibreExact (R := R) c E (fun i ↦ incl i ∘ₗ proj (i + 1)) m r (incl m ∘ₗ β) q) :
    Module.Flat R (Localization.AtPrime q ⊗[S] K 0) := by
  have hfinY : Module.Finite (Localization.AtPrime q)
      (Localization.AtPrime q ⊗[S] (Fin (truncRank c m r 1) → S)) :=
    Module.Finite.base_change S (Localization.AtPrime q) _
  have hfreeZ : Module.Free (Localization.AtPrime q)
      (Localization.AtPrime q ⊗[S] (Fin (truncRank c m r 0) → S)) := Module.Free.tensor
  have hfg : LinearMap.baseChange (Localization.AtPrime q)
        (truncD c E (fun i ↦ incl i ∘ₗ proj (i + 1)) m r (incl m ∘ₗ β) 0) ∘ₗ
      LinearMap.baseChange (Localization.AtPrime q)
        (truncD c E (fun i ↦ incl i ∘ₗ proj (i + 1)) m r (incl m ∘ₗ β) 1) = 0 := by
    rw [← LinearMap.baseChange_comp, truncD_comp_truncD_spliced c E incl proj hmid β hm]
    simp
  have hex : Function.Exact (LinearMap.baseChange (fiberLocalRing R q)
        (LinearMap.baseChange (Localization.AtPrime q)
          (truncD c E (fun i ↦ incl i ∘ₗ proj (i + 1)) m r (incl m ∘ₗ β) 1)))
      (LinearMap.baseChange (fiberLocalRing R q)
        (LinearMap.baseChange (Localization.AtPrime q)
          (truncD c E (fun i ↦ incl i ∘ₗ proj (i + 1)) m r (incl m ∘ₗ β) 0))) := by
    rw [← exact_baseChange_iff_baseChange (Localization.AtPrime q) (fiberLocalRing R q)]
    exact hq.2 0 hm
  have hquot := flat_quotient_range_of_exact_baseChange_fiber q _ _ hfg hex
  exact Module.Flat.of_linearEquiv
    (((cokerTruncDZeroEquiv c E incl proj (Localization.AtPrime q) hmid hproj hm
      β).restrictScalars R).symm)

end Flatness

/-! ### Clearing denominators -/

/-- If `S_𝔮 ⊗_S X` is finite free over `S_𝔮`, then there is a map `β : S^r → X` of `S`-modules whose
base change to `S_𝔮` is an isomorphism: lift a basis of `S_𝔮 ⊗_S X` to `X`, which is possible up to
units because every element of a localization is `x/s`. -/
theorem exists_linearMap_bijective_baseChange {S : Type u} [CommRing S] (q : Ideal S) [q.IsPrime]
    (X : Type u) [AddCommGroup X] [Module S X]
    [Module.Free (Localization.AtPrime q) (Localization.AtPrime q ⊗[S] X)]
    [Module.Finite (Localization.AtPrime q) (Localization.AtPrime q ⊗[S] X)] :
    ∃ (r : ℕ) (β : (Fin r → S) →ₗ[S] X),
      Function.Bijective (LinearMap.baseChange (Localization.AtPrime q) β) := by
  let r := Module.finrank (Localization.AtPrime q) (Localization.AtPrime q ⊗[S] X)
  let b := Module.finBasis (Localization.AtPrime q) (Localization.AtPrime q ⊗[S] X)
  -- `s_j b_j = 1 ⊗ x_j` with `s_j ∉ 𝔮`
  choose p hp using fun j ↦ IsLocalizedModule.surj q.primeCompl
    (TensorProduct.mk S (Localization.AtPrime q) X 1) (b j)
  have hu (j) : IsUnit (algebraMap S (Localization.AtPrime q) ((p j).2 : S)) :=
    IsLocalization.map_units (Localization.AtPrime q) (p j).2
  let b₁ := Module.Basis.ofIsLocalizedModule (Localization.AtPrime q) q.primeCompl
    (TensorProduct.mk S (Localization.AtPrime q) (Fin r → S) 1) (Pi.basisFun S (Fin r))
  refine ⟨_, Fintype.linearCombination S fun j ↦ (p j).1, ?_⟩
  have h : (Fintype.linearCombination S fun j ↦ (p j).1).baseChange (Localization.AtPrime q) =
      (b₁.equiv (b.isUnitSMul hu) (Equiv.refl _)).toLinearMap := by
    refine b₁.ext fun j ↦ ?_
    have hj : algebraMap S (Localization.AtPrime q) (p j).2 • b j = 1 ⊗ₜ (p j).1 :=
      (algebraMap_smul _ _ _).trans (hp j)
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply,
      Module.Basis.isUnitSMul_apply, hj, Module.Basis.ofIsLocalizedModule_apply]
    simp [Fintype.linearCombination_apply, Pi.single_apply, LinearMap.baseChange_tmul]
  rw [h]
  exact (b₁.equiv (b.isUnitSMul hu) (Equiv.refl _)).bijective

/-! ### The flat locus over a polynomial ring with Noetherian base -/

attribute [local instance] Ideal.algebraLocalizationAtPrimeUnder
  Ideal.isScalarTower_localizationAtPrimeUnder
  Ideal.isLocalHom_algebraMap_localizationAtPrimeUnder

section Syzygies

variable [IsNoetherianRing R] {n : ℕ} {F K : ℕ → Type u} [∀ i, AddCommGroup (F i)]
  [∀ i, Module (MvPolynomial (Fin n) R) (F i)] [∀ i, AddCommGroup (K i)]
  [∀ i, Module (MvPolynomial (Fin n) R) (K i)]
  {incl : ∀ i, K (i + 1) →ₗ[MvPolynomial (Fin n) R] F i}
  {proj : ∀ i, F i →ₗ[MvPolynomial (Fin n) R] K i}
  [∀ i, Module.Free (MvPolynomial (Fin n) R) (F i)]
  [∀ i, Module.Finite (MvPolynomial (Fin n) R) (F i)]
  [∀ i, Module.Finite (MvPolynomial (Fin n) R) (K i)]

/-- Let `P = R[x_1, …, x_n]` and let `0 → K (i+1) → F i → K i → 0` be exact with `F i` finite free
over `P`. If `(K i)_𝔮` is flat over `R` for all `i` and `(K (n+2))_𝔮` is free, then `(K 0)_{𝔮'}` is
flat over `R` for all `𝔮'` near `𝔮`. -/
private theorem exists_basicOpen_forall_flat_of_free_syzygy
    (hincl : ∀ i, Function.Injective (incl i)) (hmid : ∀ i, Function.Exact (incl i) (proj i))
    (hproj : ∀ i, Function.Surjective (proj i)) (q : Ideal (MvPolynomial (Fin n) R)) [q.IsPrime]
    (hflat : ∀ i, Module.Flat R (Localization.AtPrime q ⊗[MvPolynomial (Fin n) R] K i))
    [Module.Free (Localization.AtPrime q)
      (Localization.AtPrime q ⊗[MvPolynomial (Fin n) R] K (n + 2))] :
    ∃ g ∉ q, ∀ q' : PrimeSpectrum (MvPolynomial (Fin n) R), q' ∈ PrimeSpectrum.basicOpen g →
      Module.Flat R (Localization.AtPrime q'.asIdeal ⊗[MvPolynomial (Fin n) R] K 0) := by
  let E (i : ℕ) := (Module.Free.chooseBasis (MvPolynomial (Fin n) R) (F i)).reindex
    (Fintype.equivFin _) |>.equivFun
  obtain ⟨r, β, hβ⟩ := exists_linearMap_bijective_baseChange q (K (n + 2))
  obtain ⟨g, hgq, hg⟩ := exists_basicOpen_truncFibreExact (R := R) n
    (fun p _ _ ↦
      Ideal.isMaximalCohenMacaulay_and_equidimensional_and_ringKrullDim_fiber_mvPolynomial p n)
    _ E _ (n + 1) r _ (fun k hk ↦ truncD_comp_truncD_spliced _ E incl proj hmid β hk) q
    (truncFibreExact_of_forall_flat _ E incl proj hincl hmid hproj q hflat β hβ)
  exact ⟨g, hgq, fun q' hq' ↦ flat_baseChange_zero_of_truncFibreExact _ E incl proj hmid hproj
    n.succ_pos β q'.asIdeal (hg q' hq')⟩

/-- Let `P = R[x_1, …, x_n]` and let `0 → K (i+1) → F i → K i → 0` be exact with `F i` finite free
over `P`. If `(K 0)_𝔮` is flat over `R`, then `(K (n+2))_𝔮` is free over `P_𝔮`. -/
private theorem free_baseChange_syzygy
    (hincl : ∀ i, Function.Injective (incl i)) (hmid : ∀ i, Function.Exact (incl i) (proj i))
    (hproj : ∀ i, Function.Surjective (proj i)) (q : Ideal (MvPolynomial (Fin n) R)) [q.IsPrime]
    (h0 : Module.Flat R (Localization.AtPrime q ⊗[MvPolynomial (Fin n) R] K 0)) :
    Module.Free (Localization.AtPrime q)
      (Localization.AtPrime q ⊗[MvPolynomial (Fin n) R] K (n + 2)) := by
  let (i : ℕ) : Module R (K i) := Module.compHom _ (algebraMap R (MvPolynomial (Fin n) R))
  let (i : ℕ) : Module R (F i) := Module.compHom _ (algebraMap R (MvPolynomial (Fin n) R))
  have (i : ℕ) : IsScalarTower R (MvPolynomial (Fin n) R) (K i) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have (i : ℕ) : IsScalarTower R (MvPolynomial (Fin n) R) (F i) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have hdim : ringKrullDim (fiberLocalRing R q) ≤ ((n + 2 : ℕ) : WithBot ℕ∞) :=
    (Ideal.ringKrullDim_fiberRing_mvPolynomial_le q).trans
      (by exact_mod_cast Nat.le_add_right n 2)
  have h := Module.free_localizedModule_atPrime_of_forall_shortExact incl proj hincl hmid hproj q
    (Ideal.isRegularLocalRing_fiberRing_mvPolynomial q) hdim (Module.Flat.of_linearEquiv
      ((LocalizedModule.equivTensorProduct q.primeCompl (K 0)).restrictScalars R))
  exact .of_equiv (LocalizedModule.equivTensorProduct q.primeCompl (K (n + 2)))

end Syzygies

/-- Flatness spreads out over a polynomial ring with Noetherian base: if `M_𝔮` is flat over `R` then
`M_{𝔮'}` is flat over `R` for every `𝔮'` in a basic open neighbourhood of `𝔮`. -/
theorem exists_basicOpen_forall_flat_localizedModule_mvPolynomial
    {R M : Type u} [CommRing R] [IsNoetherianRing R] {n : ℕ}
    [AddCommGroup M] [Module R M] [Module (MvPolynomial (Fin n) R) M]
    [IsScalarTower R (MvPolynomial (Fin n) R) M]
    [Module.FinitePresentation (MvPolynomial (Fin n) R) M]
    (q : Ideal (MvPolynomial (Fin n) R)) [q.IsPrime]
    (hq : Module.Flat R (LocalizedModule.AtPrime q M)) :
    ∃ g ∉ q, ∀ q' : PrimeSpectrum (MvPolynomial (Fin n) R), q' ∈ PrimeSpectrum.basicOpen g →
      Module.Flat R (LocalizedModule.AtPrime q'.asIdeal M) := by
  obtain ⟨Res, hex, hff⟩ := exists_finite_free_resolution (MvPolynomial (Fin n) R) M
  have (i : ℕ) := (hff i).1
  have (i : ℕ) := (hff i).2
  have := Res.finite_syzygy fun i ↦ (hff i).2
  have hincl := Res.injective_syzygyIncl
  have hmid := Res.exact_syzygy hex.isComplex
  have hproj := Res.surjective_syzygyProj hex
  have : Module.Flat R (Localization.AtPrime q) := .trans R (MvPolynomial (Fin n) R) _
  have hF (i : ℕ) : Module.Flat R (Localization.AtPrime q ⊗[MvPolynomial (Fin n) R] Res.F i) :=
    .trans R (Localization.AtPrime q) _
  have h0 : Module.Flat R (Localization.AtPrime q ⊗[MvPolynomial (Fin n) R] Res.syzygy 0) :=
    .of_linearEquiv
      ((LocalizedModule.equivTensorProduct q.primeCompl M).restrictScalars R).symm
  have hK := Module.Flat.of_forall_shortExact hF
    (fun i ↦ ((Res.syzygyIncl i).baseChange (Localization.AtPrime q)).restrictScalars R)
    (fun i ↦ ((Res.syzygyProj hex.isComplex i).baseChange
      (Localization.AtPrime q)).restrictScalars R)
    (fun i ↦ Module.Flat.lTensor_preserves_injective_linearMap _ (hincl i))
    (fun i ↦ exact_baseChange_incl_proj _ _ _ hmid i)
    (fun i ↦ surjective_baseChange_proj _ _ hproj i) h0
  have := free_baseChange_syzygy hincl hmid hproj q h0
  obtain ⟨g, hgq, hg⟩ := exists_basicOpen_forall_flat_of_free_syzygy hincl hmid hproj q hK
  exact ⟨g, hgq, fun q' hq' ↦
    have : Module.Flat R (Localization.AtPrime q'.asIdeal ⊗[MvPolynomial (Fin n) R] M) := hg q' hq'
    .of_linearEquiv
      ((LocalizedModule.equivTensorProduct q'.asIdeal.primeCompl M).restrictScalars R)⟩

/-! ### From flatness at the points of a basic open to flatness over it -/

/-- If `M_𝔮` is flat over `R` for every prime `𝔮` of `S` with `g ∉ 𝔮`, then `M_g` is flat over
`R`. -/
@[stacks 05IL "flatness over the base", stacks 05IR "flatness over the base"]
theorem flat_localizedModule_away_of_forall_flat_atPrime {R S M : Type*} [CommRing R]
    [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] (g : S)
    (H : ∀ q : PrimeSpectrum S, q ∈ PrimeSpectrum.basicOpen g →
      Module.Flat R (LocalizedModule.AtPrime q.asIdeal M)) :
    Module.Flat R (LocalizedModule.Away g M) := by
  refine Module.flat_of_isLocalized_maximal (Localization.Away g) (LocalizedModule.Away g M)
    (fun P _ ↦ LocalizedModule.AtPrime P (LocalizedModule.Away g M))
    (fun P _ ↦ LocalizedModule.mkLinearMap P.primeCompl _) fun P hP ↦ ?_
  have hPprime : P.IsPrime := hP.isPrime
  have hqprime : (P.comap (algebraMap S (Localization.Away g))).IsPrime := inferInstance
  have hgq : g ∉ P.comap (algebraMap S (Localization.Away g)) := fun hg ↦
    hP.ne_top (P.eq_top_of_isUnit_mem hg
      (IsLocalization.map_units (Localization.Away g) ⟨g, Submonoid.mem_powers g⟩))
  have hbc1 : IsBaseChange (Localization.Away g)
      (LocalizedModule.mkLinearMap (Submonoid.powers g) M) :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers g) (Localization.Away g) _).mp
      inferInstance
  have hbc2 : IsBaseChange (Localization.AtPrime P)
      (LocalizedModule.mkLinearMap P.primeCompl (LocalizedModule.Away g M)) :=
    (isLocalizedModule_iff_isBaseChange P.primeCompl (Localization.AtPrime P) _).mp inferInstance
  have hloc : IsLocalizedModule (P.comap (algebraMap S (Localization.Away g))).primeCompl
      ((LocalizedModule.mkLinearMap P.primeCompl
          (LocalizedModule.Away g M)).restrictScalars S ∘ₗ
        LocalizedModule.mkLinearMap (Submonoid.powers g) M) :=
    (isLocalizedModule_iff_isBaseChange _ (Localization.AtPrime P) _).mpr (hbc1.comp hbc2)
  have hflat := H ⟨P.comap (algebraMap S (Localization.Away g)), hqprime⟩
    ((PrimeSpectrum.mem_basicOpen g _).mpr hgq)
  exact Module.Flat.of_linearEquiv
    ((IsLocalizedModule.iso (P.comap (algebraMap S (Localization.Away g))).primeCompl
      ((LocalizedModule.mkLinearMap P.primeCompl
          (LocalizedModule.Away g M)).restrictScalars S ∘ₗ
        LocalizedModule.mkLinearMap (Submonoid.powers g) M)).restrictScalars R).symm

/-! ### Flatness spreads out over a polynomial ring with Noetherian base -/

/-- Let `R` be Noetherian, let `M` be a finitely presented module over `P = R[x_1, …, x_n]`, with
`R` and `M` in one universe, and let `𝔮` be a prime of `P` such that `M_𝔮` is flat over `R`. Then
there is a `g ∈ P`, `g ∉ 𝔮`, such that `M_g` is flat over `R`. -/
theorem exists_away_flat_mvPolynomial_aux
    {R M : Type u} [CommRing R] [IsNoetherianRing R] {n : ℕ}
    [AddCommGroup M] [Module R M] [Module (MvPolynomial (Fin n) R) M]
    [IsScalarTower R (MvPolynomial (Fin n) R) M]
    [Module.FinitePresentation (MvPolynomial (Fin n) R) M]
    (q : Ideal (MvPolynomial (Fin n) R)) [q.IsPrime]
    (hq : Module.Flat R (LocalizedModule.AtPrime q M)) :
    ∃ g ∉ q, Module.Flat R (LocalizedModule.Away g M) := by
  obtain ⟨g, hgq, hg⟩ := exists_basicOpen_forall_flat_localizedModule_mvPolynomial q hq
  exact ⟨g, hgq, flat_localizedModule_away_of_forall_flat_atPrime g hg⟩

/-- For `R` Noetherian and `M` a finitely presented module over `P = R[x_1, …, x_n]`, if `M_𝔮` is
flat over `R` then `M_g` is flat over `R` for some `g ∉ 𝔮`. -/
theorem exists_away_flat_of_flat_atPrime_mvPolynomial_of_isNoetherianRing
    {R : Type u} {M : Type v} [CommRing R] [IsNoetherianRing R] {n : ℕ}
    [AddCommGroup M] [Module R M] [Module (MvPolynomial (Fin n) R) M]
    [IsScalarTower R (MvPolynomial (Fin n) R) M]
    [Module.FinitePresentation (MvPolynomial (Fin n) R) M]
    (q : Ideal (MvPolynomial (Fin n) R)) [q.IsPrime]
    (hq : Module.Flat R (LocalizedModule.AtPrime q M)) :
    ∃ g ∉ q, Module.Flat R (LocalizedModule.Away g M) := by
  classical
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' (MvPolynomial (Fin n) R) M
  set e := f.quotKerEquivOfSurjective hf with he
  have : Module.FinitePresentation (MvPolynomial (Fin n) R)
      ((Fin k → MvPolynomial (Fin n) R) ⧸ LinearMap.ker f) :=
    Module.FinitePresentation.of_equiv e.symm
  have key : ∀ T : Submonoid (MvPolynomial (Fin n) R),
      LocalizedModule T ((Fin k → MvPolynomial (Fin n) R) ⧸ LinearMap.ker f) ≃ₗ[R]
        LocalizedModule T M := fun T ↦ by
    have := IsLocalizedModule.of_linearEquiv_right T (LocalizedModule.mkLinearMap T M) e
    exact (IsLocalizedModule.iso T
      (LocalizedModule.mkLinearMap T M ∘ₗ e.toLinearMap)).restrictScalars R
  have hq' : Module.Flat R (LocalizedModule.AtPrime q
      ((Fin k → MvPolynomial (Fin n) R) ⧸ LinearMap.ker f)) :=
    Module.Flat.of_linearEquiv (key _)
  obtain ⟨g, hgq, hg⟩ := exists_away_flat_mvPolynomial_aux
    (M := (Fin k → MvPolynomial (Fin n) R) ⧸ LinearMap.ker f) q hq'
  refine ⟨g, hgq, ?_⟩
  exact Module.Flat.of_linearEquiv (key (Submonoid.powers g)).symm

/-- For `R` Noetherian and `M` a finitely presented module over `P = R[x_1, …, x_n]`, the set of
primes `𝔮` of `P` at which `M_𝔮` is flat over `R` is open in `Spec(P)`. See also
[SGA, 3 VIB 13.1]. -/
theorem isOpen_setOf_flat_localizedModule_atPrime_mvPolynomial
    {R : Type u} {M : Type v} [CommRing R] [IsNoetherianRing R] {n : ℕ}
    [AddCommGroup M] [Module R M] [Module (MvPolynomial (Fin n) R) M]
    [IsScalarTower R (MvPolynomial (Fin n) R) M]
    [Module.FinitePresentation (MvPolynomial (Fin n) R) M] :
    IsOpen {q : PrimeSpectrum (MvPolynomial (Fin n) R) |
      Module.Flat R (LocalizedModule.AtPrime q.asIdeal M)} := by
  rw [isOpen_iff_forall_mem_open]
  intro q hq
  obtain ⟨g, hgq, hg⟩ :=
    exists_away_flat_of_flat_atPrime_mvPolynomial_of_isNoetherianRing q.asIdeal hq
  refine ⟨PrimeSpectrum.basicOpen g, fun q' hq' ↦ ?_, (PrimeSpectrum.basicOpen g).isOpen,
    (PrimeSpectrum.mem_basicOpen g q).mpr hgq⟩
  have hle : Submonoid.powers g ≤ q'.asIdeal.primeCompl :=
    Submonoid.powers_le.mpr ((PrimeSpectrum.mem_basicOpen g q').mp hq')
  exact Module.Flat.of_isLocalizedModule_of_tower q'.asIdeal.primeCompl
    (IsLocalizedModule.liftOfLE (Submonoid.powers g) q'.asIdeal.primeCompl hle
      (LocalizedModule.mkLinearMap (Submonoid.powers g) M)
      (LocalizedModule.mkLinearMap q'.asIdeal.primeCompl M))

end DCAG.Flatness.OpenFlatLocus
