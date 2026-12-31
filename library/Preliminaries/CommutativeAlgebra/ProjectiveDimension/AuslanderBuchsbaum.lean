/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/ProjectiveDimension/AuslanderBuchsbaum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.Equidimensional
import Preliminaries.CommutativeAlgebra.Depth.ShortExact
import Preliminaries.CommutativeAlgebra.Depth.Dimension
import Mathlib.RingTheory.PicardGroup
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension

public import Preliminaries.CommutativeAlgebra.Depth.Criteria
public import Preliminaries.CommutativeAlgebra.Homology.ProjectiveDimension.Defs
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Auslander–Buchsbaum formula

## Main results

* `Module.projectiveDimension_add_depth_eq_depth_self`: `pd(M) + depth(M) = depth(R)` for a nonzero
  finite module `M` of finite projective dimension over a Noetherian local ring `R`.

## References

* [Stacks Project, Tag 00LI](https://stacks.math.columbia.edu/tag/00LI)
* [Stacks Project, Tag 00O4](https://stacks.math.columbia.edu/tag/00O4)
* [Stacks Project, Tag 090R](https://stacks.math.columbia.edu/tag/090R)
* [Stacks Project, Tag 090V](https://stacks.math.columbia.edu/tag/090V)
-/

@[expose] public section

universe v u

namespace DCAG.ProjectiveDimension.DepthFormula

open CategoryTheory IsLocalRing

/-- The kernel of a surjection `p` is the first term of a short exact sequence ending in `p`. -/
private theorem shortExact_ker_subtype {R : Type u} [CommRing R] {P M : Type v}
    [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
    {p : P →ₗ[R] M} (hp : Function.Surjective p) :
    (ShortComplex.moduleCatMk (LinearMap.ker p).subtype p (by ext x; exact x.2)).ShortExact :=
  { exact := by
      rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
      exact (LinearMap.exact_iff.mp p.exact_subtype_ker_map).symm
    mono_f := (ModuleCat.mono_iff_injective _).2 (LinearMap.ker p).injective_subtype
    epi_g := (ModuleCat.epi_iff_surjective _).2 hp }

/-- A finite module of projective dimension at most `0` over a local ring is free. -/
private theorem free_of_hasProjectiveDimensionLE_zero {R : Type u} [CommRing R] [IsLocalRing R]
    [Small.{v} R] (N : Type v) [AddCommGroup N] [Module R N] [Module.Finite R N]
    (h : HasProjectiveDimensionLE (ModuleCat.of R N) 0) : Module.Free R N := by
  have : Projective (ModuleCat.of R N) := (projective_iff_hasProjectiveDimensionLE_zero _).mpr h
  have : Module.Projective R N := (IsProjective.iff_projective (ModuleCat.of R N)).mpr ‹_›
  exact Module.free_of_flat_of_isLocalRing

/-- A nonzero module of finite projective dimension has projective dimension a natural number. -/
private theorem exists_nat_eq_projectiveDimension {R : Type u} [CommRing R] (N : Type v)
    [AddCommGroup N] [Module R N] [Nontrivial N] (hT : Module.projectiveDimension R N ≠ ⊤) :
    ∃ e : ℕ, Module.projectiveDimension R N = (e : WithBot ℕ∞) := by
  have hbot : Module.projectiveDimension R N ≠ ⊥ := by
    rw [ne_eq, CategoryTheory.projectiveDimension_eq_bot_iff, ModuleCat.isZero_iff_subsingleton]
    exact not_subsingleton N
  generalize Module.projectiveDimension R N = x at hT hbot
  induction x with
  | bot => exact absurd rfl hbot
  | coe y =>
    induction y with
    | top => exact absurd rfl hT
    | coe n => exact ⟨n, rfl⟩

section

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

omit [IsNoetherianRing R] in
/-- Nakayama: the maximal ideal of a local ring does not saturate a nonzero finite module. -/
private theorem smul_top_ne_top (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Nontrivial M] : maximalIdeal R • (⊤ : Submodule R M) ≠ ⊤ := by
  intro h
  have : (⊤ : Submodule R M) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ (Module.Finite.fg_top) h.ge
      (by simpa using (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top).ge)
  exact top_ne_bot this

omit [IsNoetherianRing R] [IsLocalRing R] in
/-- A multiple of an element of `M` by an element of `I` lies in `I • M`. -/
private theorem smul_mem_smul_top (I : Ideal R) {M : Type*} [AddCommGroup M] [Module R M] {r : R}
    (hr : r ∈ I) (x : M) : r • x ∈ I • (⊤ : Submodule R M) :=
  Submodule.smul_mem_smul hr Submodule.mem_top

/-- The depth of a nonzero finite module over a Noetherian local ring is finite. -/
private theorem depth_ne_top (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Nontrivial M] : Module.depth R (maximalIdeal R) M ≠ ⊤ := by
  intro h
  have hle : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((maximalIdeal R).spanFinrank : WithBot ℕ∞) := by
    calc ((⊤ : ℕ∞) : WithBot ℕ∞) = (Module.depth R (maximalIdeal R) M : WithBot ℕ∞) := by rw [h]
      _ ≤ Module.supportDim R M := Module.depth_le_supportDim R _ M (smul_top_ne_top M)
      _ ≤ ringKrullDim R := Module.supportDim_le_ringKrullDim R M
      _ ≤ ((maximalIdeal R).spanFinrank : WithBot ℕ∞) :=
        ringKrullDim_le_spanFinrank_maximalIdeal R
  rw [WithBot.coe_top, top_le_iff] at hle
  exact absurd hle (not_eq_of_beq_eq_false rfl)

omit [IsNoetherianRing R] [IsLocalRing R] in
/-- Depth is invariant under linear equivalence. -/
private theorem depth_congr (I : Ideal R) {M M₂ : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup M₂] [Module R M₂] (e : M ≃ₗ[R] M₂) :
    Module.depth R I M = Module.depth R I M₂ := by
  have h₁ : I • (⊤ : Submodule R M) = ⊤ → I • (⊤ : Submodule R M₂) = ⊤ := by
    intro h
    have h' : Submodule.map (e : M →ₗ[R] M₂) (I • (⊤ : Submodule R M))
        = I • (⊤ : Submodule R M₂) := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]
    rw [h, Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective] at h'
    exact h'.symm
  have h₂ : I • (⊤ : Submodule R M₂) = ⊤ → I • (⊤ : Submodule R M) = ⊤ := by
    intro h
    have h' : Submodule.map (e.symm : M₂ →ₗ[R] M) (I • (⊤ : Submodule R M₂))
        = I • (⊤ : Submodule R M) := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr e.symm.surjective]
    rw [h, Submodule.map_top, LinearMap.range_eq_top.mpr e.symm.surjective] at h'
    exact h'.symm
  have hset : {rs : List R | (∀ r ∈ rs, r ∈ I) ∧ RingTheory.Sequence.IsRegular M rs}
      = {rs : List R | (∀ r ∈ rs, r ∈ I) ∧ RingTheory.Sequence.IsRegular M₂ rs} := by
    ext rs
    simp only [Set.mem_ofPred_eq, e.isRegular_congr rs]
  unfold Module.depth
  by_cases hc : I • (⊤ : Submodule R M) = ⊤
  · rw [ite_eq_left hc, ite_eq_left (h₁ hc)]
  · rw [ite_eq_right hc, ite_eq_right fun h ↦ hc (h₂ h), hset]

/-- The depth of a nonzero finite free module of finite rank equals the depth of the ring. -/
private theorem depth_pi : ∀ n : ℕ, n ≠ 0 →
    Module.depth R (maximalIdeal R) (Fin n → R) = Module.depth R (maximalIdeal R) R := by
  intro n
  induction n with
  | zero => exact fun h ↦ (h rfl).elim
  | succ m ih =>
    intro _
    obtain rfl | hm := Nat.eq_zero_or_pos m
    · exact depth_congr _ (LinearEquiv.funUnique (Fin 1) R R)
    · have ihm : Module.depth R (maximalIdeal R) (Fin m → R)
          = Module.depth R (maximalIdeal R) R := ih (by lia)
      have e : (Fin (m + 1) → R) ≃ₗ[R] R × (Fin m → R) :=
        { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
          invFun := fun p ↦ Fin.cons p.1 p.2
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := Fin.cons_self_tail
          right_inv := fun p ↦ by ext <;> simp }
      rw [depth_congr _ e]
      have hex := Module.min_depth_le_depth_of_exact (R := R) (maximalIdeal R)
        (N' := R) (N := R × (Fin m → R)) (N'' := (Fin m → R))
        Function.Exact.inl_snd LinearMap.inl_injective LinearMap.snd_surjective
      refine le_antisymm ?_ ?_
      · rcases min_le_iff.mp hex.2.2 with h' | h'
        · exact h'
        · rw [ihm] at h'
          exact absurd ((ENat.add_one_le_iff (depth_ne_top R)).mp h') (lt_irrefl _)
      · simpa only [ihm, min_self] using hex.1

/-- The depth of a nonzero finite free module equals the depth of the ring. -/
private theorem depth_eq_depth_self_of_free (F : Type*) [AddCommGroup F] [Module R F]
    [Module.Free R F] [Module.Finite R F] [Nontrivial F] :
    Module.depth R (maximalIdeal R) F = Module.depth R (maximalIdeal R) R := by
  classical
  obtain ⟨n, ⟨b⟩⟩ : ∃ n : ℕ, Nonempty (Module.Basis (Fin n) R F) :=
    ⟨_, ⟨(Module.Free.chooseBasis R F).reindex (Fintype.equivFin _)⟩⟩
  have hn : n ≠ 0 := by
    rintro rfl
    exact not_subsingleton F b.equivFun.toEquiv.subsingleton
  rw [depth_congr _ b.equivFun, depth_pi n hn]

omit [IsNoetherianRing R] [IsLocalRing R] in
/-- Let `p : P → M` be surjective with `P` projective. If `M` has projective dimension at most
`n + 1`, then `ker p` has projective dimension at most `n`. -/
private theorem hasProjectiveDimensionLE_ker {P M : Type v}
    [AddCommGroup P] [Module R P] [Module.Projective R P] [AddCommGroup M] [Module R M]
    {p : P →ₗ[R] M} (hp : Function.Surjective p) (n : ℕ)
    (h : HasProjectiveDimensionLE (ModuleCat.of R M) (n + 1)) :
    HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker p)) n := by
  exact (shortExact_ker_subtype hp).hasProjectiveDimensionLT_X₃_iff n
    (ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of R P)) |>.mp h

/-- The easy half, in the form the induction on the length of a finite free resolution gives it:
if `N` is nonzero, finite and of projective dimension at most `n`, then
`depth_𝔪(R) ≤ n + depth_𝔪(N)`. -/
private theorem depth_self_le_add_depth [Small.{v} R] (n : ℕ) :
    ∀ (N : Type v) [AddCommGroup N] [Module R N] [Module.Finite R N] [Nontrivial N],
      HasProjectiveDimensionLE (ModuleCat.of R N) n →
        Module.depth R (maximalIdeal R) R ≤ (n : ℕ∞) + Module.depth R (maximalIdeal R) N := by
  induction n with
  | zero =>
    intro N _ _ _ _ h
    have := free_of_hasProjectiveDimensionLE_zero N h
    rw [depth_eq_depth_self_of_free N]
    simp
  | succ m ih =>
    intro N _ _ _ _ h
    obtain ⟨F, _, _, _, _, p, hp⟩ := Module.exists_finite_presentation R N
    have : Nontrivial F := hp.nontrivial
    have hdF : Module.depth R (maximalIdeal R) F = Module.depth R (maximalIdeal R) R :=
      depth_eq_depth_self_of_free _
    have hex := Module.min_depth_le_depth_of_exact (R := R) (maximalIdeal R)
      (N' := LinearMap.ker p) (N := F) (N'' := N)
      p.exact_subtype_ker_map (LinearMap.ker p).injective_subtype hp
    rcases min_le_iff.mp hex.2.1 with h1 | h1
    · rw [hdF] at h1
      exact h1.trans le_add_self
    · rcases subsingleton_or_nontrivial (LinearMap.ker p) with hs | hs
      · have e : F ≃ₗ[R] N := LinearEquiv.ofBijective p
          ⟨LinearMap.ker_eq_bot.mp Submodule.eq_bot_of_subsingleton, hp⟩
        rw [← depth_congr (maximalIdeal R) e, hdF]
        exact le_add_self
      · have : Module.Finite R (LinearMap.ker p) :=
          Module.Finite.of_injective (LinearMap.ker p).subtype (LinearMap.ker p).injective_subtype
        have hK : Module.depth R (maximalIdeal R) (LinearMap.ker p)
            ≤ Module.depth R (maximalIdeal R) N + 1 := tsub_le_iff_right.mp h1
        calc Module.depth R (maximalIdeal R) R
            ≤ (m : ℕ∞) + Module.depth R (maximalIdeal R) (LinearMap.ker p) :=
              ih _ (hasProjectiveDimensionLE_ker hp m h)
          _ ≤ (m : ℕ∞) + (Module.depth R (maximalIdeal R) N + 1) := by gcongr
          _ = ((m + 1 : ℕ) : ℕ∞) + Module.depth R (maximalIdeal R) N := by
            push_cast
            ring

/-- `depth_𝔪(R) ≤ pd_R(N) + depth_𝔪(N)` for a nonzero finite module `N` over a Noetherian local
ring. -/
private theorem depth_self_le_projectiveDimension_add_depth [Small.{v} R] (N : Type v)
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Nontrivial N] :
    (Module.depth R (maximalIdeal R) R : WithBot ℕ∞) ≤
      Module.projectiveDimension R N + (Module.depth R (maximalIdeal R) N : WithBot ℕ∞) := by
  rcases eq_or_ne (Module.projectiveDimension R N) ⊤ with hT | hT
  · rw [hT, ← WithBot.coe_top, ← WithBot.coe_add, top_add]
    exact le_top
  · obtain ⟨e, he⟩ := exists_nat_eq_projectiveDimension N hT
    have hle : HasProjectiveDimensionLE (ModuleCat.of R N) e :=
      (CategoryTheory.projectiveDimension_le_iff _ e).mp (le_of_eq he)
    rw [he]
    exact_mod_cast depth_self_le_add_depth e N hle

end

section

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [Small.{v} R]

/-! ### The reverse inequality -/

/-- `depth_𝔪(M) ≥ n` if and only if `Ext^i(κ, M) = 0` for all `i < n`. -/
@[ega "0 16.4.4" "n ≤ depth iff Ext^i(k",
  sga "2 III 2.2" "special case",
  sga "2 III 2.4" "(3)⇔(4)",
  sga "2 III 3.4" "(1)⇔(3), special case"]
private theorem le_depth_iff_forall_subsingleton_ext (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Nontrivial M] (n : ℕ) :
    (n : ℕ∞) ≤ Module.depth R (maximalIdeal R) M ↔
      ∀ i < n, Subsingleton
        (Abelian.Ext (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))) (ModuleCat.of R M) i) := by
  have hlt : maximalIdeal R • (⊤ : Submodule R M) < ⊤ :=
    lt_of_le_of_ne le_top (smul_top_ne_top M)
  have key : ∀ m : ℕ, (∀ i < m, Subsingleton
      (Abelian.Ext (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))) (ModuleCat.of R M) i)) ↔
      ∃ rs : List R, rs.length = m ∧ (∀ r ∈ rs, r ∈ maximalIdeal R) ∧
        RingTheory.Sequence.IsRegular M rs := fun m ↦
    (ModuleCat.exists_isRegular_tfae (R := R) (maximalIdeal R) m (ModuleCat.of R M) hlt).out 2 4
  refine ⟨fun h i hi ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨ss, hmem, hreg, hlen⟩ :=
      (Module.depth_quotSMulTop_succ_eq_depth_and_exists_isRegular_append
        (maximalIdeal R) M).2 (smul_top_ne_top M) [] (by simp)
        (RingTheory.Sequence.IsRegular.nil R M)
    rw [List.nil_append] at hreg hlen
    have hn : n ≤ ss.length := by
      have h' : (n : ℕ∞) ≤ (ss.length : ℕ∞) := hlen ▸ h
      exact_mod_cast h'
    exact (key ss.length).2 ⟨ss, rfl, hmem, hreg⟩ i (lt_of_lt_of_le hi hn)
  · obtain ⟨rs, hlen, hmem, hreg⟩ := (key n).1 h
    have h' := Module.le_depth_of_isRegular (maximalIdeal R) (M := M) (rs := rs) hmem hreg
    rwa [hlen] at h'

/-- `Ext^{depth_𝔪(M)}(κ, M)` is nonzero: the depth is the *least* index with nonvanishing `Ext`
out of the residue field. -/
private theorem not_subsingleton_ext_depth (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Nontrivial M] (t : ℕ)
    (ht : Module.depth R (maximalIdeal R) M = (t : ℕ∞)) :
    ¬ Subsingleton
      (Abelian.Ext (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))) (ModuleCat.of R M) t) := by
  intro hsub
  have hle : ((t + 1 : ℕ) : ℕ∞) ≤ Module.depth R (maximalIdeal R) M := by
    refine (le_depth_iff_forall_subsingleton_ext M (t + 1)).2 fun i hi ↦ ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact (le_depth_iff_forall_subsingleton_ext M t).1 ht.ge i hlt
    · exact hsub
  rw [ht] at hle
  have : t + 1 ≤ t := by exact_mod_cast hle
  lia

omit [IsNoetherianRing R] [IsLocalRing R] in
/-- Suppose the first map of a short exact sequence `0 → X₁ → X₂ → X₃ → 0` induces the zero map on
`Ext^t(X, -)` and `Ext^t(X, X₁) ≠ 0`. Then `t = s + 1` and `Ext^s(X, X₃) ≠ 0` for some `s`. -/
private theorem exists_ne_zero_ext_of_comp_eq_zero {S : ShortComplex (ModuleCat.{v} R)}
    (hS : S.ShortExact) (X : ModuleCat.{v} R) (t : ℕ)
    (hzero : ∀ x : Abelian.Ext X S.X₁ t, x.comp (Abelian.Ext.mk₀ S.f) (add_zero t) = 0)
    (x : Abelian.Ext X S.X₁ t) (hx : x ≠ 0) :
    ∃ s : ℕ, t = s + 1 ∧ ∃ y : Abelian.Ext X S.X₃ s, y ≠ 0 := by
  match t with
  | 0 =>
    have := hS.mono_f
    exact absurd (Abelian.Ext.postcomp_mk₀_injective_of_mono X S.f
      (a₁ := x) (a₂ := 0) (by simpa using hzero x)) hx
  | s + 1 =>
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁ X hS x (hzero x) rfl
    refine ⟨s, rfl, y, fun hy0 ↦ hx ?_⟩
    rw [← hy, hy0]
    simp

omit [IsNoetherianRing R] [IsLocalRing R] [Small.{v} R] in
/-- A map out of a finite free module whose image lies in `I • F` lies in `I • Hom(K, F)`. -/
private theorem mem_smul_top_of_range_le_smul_top {I : Ideal R} {K F : Type*} [AddCommGroup K]
    [Module R K] [AddCommGroup F] [Module R F] [Module.Free R K] [Module.Finite R K]
    (φ : K →ₗ[R] F) (hφ : LinearMap.range φ ≤ I • (⊤ : Submodule R F)) :
    φ ∈ I • (⊤ : Submodule R (K →ₗ[R] F)) := by
  classical
  obtain ⟨n, ⟨b⟩⟩ : ∃ n : ℕ, Nonempty (Module.Basis (Fin n) R K) :=
    ⟨_, ⟨(Module.Free.chooseBasis R K).reindex (Fintype.equivFin _)⟩⟩
  have hrepr : φ = ∑ i, (b.coord i).smulRight (φ (b i)) := by
    refine LinearMap.ext fun k ↦ ?_
    calc φ k = φ (∑ i, b.repr k i • b i) := by rw [b.sum_repr]
      _ = ∑ i, b.repr k i • φ (b i) := by simp only [map_sum, map_smul]
      _ = (∑ i, (b.coord i).smulRight (φ (b i))) k := by
          simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, Module.Basis.coord_apply]
  have hsmulRight : ∀ (i : Fin n) (y : F), y ∈ I • (⊤ : Submodule R F) →
      (b.coord i).smulRight y ∈ I • (⊤ : Submodule R (K →ₗ[R] F)) := by
    intro i y hy
    refine Submodule.smul_induction_on hy (fun r hr z _ ↦ ?_) (fun y₁ y₂ h₁ h₂ ↦ ?_)
    · have h : (b.coord i).smulRight (r • z) = r • (b.coord i).smulRight z := by
        refine LinearMap.ext fun k ↦ ?_
        simp only [LinearMap.smulRight_apply, LinearMap.smul_apply]
        exact smul_comm _ _ _
      rw [h]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · have h : (b.coord i).smulRight (y₁ + y₂)
          = (b.coord i).smulRight y₁ + (b.coord i).smulRight y₂ := by
        refine LinearMap.ext fun k ↦ ?_
        simp [LinearMap.smulRight_apply, smul_add]
      rw [h]
      exact Submodule.add_mem _ h₁ h₂
  rw [hrepr]
  exact Submodule.sum_mem _ fun i _ ↦ hsmulRight i _ (hφ ⟨b i, rfl⟩)

omit [IsNoetherianRing R] in
/-- A map into a finite free module `F` with image in `𝔪 F` induces the zero map on
`Ext^t(κ, -)`. -/
private theorem ext_comp_mk₀_eq_zero_of_range_le_smul_top {K F : Type v} [AddCommGroup K]
    [Module R K] [AddCommGroup F] [Module R F] [Module.Free R K] [Module.Finite R K]
    (φ : K →ₗ[R] F) (hφ : LinearMap.range φ ≤ maximalIdeal R • (⊤ : Submodule R F)) (t : ℕ)
    (x : Abelian.Ext (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))) (ModuleCat.of R K) t) :
    x.comp (Abelian.Ext.mk₀ (ModuleCat.ofHom φ)) (add_zero t) = 0 := by
  have hann : maximalIdeal R ≤ Module.annihilator R (Shrink.{v} (R ⧸ maximalIdeal R)) := by
    rw [(Shrink.linearEquiv R (R ⧸ maximalIdeal R)).annihilator_eq, Ideal.annihilator_quotient]
  have hsmul : ∀ (r : R), r ∈ maximalIdeal R →
      ∀ y : Abelian.Ext (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R)))
        (ModuleCat.of R F) t, r • y = 0 := by
    intro r hr y
    have h := Abelian.Ext.postcomp_smul_id_eq_zero_of_mem_annihilator
      (N := ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))) (M := ModuleCat.of R F)
      (r := r) (hann hr) t
    simpa [Abelian.Ext.mk₀_smul] using congrArg (fun f ↦ (AddCommGrpCat.Hom.hom f) y) h
  have hmem := mem_smul_top_of_range_le_smul_top (I := maximalIdeal R) φ hφ
  refine Submodule.smul_induction_on hmem (fun r hr ψ _ ↦ ?_) (fun ψ₁ ψ₂ h₁ h₂ ↦ ?_)
  · have hof : ModuleCat.ofHom (r • ψ) = r • ModuleCat.ofHom (X := K) (Y := F) ψ := by
      ext k
      simp
    rw [hof, Abelian.Ext.mk₀_smul, Abelian.Ext.comp_smul]
    exact hsmul r hr _
  · have hof : ModuleCat.ofHom (ψ₁ + ψ₂)
        = ModuleCat.ofHom (X := K) (Y := F) ψ₁ + ModuleCat.ofHom ψ₂ := by
      ext k
      simp
    rw [hof, Abelian.Ext.mk₀_add, Abelian.Ext.comp_add, h₁, h₂, add_zero]

omit [IsNoetherianRing R] in
/-- A finite module over a local ring is a quotient of a finite free module `F` by a submodule of
`𝔪 F`. -/
private theorem exists_surjective_ker_le_smul_top (N : Type v) [AddCommGroup N] [Module R N]
    [Module.Finite R N] :
    ∃ (m : ℕ) (p : Shrink.{v} (Fin m → R) →ₗ[R] N), Function.Surjective p ∧
      LinearMap.ker p ≤ maximalIdeal R • (⊤ : Submodule R (Shrink.{v} (Fin m → R))) := by
  let c := Module.finBasis (ResidueField R) (TensorProduct R (ResidueField R) N)
  choose f hf using fun i ↦ TensorProduct.mk_surjective R N _ residue_surjective (c i)
  let b := Module.Basis.ofEquivFun (Shrink.linearEquiv.{v} R
    (Fin (Module.finrank (ResidueField R) (TensorProduct R (ResidueField R) N)) → R))
  refine ⟨_, b.constr ℕ f, ?_, fun x hx ↦ ?_⟩
  · rw [← LinearMap.range_eq_top, Module.Basis.constr_range]
    exact IsLocalRing.span_eq_top_of_tmul_eq_basis f c hf
  have h : ∑ i, residue R (b.repr x i) • c i = 0 := by
    have hx := congrArg (TensorProduct.mk R (ResidueField R) N 1) (LinearMap.mem_ker.mp hx)
    rw [Module.Basis.constr_apply_fintype, map_sum, map_zero] at hx
    rw [← hx]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hf, Module.Basis.equivFun_apply]
    exact algebraMap_smul (ResidueField R) (b.repr x i) (c i)
  rw [← b.sum_repr x]
  exact Submodule.sum_mem _ fun i _ ↦ smul_mem_smul_top _
    ((residue_eq_zero_iff _).mp (Fintype.linearIndependent_iff.mp c.linearIndependent _ h i)) (b i)

omit [IsNoetherianRing R] [IsLocalRing R] [Small.{v} R] in
/-- Let `p : P → M` be surjective with `P` projective. If `ker p` has projective dimension at most
`n`, then `M` has projective dimension at most `n + 1`. -/
private theorem hasProjectiveDimensionLE_of_ker {P M : Type v}
    [AddCommGroup P] [Module R P] [Module.Projective R P] [AddCommGroup M] [Module R M]
    {p : P →ₗ[R] M} (hp : Function.Surjective p) (n : ℕ)
    (h : HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker p)) n) :
    HasProjectiveDimensionLE (ModuleCat.of R M) (n + 1) := by
  exact (shortExact_ker_subtype hp).hasProjectiveDimensionLT_X₃_iff n
    (ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of R P)) |>.mpr h

omit [IsNoetherianRing R] [IsLocalRing R] [Small.{v} R] in
/-- Let `p : P → N` be surjective with `P` projective. If `N` has projective dimension `e + 1`, then
`ker p` is nonzero and has projective dimension `e`. -/
private theorem nontrivial_and_projectiveDimension_ker_eq {P N : Type v}
    [AddCommGroup P] [Module R P] [Module.Projective R P] [AddCommGroup N] [Module R N]
    {p : P →ₗ[R] N} (hp : Function.Surjective p) {e : ℕ}
    (he : Module.projectiveDimension R N = ((e + 1 : ℕ) : WithBot ℕ∞)) :
    Nontrivial (LinearMap.ker p) ∧ Module.projectiveDimension R (LinearMap.ker p) = e := by
  have hn : Nontrivial (LinearMap.ker p) := by
    refine Submodule.nontrivial_iff_ne_bot.mpr fun h ↦ ?_
    have : Module.Projective R N :=
      .of_equiv (LinearEquiv.ofBijective p ⟨LinearMap.ker_eq_bot.mp h, hp⟩)
    have h₀ := (CategoryTheory.projectiveDimension_le_iff (ModuleCat.of R N) 0).mpr
      (have := ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of R N); inferInstance)
    exact absurd (he.symm.trans_le h₀) (by simp)
  have hle : Module.projectiveDimension R (LinearMap.ker p) ≤ (e : WithBot ℕ∞) :=
    (CategoryTheory.projectiveDimension_le_iff _ e).mpr (hasProjectiveDimensionLE_ker hp e
      ((CategoryTheory.projectiveDimension_le_iff _ (e + 1)).mp he.le))
  obtain ⟨j, hj⟩ := exists_nat_eq_projectiveDimension (LinearMap.ker p)
    (ne_top_of_le_ne_top (by rw [← WithBot.coe_top]; exact_mod_cast ENat.natCast_ne_top e) hle)
  refine ⟨hn, hle.antisymm ?_⟩
  have h := (CategoryTheory.projectiveDimension_le_iff _ (j + 1)).mpr
    (hasProjectiveDimensionLE_of_ker hp j
      ((CategoryTheory.projectiveDimension_le_iff _ j).mp hj.le))
  have : e + 1 ≤ j + 1 := by exact_mod_cast he.symm.trans_le h
  rw [hj]
  exact_mod_cast Nat.le_of_succ_le_succ this

/-- Let `p : F → N` be surjective with `F` finite free, `N` finite and nonzero, and
`K = ker p` nonzero and contained in `𝔪 F`. If `depth K < depth R` or `K` is free, then
`depth N + 1 ≤ depth K`. -/
private theorem depth_add_one_le_depth_ker {F N : Type v} [AddCommGroup F] [Module R F]
    [Module.Finite R F] [Module.Free R F] [AddCommGroup N] [Module R N] [Module.Finite R N]
    [Nontrivial N] {p : F →ₗ[R] N} (hp : Function.Surjective p) [Nontrivial (LinearMap.ker p)]
    (hker : LinearMap.ker p ≤ maximalIdeal R • ⊤)
    (h : Module.depth R (maximalIdeal R) (LinearMap.ker p) < Module.depth R (maximalIdeal R) R ∨
      Module.Free R (LinearMap.ker p)) :
    Module.depth R (maximalIdeal R) N + 1 ≤ Module.depth R (maximalIdeal R) (LinearMap.ker p) := by
  have : Module.Finite R (LinearMap.ker p) := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have : Nontrivial F := hp.nontrivial
  obtain ⟨t, ht⟩ : ∃ t : ℕ, Module.depth R (maximalIdeal R) (LinearMap.ker p) = (t : ℕ∞) :=
    Option.ne_none_iff_exists'.mp (depth_ne_top (LinearMap.ker p))
  have hzero : ∀ x : Abelian.Ext (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R)))
      (ModuleCat.of R (LinearMap.ker p)) t,
      x.comp (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.ker p).subtype)) (add_zero t) = 0 := by
    intro x
    rcases h with h | h
    · have hF : ((t + 1 : ℕ) : ℕ∞) ≤ Module.depth R (maximalIdeal R) F := by
        rw [depth_eq_depth_self_of_free F]
        exact Order.add_one_le_of_lt (ht ▸ h)
      have := (le_depth_iff_forall_subsingleton_ext F (t + 1)).1 hF t t.lt_succ_self
      exact Subsingleton.elim _ _
    · exact ext_comp_mk₀_eq_zero_of_range_le_smul_top (LinearMap.ker p).subtype
        (by rwa [Submodule.range_subtype]) t x
  have := not_subsingleton_iff_nontrivial.mp (not_subsingleton_ext_depth _ t ht)
  obtain ⟨x, hx⟩ := exists_ne (0 : Abelian.Ext (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R)))
    (ModuleCat.of R (LinearMap.ker p)) t)
  obtain ⟨s, hts, y, hy⟩ :=
    exists_ne_zero_ext_of_comp_eq_zero (shortExact_ker_subtype hp) _ t hzero x hx
  rw [ht, hts, Nat.cast_succ]
  gcongr
  by_contra hcon
  have h := (le_depth_iff_forall_subsingleton_ext N (s + 1)).1
    (by exact_mod_cast Order.add_one_le_of_lt (not_le.mp hcon)) s s.lt_succ_self
  exact hy (@Subsingleton.elim _ h _ _)

/-- If `N` is nonzero and finite with `pd_R(N) = e`, then `e + depth_𝔪(N) ≤ depth_𝔪(R)`. -/
private theorem add_depth_le_depth_self (e : ℕ) :
    ∀ (N : Type v) [AddCommGroup N] [Module R N] [Module.Finite R N] [Nontrivial N],
      Module.projectiveDimension R N = (e : WithBot ℕ∞) →
        (e : ℕ∞) + Module.depth R (maximalIdeal R) N ≤ Module.depth R (maximalIdeal R) R := by
  have hfree (N : Type v) [AddCommGroup N] [Module R N] [Module.Finite R N]
      (h : Module.projectiveDimension R N = ((0 : ℕ) : WithBot ℕ∞)) : Module.Free R N :=
    free_of_hasProjectiveDimensionLE_zero N
      ((CategoryTheory.projectiveDimension_le_iff _ 0).mp h.le)
  induction e with
  | zero =>
    intro N _ _ _ _ he
    have := hfree N he
    rw [depth_eq_depth_self_of_free N]
    simp
  | succ e ih =>
    intro N _ _ _ _ he
    obtain ⟨k, p, hp, hker⟩ := exists_surjective_ker_le_smul_top (R := R) N
    have eF : Shrink.{v} (Fin k → R) ≃ₗ[R] (Fin k → R) := Shrink.linearEquiv R (Fin k → R)
    have : Module.Finite R (Shrink.{v} (Fin k → R)) := Module.Finite.equiv eF.symm
    have : Module.Free R (Shrink.{v} (Fin k → R)) := Module.Free.of_equiv eF.symm
    obtain ⟨hn, hK⟩ := nontrivial_and_projectiveDimension_ker_eq hp he
    have : Module.Finite R (LinearMap.ker p) := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    have hIH := ih (LinearMap.ker p) hK
    refine le_trans ?_ hIH
    rw [Nat.cast_succ, add_assoc, add_comm 1]
    gcongr
    refine depth_add_one_le_depth_ker hp hker ?_
    rcases e with _ | e
    · exact .inr (hfree _ hK)
    · refine .inl (lt_of_lt_of_le ?_ hIH)
      obtain ⟨t, ht⟩ : ∃ t : ℕ, Module.depth R (maximalIdeal R) (LinearMap.ker p) = (t : ℕ∞) :=
        Option.ne_none_iff_exists'.mp (depth_ne_top (LinearMap.ker p))
      rw [ht]
      exact_mod_cast (by lia : t < e + 1 + t)

end

/-- **Stacks 090V** (Auslander–Buchsbaum formula). Let `(R, 𝔪)` be a Noetherian local ring and `M` a
nonzero finite `R`-module of finite projective dimension. Then
`pd_R(M) + depth_𝔪(M) = depth_𝔪(R)`. -/
@[stacks 090V,
  ega "0 17.3.4" "more general"]
theorem _root_.Module.projectiveDimension_add_depth_eq_depth_self {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] [Small.{v} R] (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Nontrivial M] (hM : Module.projectiveDimension R M ≠ ⊤) :
    Module.projectiveDimension R M + (Module.depth R (IsLocalRing.maximalIdeal R) M : WithBot ℕ∞) =
      (Module.depth R (IsLocalRing.maximalIdeal R) R : WithBot ℕ∞) := by
  refine le_antisymm ?_ (depth_self_le_projectiveDimension_add_depth M)
  obtain ⟨e, he⟩ := exists_nat_eq_projectiveDimension M hM
  rw [he]
  exact_mod_cast add_depth_le_depth_self e M he

end DCAG.ProjectiveDimension.DepthFormula
