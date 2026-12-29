/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CohenMacaulay/FreeComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Depth.Criteria
public import Mathlib.RingTheory.KrullDimension.Module
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Criteria
public import Preliminaries.CommutativeAlgebra.Serre.Reduced
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.GoodElement
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.DimensionDrop
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.RegularSequenceExtension
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Syzygy
public import Preliminaries.CommutativeAlgebra.Depth.Nakayama
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Free complexes that end in a maximal Cohen–Macaulay module

## Main results

* `Module.IsMaximalCohenMacaulay.exists_composableArrows_exact_free_and_isMaximalCohenMacaulay_left`:
  over a Cohen–Macaulay local ring of dimension `d`, a finite module `M` of depth `e` has an exact
  complex `0 → K → F_{d-e-1} → … → F_0 → M → 0` with `F_i` finite free and `K` maximal
  Cohen–Macaulay.

## References

* [Stacks Project, Tag 00LK](https://stacks.math.columbia.edu/tag/00LK)
* [Stacks Project, Tag 00NE](https://stacks.math.columbia.edu/tag/00NE)
* [Stacks Project, Tag 00NG](https://stacks.math.columbia.edu/tag/00NG)
-/

@[expose] public section

universe u

@[expose] public section

namespace DCAG.CohenMacaulay.SyzygyComplex

open CategoryTheory IsLocalRing

/-! ### Depth and maximal Cohen–Macaulayness -/

section Depth

variable {R : Type*} [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]

variable [IsLocalRing R]

/-- **A nonzero finite module has depth at most the dimension of the ring** (Stacks 00LK):
`depth_𝔪(M) ≤ dim Supp(M) ≤ dim R`. -/
@[ega "IV 5.7.3" "special case"]
private theorem coe_depth_le_ringKrullDim [Module.Finite R M] [Nontrivial M] :
    (Module.depth R (maximalIdeal R) M : WithBot ℕ∞) ≤ ringKrullDim R :=
  (Module.depth_le_supportDim R _ M (Module.maximalIdeal_smul_top_ne_top M)).trans
    (Module.supportDim_le_ringKrullDim R M)

/-- The depth of a nonzero finite module over a local ring of dimension `d` is at most `d`. -/
@[ega "IV 5.7.3" "special case"]
private theorem depth_le_of_ringKrullDim_eq {d : ℕ} (hd : ringKrullDim R = d)
    [Module.Finite R M] [Nontrivial M] : Module.depth R (maximalIdeal R) M ≤ (d : ℕ∞) := by
  exact_mod_cast (coe_depth_le_ringKrullDim M).trans_eq hd

/-- **A nonzero finite module whose depth reaches `dim R` is maximal Cohen–Macaulay.** By the
previous bound its depth is then exactly `dim R`, which is the definition (tag 00NF). -/
private theorem isMaximalCohenMacaulay_of_le_depth {d : ℕ} (hd : ringKrullDim R = d)
    [Module.Finite R M] [Nontrivial M] (h : (d : ℕ∞) ≤ Module.depth R (maximalIdeal R) M) :
    Module.IsMaximalCohenMacaulay R M := by
  have hdepth : Module.depth R (maximalIdeal R) M = (d : ℕ∞) :=
    le_antisymm (depth_le_of_ringKrullDim_eq M hd) h
  change ((Module.depth R (maximalIdeal R) M : ℕ∞) : WithBot ℕ∞) = ringKrullDim R
  rw [hdepth, hd]
  norm_cast

/-- **A maximal Cohen–Macaulay module has maximal depth** among the nonzero finite ones: its
depth is `dim R`, which by Stacks 00LK no depth exceeds. -/
private theorem depth_le_depth_of_isMaximalCohenMacaulay [Module.Finite R M] [Nontrivial M]
    (N : Type*) [AddCommGroup N] [Module R N] (hN : Module.IsMaximalCohenMacaulay R N) :
    Module.depth R (maximalIdeal R) M ≤ Module.depth R (maximalIdeal R) N :=
  WithBot.coe_le_coe.mp ((coe_depth_le_ringKrullDim M).trans_eq hN.symm)

/-- **The inductive step for the depth of the left end of the complex.** Let
`0 → K → F → N → 0` be exact with `F` finite free, `N` nonzero and `K` nonzero finite, over a
Noetherian local Cohen–Macaulay ring. If the depth of `N` exceeds that of `M` by at least `k`,
then the depth of `K` exceeds it by at least `k + 1`, by Stacks 00NE — unless `K` is maximal
Cohen–Macaulay, which is also the outcome when `N` already is: a maximal Cohen–Macaulay module
has maximal depth, so Stacks 00NE cannot then produce a jump. -/
private theorem depth_add_le_depth_or_isMaximalCohenMacaulay [IsNoetherianRing R]
    (hR : Module.IsMaximalCohenMacaulay R R) {k : ℕ∞} {K F N : Type*} [AddCommGroup K]
    [Module R K] [Module.Finite R K] [Nontrivial K] [AddCommGroup F] [Module R F]
    [Module.Free R F] [Module.Finite R F] [AddCommGroup N] [Module R N] [Nontrivial N]
    {f : K →ₗ[R] F} {g : F →ₗ[R] N} (h : Function.Exact f g) (hf : Function.Injective f)
    (hg : Function.Surjective g)
    (hN : Module.depth R (maximalIdeal R) M + k ≤ Module.depth R (maximalIdeal R) N ∨
      Module.IsMaximalCohenMacaulay R N) :
    Module.depth R (maximalIdeal R) M + (k + 1) ≤ Module.depth R (maximalIdeal R) K ∨
      Module.IsMaximalCohenMacaulay R K := by
  rcases Module.IsMaximalCohenMacaulay.depth_lt_depth_or_isMaximalCohenMacaulay_of_exact hR h hf hg
    with hlt | ⟨hK, -⟩
  · refine hN.imp (fun hle => ?_) fun hN => absurd hlt (not_lt.2 ?_)
    · rw [← add_assoc]
      exact (Order.add_one_le_of_lt hlt).trans' (by gcongr)
    · exact depth_le_depth_of_isMaximalCohenMacaulay K N hN
  · exact Or.inr hK

end Depth

/-! ### Complexes of modules -/

section Complex

variable {R : Type u} [CommRing R]

/-- A pair of composable maps of modules whose range and kernel agree composes to zero. -/
private theorem comp_eq_zero_of_range_eq_ker {K F N : ModuleCat.{u} R} (f : K ⟶ F) (g : F ⟶ N)
    (h : LinearMap.range f.hom = LinearMap.ker g.hom) : f ≫ g = 0 :=
  (ShortComplex.moduleCatMkOfKerLERange f g h.le).zero

/-- **A pair of maps with `range f = ker g` is an exact complex of length two.** -/
private theorem exact_mk₂_of_range_eq_ker {K F N : ModuleCat.{u} R} (f : K ⟶ F) (g : F ⟶ N)
    (h : LinearMap.range f.hom = LinearMap.ker g.hom) : (ComposableArrows.mk₂ f g).Exact :=
  ComposableArrows.exact₂_mk _ (comp_eq_zero_of_range_eq_ker f g h)
    ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).2 h)

/-- **A finite module has a finite free cover with nonzero kernel.** For `R` a nonzero Noetherian
ring and `M` a finite `R`-module there is a short exact sequence `0 → K → F → M → 0` with `F`
finite free and `K` finite and *nonzero*: take for `F` the non-minimal cover `R^n × R`. -/
private theorem exists_syzygy [IsNoetherianRing R] [Nontrivial R] (M : ModuleCat.{u} R)
    [Module.Finite R M] :
    ∃ (F K : ModuleCat.{u} R) (f : K ⟶ F) (p : F ⟶ M),
      Module.Free R F ∧ Module.Finite R F ∧ Module.Finite R K ∧ Nontrivial K ∧
      Function.Injective f ∧ Function.Surjective p ∧
      LinearMap.range f.hom = LinearMap.ker p.hom := by
  obtain ⟨n, φ, hφ⟩ := Module.Finite.exists_fin' R M
  set ψ : ((Fin n → R) × R) →ₗ[R] M := φ ∘ₗ LinearMap.fst R (Fin n → R) R with hψ
  refine ⟨ModuleCat.of R ((Fin n → R) × R), ModuleCat.of R (LinearMap.ker ψ),
    ModuleCat.ofHom (LinearMap.ker ψ).subtype, ModuleCat.ofHom ψ, inferInstance, inferInstance,
    Module.Finite.of_injective (LinearMap.ker ψ).subtype (Submodule.subtype_injective _),
    ⟨⟨⟨(0, 1), by simp [hψ]⟩, 0, by simp⟩⟩, Submodule.subtype_injective _, ?_, by simp [hψ]⟩
  intro x
  obtain ⟨y, hy⟩ := hφ x
  exact ⟨(y, 0), hy⟩

/-- **A syzygy complex over `M`:** an exact complex `0 → K → F_{n-1} → ⋯ → F₀ → M → 0` of finite
`R`-modules whose terms other than the leftmost one `K` are free. It is spelled as in Mathlib's
`CategoryTheory.ShortComplex.ShortExact`, of which it is the case `n = 1`: exactness at the
interior terms is `S.Exact`, while the source's `0 →` and `→ 0` are `Mono (S.map' 0 1)` and
`Epi (S.map' n (n + 1))`. The conjunction of the projections below is the conclusion of
Stacks 00NG. -/
private structure IsSyzygyComplex (M : ModuleCat.{u} R) {n : ℕ}
    (S : ComposableArrows (ModuleCat.{u} R) (n + 1)) : Prop where
  /-- The complex ends in `M`, on the nose. -/
  right : S.right = M
  /-- The complex is exact at its interior terms. -/
  exact : S.Exact
  /-- The complex is exact at its leftmost term, i.e. `0 → K` is exact. -/
  mono : Mono (S.map' 0 1)
  /-- The complex is exact at `M`, i.e. `M → 0` is exact. -/
  epi : Epi (S.map' n (n + 1))
  /-- Every term of the complex is a finite `R`-module. -/
  finite : ∀ i, Module.Finite R (S.obj i)
  /-- Every term of the complex other than the leftmost one is free. -/
  free : ∀ (i : ℕ) (_ : i < n), Module.Free R (S.obj' (i + 1))

variable {M : ModuleCat.{u} R} {n : ℕ}

/-- The leftmost term of a syzygy complex is a finite module. -/
private theorem IsSyzygyComplex.finite_left {S : ComposableArrows (ModuleCat.{u} R) (n + 1)}
    (hS : IsSyzygyComplex M S) : Module.Finite R S.left := hS.finite ⟨0, by omega⟩

/-- **A syzygy of `M` is a syzygy complex of length two over `M`:** the two-term complex attached
to a short exact sequence `0 → K → F → M → 0` with `F` finite free and `K` finite. -/
private theorem isSyzygyComplex_mk₂ [Module.Finite R M] {F K : ModuleCat.{u} R}
    (hFfree : Module.Free R F) (hFfin : Module.Finite R F) (hKfin : Module.Finite R K)
    (f : K ⟶ F) (p : F ⟶ M) (hf : Function.Injective f) (hp : Function.Surjective p)
    (hfp : LinearMap.range f.hom = LinearMap.ker p.hom) :
    IsSyzygyComplex M (ComposableArrows.mk₂ f p) := by
  refine ⟨rfl, exact_mk₂_of_range_eq_ker f p hfp, (ModuleCat.mono_iff_injective f).2 hf,
    (ModuleCat.epi_iff_surjective p).2 hp, ?_, ?_⟩
  · intro i
    fin_cases i <;> assumption
  · intro i hi
    match i, hi with
    | 0, _ => exact hFfree

/-- **Splicing a syzygy into the left end of a syzygy complex.** Given a syzygy complex
`0 → N → F_n → ⋯ → F₀ → M → 0` with `N` at the left end and a short exact sequence
`0 → K → F → N → 0` with `F` finite free and `K` finite, the complex
`0 → K → F → F_n → ⋯ → F₀ → M → 0` obtained by replacing `N` by `F` and adding `K` at the left is
again a syzygy complex over `M`; it has one more free term and left end `K`. -/
private theorem IsSyzygyComplex.precomp {S : ComposableArrows (ModuleCat.{u} R) (n + 2)}
    (hS : IsSyzygyComplex M S) {F K : ModuleCat.{u} R} (hFfree : Module.Free R F)
    (hFfin : Module.Finite R F) (hKfin : Module.Finite R K) (f : K ⟶ F) (p : F ⟶ S.left)
    (hf : Function.Injective f) (hp : Function.Surjective p)
    (hfp : LinearMap.range f.hom = LinearMap.ker p.hom) :
    IsSyzygyComplex M ((S.δ₀.precomp (p ≫ S.map' 0 1)).precomp f) := by
  set g : F ⟶ S.obj' 1 := p ≫ S.map' 0 1 with hg
  have hkerg : LinearMap.ker g.hom = LinearMap.ker p.hom := by
    rw [hg, ModuleCat.hom_comp, LinearMap.ker_comp_of_ker_eq_bot _
      (LinearMap.ker_eq_bot.2 ((ModuleCat.mono_iff_injective _).1 hS.mono))]
  have hrangeg : LinearMap.range g.hom = LinearMap.ker (S.map' 1 2).hom := by
    rw [hg, ModuleCat.hom_comp, LinearMap.range_comp, LinearMap.range_eq_top.2 hp,
      Submodule.map_top]
    exact (hS.exact.exact' 0 1 2).moduleCat_range_eq_ker
  refine ⟨hS.right, ?_, (ModuleCat.mono_iff_injective f).2 hf, hS.epi, ?_, ?_⟩
  · refine ComposableArrows.exact_of_δ₀ (exact_mk₂_of_range_eq_ker f g (hfp.trans hkerg.symm)) ?_
    exact ComposableArrows.exact_of_δ₀ (exact_mk₂_of_range_eq_ker g _ hrangeg) hS.exact.δ₀
  · rintro ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact hKfin
    | 1, _ => exact hFfin
    | (j + 2), hj => exact hS.finite ⟨j + 1, by omega⟩
  · intro i hi
    match i, hi with
    | 0, _ => exact hFfree
    | (j + 1), hj => exact hS.free j (by omega)

end Complex

/-! ### The iterated syzygy complex -/

section Iterate

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  (hR : Module.IsMaximalCohenMacaulay R R) (M : ModuleCat.{u} R) [Module.Finite R M]

include hR

/-- **The iterated syzygy complex.** Over a Noetherian local Cohen–Macaulay ring, a nonzero
finite module `M` fits, for every `n`, in a syzygy complex `0 → K → F_n → ⋯ → F₀ → M → 0` with
`K` nonzero, such that either the depth of `K` exceeds `depth_𝔪(M)` by at least `n + 1`, or `K`
is maximal Cohen–Macaulay. -/
private theorem exists_composableArrows_aux [Nontrivial M] (n : ℕ) :
    ∃ S : ComposableArrows (ModuleCat.{u} R) (n + 2),
      IsSyzygyComplex M S ∧ Nontrivial S.left ∧
        (Module.depth R (maximalIdeal R) M + ((n : ℕ∞) + 1) ≤
            Module.depth R (maximalIdeal R) S.left ∨
          Module.IsMaximalCohenMacaulay R S.left) := by
  induction n with
  | zero =>
      obtain ⟨F, K, f, p, hFfree, hFfin, hKfin, hKnt, hf, hp, hker⟩ := exists_syzygy M
      refine ⟨_, isSyzygyComplex_mk₂ hFfree hFfin hKfin f p hf hp hker, hKnt, ?_⟩
      simpa using depth_add_le_depth_or_isMaximalCohenMacaulay (M : Type u) hR (k := 0)
        (LinearMap.exact_iff.2 hker.symm) hf hp (Or.inl (by simp))
  | succ n ih =>
      obtain ⟨S, hS, hnt, hdepth⟩ := ih
      have := hS.finite_left
      obtain ⟨F, K, f, p, hFfree, hFfin, hKfin, hKnt, hf, hp, hker⟩ := exists_syzygy S.left
      refine ⟨_, hS.precomp hFfree hFfin hKfin f p hf hp hker, hKnt, ?_⟩
      push_cast
      exact depth_add_le_depth_or_isMaximalCohenMacaulay (M : Type u) hR (K := (K : Type u))
        (LinearMap.exact_iff.2 hker.symm) hf hp hdepth

/-- **Syzygy complexes with a maximal Cohen–Macaulay left end, with the length as a parameter.**
The form of Stacks 00NG in which the number `k` of free terms is any natural number with
`d ≤ e + k`, the case `k = d - e` being Stacks 00NG itself. -/
private theorem exists_composableArrows_of_le_add {d e k : ℕ} (hd : ringKrullDim R = d)
    (he : Module.depth R (maximalIdeal R) M = e) (hk : d ≤ e + k) :
    ∃ S : ComposableArrows (ModuleCat.{u} R) (k + 1),
      IsSyzygyComplex M S ∧ Module.IsMaximalCohenMacaulay R S.left := by
  -- `M` is nonzero, its depth being the natural number `e` rather than `∞`.
  have : Nontrivial (M : Type u) := by
    rcases subsingleton_or_nontrivial (M : Type u) with h | h
    · exact absurd (he.symm.trans (Module.depth_eq_top_of_subsingleton _)) (ENat.natCast_ne_top e)
    · exact h
  rcases k with _ | m
  · -- `d ≤ e`: the complex is `M --𝟙--> M`, and `M` itself is maximal Cohen–Macaulay.
    have hMcm : Module.IsMaximalCohenMacaulay R (M : Type u) :=
      isMaximalCohenMacaulay_of_le_depth _ hd (by rw [he]; exact_mod_cast show d ≤ e by omega)
    refine ⟨ComposableArrows.mk₁ (𝟙 M),
      ⟨rfl, ComposableArrows.exact₁ _, inferInstanceAs (Mono (𝟙 M)), inferInstanceAs (Epi (𝟙 M)),
        ?_, fun i hi => absurd hi (by omega)⟩, hMcm⟩
    intro i
    fin_cases i <;> assumption
  · -- `d ≤ e + (m + 1)`: after `m + 1` syzygies the depth of the left end has reached `d`.
    obtain ⟨S, hS, hnt, hdepth⟩ := exists_composableArrows_aux hR M m
    have := hS.finite_left
    refine ⟨S, hS, hdepth.elim (fun hle => ?_) id⟩
    exact isMaximalCohenMacaulay_of_le_depth (S.left : Type u) hd
      (le_trans (by exact_mod_cast hk) (he ▸ hle))

end Iterate

/-- **Finite free complexes with a maximal Cohen–Macaulay kernel.** Let `(R, 𝔪)` be a Noetherian
local Cohen–Macaulay ring, that is `depth_𝔪(R) = dim R`, of dimension `d`, and let `M` be a
finite `R`-module of depth `e`. Then there is an exact complex

  `0 → K → F_{d-e-1} → ⋯ → F₀ → M → 0`

of `R`-modules with the `d - e` modules `Fᵢ` finite free and `K` maximal Cohen–Macaulay. The
complex is a `ComposableArrows (ModuleCat R) (d - e + 1)` with rightmost object `M`, whose
exactness at the interior objects `Fᵢ` is `S.Exact` and whose outer two exactness conditions are
`Mono (S.map' 0 1)` and `Epi (S.map' (d - e) (d - e + 1))`; the module `K` is its leftmost
object `S.left`. -/
@[stacks 00NG "Cohen-Macaulayness of the Noetherian local ring `R` is
`Module.IsMaximalCohenMacaulay R R`, i.e. `depth_𝔪(R) = dim R` (Definition 00N8); the complex is a
`ComposableArrows (ModuleCat R) (d - e + 1)` whose rightmost object is `M`, its interior exactness
being `Exact` and the outer two conditions `Mono` and `Epi` as in `ShortComplex.ShortExact`."]
public theorem
    _root_.Module.IsMaximalCohenMacaulay.exists_composableArrows_exact_free_and_isMaximalCohenMacaulay_left
      {R : Type u}
    [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (hR : Module.IsMaximalCohenMacaulay R R)
    (M : ModuleCat.{u} R) [Module.Finite R M] {d e : ℕ} (hd : ringKrullDim R = d)
    (he : Module.depth R (maximalIdeal R) M = e) :
    ∃ S : ComposableArrows (ModuleCat.{u} R) (d - e + 1),
      S.right = M ∧ S.Exact ∧ Mono (S.map' 0 1) ∧ Epi (S.map' (d - e) (d - e + 1)) ∧
        (∀ i, Module.Finite R (S.obj i)) ∧
        (∀ (i : ℕ) (hi : i < d - e), Module.Free R (S.obj' (i + 1))) ∧
        Module.IsMaximalCohenMacaulay R S.left := by
  obtain ⟨S, hS, hleft⟩ := exists_composableArrows_of_le_add (k := d - e) hR M hd he (by omega)
  exact ⟨S, hS.right, hS.exact, hS.mono, hS.epi, hS.finite, hS.free, hleft⟩

end DCAG.CohenMacaulay.SyzygyComplex

end

open CategoryTheory IsLocalRing

namespace Module.IsMaximalCohenMacaulay

end Module.IsMaximalCohenMacaulay
