/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CohenMacaulay/Syzygy.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Depth.Dimension
public import Preliminaries.CommutativeAlgebra.Depth.ShortExact
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.Depth.Nakayama
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Syzygies over a Cohen–Macaulay local ring

## Main results

* `Module.IsMaximalCohenMacaulay.depth_lt_depth_or_isMaximalCohenMacaulay_of_exact`: let
  `0 → K → F → M → 0` be exact with `F` finite free and `M ≠ 0`, over a Cohen–Macaulay local ring.
  Then `depth(M) < depth(K)`, or `K` and `M` are both maximal Cohen–Macaulay.

## References

* [Stacks Project, Tag 00LK](https://stacks.math.columbia.edu/tag/00LK)
* [Stacks Project, Tag 00LX](https://stacks.math.columbia.edu/tag/00LX)
* [Stacks Project, Tag 00NE](https://stacks.math.columbia.edu/tag/00NE)
-/

@[expose] public section

@[expose] public section

namespace DCAG.CohenMacaulay.SyzygyDepth

open IsLocalRing

section Depth

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- The depth of a product is at least the minimum of the depths: the first inequality of
Stacks 00LX for the split short exact sequence `0 → M → M × N → N → 0`. -/
private theorem min_depth_le_depth_prod [IsNoetherianRing R] (M N : Type*) [AddCommGroup M]
    [Module R M] [Module.Finite R M] [AddCommGroup N] [Module R N] [Module.Finite R N] :
    min (Module.depth R I M) (Module.depth R I N) ≤ Module.depth R I (M × N) :=
  (Module.min_depth_le_depth_of_exact I (f := LinearMap.inl R M N) (g := LinearMap.snd R M N)
    Function.Exact.inl_snd LinearMap.inl_injective LinearMap.snd_surjective).1

/-- `depth_I(R) ≤ depth_I(R^n)` for every `n`, by induction along
`(Fin (n + 1) → R) ≃ R × (Fin n → R)`. -/
private theorem depth_le_depth_pi_fin [IsNoetherianRing R] (n : ℕ) :
    Module.depth R I R ≤ Module.depth R I (Fin n → R) := by
  induction n with
  | zero =>
      have : Subsingleton (Fin 0 → R) := ⟨fun a b => funext fun i => i.elim0⟩
      exact le_top.trans (Module.depth_eq_top_of_subsingleton I).ge
  | succ n ih =>
      rw [← Module.depth_eq_depth_of_linearEquiv I
        (Fin.consLinearEquiv R (fun _ : Fin (n + 1) => R))]
      exact (le_min le_rfl ih).trans (min_depth_le_depth_prod I R (Fin n → R))

/-- **A finite free module has depth at least that of the ring.** For `R` Noetherian, `I` an
ideal of `R` and `F` a finite free `R`-module, `depth_I(R) ≤ depth_I(F)`. Over a
Cohen–Macaulay local ring and for `I = 𝔪` this says `dim R ≤ depth_𝔪(F)`. -/
@[sga "2 X 2.1" "inequality depth O_{U"]
private theorem depth_le_depth_of_free [IsNoetherianRing R] (F : Type*) [AddCommGroup F]
    [Module R F] [Module.Free R F] [Module.Finite R F] :
    Module.depth R I R ≤ Module.depth R I F := by
  classical
  have e : F ≃ₗ[R] (Fin (Fintype.card (Module.Free.ChooseBasisIndex R F)) → R) :=
    (Module.Free.chooseBasis R F).equivFun.trans
      (LinearEquiv.piCongrLeft' R _ (Fintype.equivFin _))
  rw [Module.depth_eq_depth_of_linearEquiv I e]
  exact depth_le_depth_pi_fin I _

end Depth

section Local

variable {R : Type*} [CommRing R] [IsLocalRing R]
  (hR : Module.IsMaximalCohenMacaulay R R) (M : Type*) [AddCommGroup M] [Module R M]

include hR in
/-- Cohen–Macaulayness of the ring, spelled as the equality of `depth_𝔪(R)` with `dim R` in
`WithBot ℕ∞`, where both comparisons of the argument take place. -/
private theorem coe_depth_eq_ringKrullDim :
    ((Module.depth R (maximalIdeal R) R : ℕ∞) : WithBot ℕ∞) = ringKrullDim R := hR

include hR in
/-- Over a local Cohen–Macaulay ring, a nonzero finite module has depth at most that of the
ring: `depth_𝔪(M) ≤ dim Supp(M) ≤ dim R = depth_𝔪(R)` by Stacks 00LK. -/
private theorem depth_le_depth_ring [Module.Finite R M] [Nontrivial M] :
    Module.depth R (maximalIdeal R) M ≤ Module.depth R (maximalIdeal R) R :=
  WithBot.coe_le_coe.mp <|
    ((Module.depth_le_supportDim R _ M (Module.maximalIdeal_smul_top_ne_top M)).trans
      (Module.supportDim_le_ringKrullDim R M)).trans_eq (coe_depth_eq_ringKrullDim hR).symm

include hR in
/-- The previous inequality without the nonvanishing hypothesis: a finite module over a local
Cohen–Macaulay ring has depth at most `depth_𝔪(R)`, except that the zero module has depth `∞`. -/
private theorem depth_le_depth_ring_or_eq_top [Module.Finite R M] :
    Module.depth R (maximalIdeal R) M ≤ Module.depth R (maximalIdeal R) R ∨
      Module.depth R (maximalIdeal R) M = ⊤ := by
  rcases subsingleton_or_nontrivial M with _ | _
  · exact Or.inr (Module.depth_eq_top_of_subsingleton _)
  · exact Or.inl (depth_le_depth_ring hR M)

include hR in
/-- A finite module whose depth is that of the ring is maximal Cohen–Macaulay, the ring being
Cohen–Macaulay. -/
private theorem isMaximalCohenMacaulay_of_depth_eq
    (h : Module.depth R (maximalIdeal R) M = Module.depth R (maximalIdeal R) R) :
    Module.IsMaximalCohenMacaulay R M := by
  change ((Module.depth R (maximalIdeal R) M : ℕ∞) : WithBot ℕ∞) = ringKrullDim R
  rw [h]
  exact coe_depth_eq_ringKrullDim hR

include hR in
/-- The depth of a Noetherian local Cohen–Macaulay ring is finite, because its Krull dimension
is. -/
private theorem depth_ne_top [IsNoetherianRing R] :
    Module.depth R (maximalIdeal R) R ≠ ⊤ := fun h => by
  refine ringKrullDim_ne_top (R := R) ?_
  rw [← coe_depth_eq_ringKrullDim hR, h]
  simp

end Local

/-- **The dichotomy of Stacks 00NE, as arithmetic in `ℕ∞`.** Read `a = depth_𝔪(M)`,
`b = depth_𝔪(F)`, `c = depth_𝔪(K)` and `d = depth_𝔪(R) = dim R`: from `a ≤ d ≤ b`, the
finiteness of `d`, the third inequality `min {b, a + 1} ≤ c` of Stacks 00LX and the bound on `c`
of Stacks 00LK, either `c` jumps above `a` or both `a` and `c` are equal to `d`. -/
private theorem lt_or_eq_and_eq_of_min_add_one_le {a b c d : ℕ∞} (hd : d ≠ ⊤) (had : a ≤ d)
    (hdb : d ≤ b) (hmin : min b (a + 1) ≤ c) (hc : c ≤ d ∨ c = ⊤) :
    a < c ∨ (c = d ∧ a = d) := by
  rcases had.lt_or_eq with hlt | rfl
  · -- `a < d`: the minimum is `a + 1`, and `a < a + 1` since `a ≠ ⊤`.
    refine Or.inl (lt_of_lt_of_le ?_
      ((le_min ((Order.add_one_le_of_lt hlt).trans hdb) le_rfl).trans hmin))
    rw [ENat.lt_add_one_iff (ne_top_of_lt hlt)]
  · -- `a = d`: the minimum is at least `d`, so `d ≤ c`, and `c` is either `⊤` or `d`.
    have hac : a ≤ c := (le_min hdb le_self_add).trans hmin
    rcases hc with hc | rfl
    · exact Or.inr ⟨le_antisymm hc hac, rfl⟩
    · exact Or.inl (Ne.lt_top hd)

/-- **Depth of a syzygy module over a Cohen–Macaulay local ring.** Let `(R, 𝔪)` be a Noetherian
local Cohen–Macaulay ring, that is `depth_𝔪(R) = dim R`, let `F` be a finite free `R`-module and
let `0 → K → F → M → 0` be a short exact sequence of `R`-modules, given by `f : K →ₗ[R] F`
injective, `g : F →ₗ[R] M` surjective and `Function.Exact f g`, with `M` nonzero. Then either
`depth_𝔪(M) < depth_𝔪(K)`, or `depth_𝔪(K) = depth_𝔪(M) = dim R`, i.e. both `K` and `M` are
maximal Cohen–Macaulay.

The source states the third alternative as `depth(K) = depth(M) = d` and the middle term as
`R^{⊕n}`, and lists `M = 0` as a first alternative in place of the hypothesis
`[Nontrivial M]`. -/
@[stacks 00NE "Cohen-Macaulayness of the Noetherian local ring `R` is
`Module.IsMaximalCohenMacaulay R R`, i.e. `depth_𝔪(R) = dim R` (Definition 00N8); `R^{⊕n}` is an
arbitrary finite free module `F`; the alternative `M = 0` is the hypothesis `[Nontrivial M]`;
and `depth(K) = depth(M) = d` is maximal Cohen-Macaulayness of `K` and of `M`."]
public theorem
    _root_.Module.IsMaximalCohenMacaulay.depth_lt_depth_or_isMaximalCohenMacaulay_of_exact
      {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (hR : Module.IsMaximalCohenMacaulay R R) {K F M : Type*} [AddCommGroup K] [Module R K]
    [AddCommGroup F] [Module R F] [Module.Free R F] [Module.Finite R F] [AddCommGroup M]
    [Module R M] [Nontrivial M] {f : K →ₗ[R] F} {g : F →ₗ[R] M} (h : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) :
    Module.depth R (maximalIdeal R) M < Module.depth R (maximalIdeal R) K ∨
      (Module.IsMaximalCohenMacaulay R K ∧ Module.IsMaximalCohenMacaulay R M) := by
  have : Module.Finite R M := Module.Finite.of_surjective g hg
  have : Module.Finite R K := Module.Finite.of_injective f hf
  -- `depth_𝔪(M) ≤ d ≤ depth_𝔪(F)` and `min {depth_𝔪(F), depth_𝔪(M) + 1} ≤ depth_𝔪(K)`, with
  -- `depth_𝔪(K) ≤ d` unless `K = 0`; the dichotomy is then arithmetic in `ℕ∞`.
  exact (lt_or_eq_and_eq_of_min_add_one_le (depth_ne_top hR) (depth_le_depth_ring hR M)
    (depth_le_depth_of_free _ F) (Module.min_depth_le_depth_of_exact (maximalIdeal R) h hf hg).2.2
    (depth_le_depth_ring_or_eq_top hR K)).imp_right fun hKM =>
      ⟨isMaximalCohenMacaulay_of_depth_eq hR K hKM.1,
        isMaximalCohenMacaulay_of_depth_eq hR M hKM.2⟩

end DCAG.CohenMacaulay.SyzygyDepth

end

open IsLocalRing

namespace Module

end Module
