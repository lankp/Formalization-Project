/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CohenMacaulay/FlatLocalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

import Preliminaries.CommutativeAlgebra.Depth.Dimension
import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.ENatToNat

public import Preliminaries.CommutativeAlgebra.Sequence.BaseChange
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.KrullDimension.IntegralExtension
public import Preliminaries.CommutativeAlgebra.Depth.FlatLocalHom
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.CommutativeAlgebra.Depth.Nakayama
import Preliminaries.CommutativeAlgebra.KrullDimension.QuotientHeight

/-!
# Cohen–Macaulayness along a flat local homomorphism

Let `R → S` be a flat local homomorphism of Noetherian local rings.

## Main results

* `Module.isMaximalCohenMacaulay_self_and_ringKrullDim_eq_of_flat`: if `R` is Cohen–Macaulay and `S`
  is finite over `R` or `dim S ≤ dim R`, then `S` is Cohen–Macaulay and `dim S = dim R`.
* `Module.isMaximalCohenMacaulay_self_iff_of_flat`: `S` is Cohen–Macaulay if and only if `R` and
  `S ⧸ 𝔪_R S` are.

## References

* [Stacks Project, Tag 00LK](https://stacks.math.columbia.edu/tag/00LK)
* [Stacks Project, Tag 00LM](https://stacks.math.columbia.edu/tag/00LM)
* [Stacks Project, Tag 00OK](https://stacks.math.columbia.edu/tag/00OK)
* [Stacks Project, Tag 00ON](https://stacks.math.columbia.edu/tag/00ON)
* [Stacks Project, Tag 00R5](https://stacks.math.columbia.edu/tag/00R5)
* [Stacks Project, Tag 0337](https://stacks.math.columbia.edu/tag/0337)
* [Stacks Project, Tag 045J](https://stacks.math.columbia.edu/tag/045J)
-/

@[expose] public section

namespace DCAG.CohenMacaulay.FlatLocalAscent

open IsLocalRing RingTheory.Sequence

/-- **Depth grows under faithfully flat base change.** Let `S` be a faithfully flat `R`-algebra,
let `f : M →ₗ[R] N` exhibit `N` as the base change of `M` to `S`, and let `J` be an ideal of `S`
containing the image of an ideal `I` of `R`. If `I • M ≠ M` and `J • N ≠ N`, then
`depth_I(M) ≤ depth_J(N)`: an `M`-regular sequence in `I` maps to an `N`-regular sequence in `J`
(Stacks 00LM) of the same length. -/
private theorem depth_le_depth_of_isBaseChange {R S M N : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [Module S N] [IsScalarTower R S N] {f : M →ₗ[R] N} (hf : IsBaseChange S f)
    {I : Ideal R} {J : Ideal S} (hIJ : I.map (algebraMap R S) ≤ J)
    (hI : I • (⊤ : Submodule R M) ≠ ⊤) (hJ : J • (⊤ : Submodule S N) ≠ ⊤) :
    Module.depth R I M ≤ Module.depth S J N := by
  rw [Module.depth, Module.depth, ite_eq_right hI, ite_eq_right hJ]
  refine iSup₂_le fun rs hrs => le_iSup₂_of_le (rs.map (algebraMap R S)) ⟨?_, ?_⟩ (by simp)
  · rintro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact hIJ (Ideal.mem_map_of_mem _ (hrs.1 x hx))
  · exact (isRegular_map_algebraMap_iff_of_faithfullyFlat_of_isBaseChange hf rs).mpr hrs.2

/-- **Depth ascends along a flat local homomorphism.** If `R → S` is a flat local homomorphism of
local rings, then `depth_{𝔪_R}(R) ≤ depth_{𝔪_S}(S)`. Such a homomorphism is faithfully flat, `S`
is the base change of `R` along itself, and `𝔪_R` maps into `𝔪_S`. -/
private theorem depth_le_depth_of_flat_of_isLocalHom (R S : Type*) [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [Module.Flat R S] :
    Module.depth R (maximalIdeal R) R ≤ Module.depth S (maximalIdeal S) S := by
  have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := R) (B := S)
  exact depth_le_depth_of_isBaseChange (IsBaseChange.linearMap R S)
    (map_maximalIdeal_le (algebraMap R S)) (Module.maximalIdeal_smul_top_ne_top R)
    (Module.maximalIdeal_smul_top_ne_top S)

/-- **Stacks 00R5.** Let `R → S` be a local homomorphism of Noetherian local rings with `R`
Cohen–Macaulay, i.e. `depth_{𝔪_R}(R) = dim(R)`. If `S` is flat over `R` and is either finite over
`R` or of dimension at most `dim(R)`, then `S` is Cohen–Macaulay and `dim(R) = dim(S)`. -/
@[stacks 00R5 "Cohen-Macaulayness of a Noetherian local ring `A` (Definition 00N8) is
`Module.IsMaximalCohenMacaulay A A`, i.e. `depth_{𝔪_A}(A) = dim A`; the source's two alternatives
are the disjunctive hypothesis `h` over the flatness common to both.",
  ega "0 17.3.5" "(ii) necessity"]
public theorem _root_.Module.isMaximalCohenMacaulay_self_and_ringKrullDim_eq_of_flat {R S : Type*}
    [CommRing R] [CommRing S] [IsNoetherianRing R]
    [IsNoetherianRing S] [IsLocalRing R] [IsLocalRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [Module.Flat R S] (hR : Module.IsMaximalCohenMacaulay R R)
    (h : Module.Finite R S ∨ ringKrullDim S ≤ ringKrullDim R) :
    Module.IsMaximalCohenMacaulay S S ∧ ringKrullDim R = ringKrullDim S := by
  have hR' : (Module.depth R (maximalIdeal R) R : WithBot ℕ∞) = ringKrullDim R := hR
  -- `dim(R) = depth_{𝔪_R}(R) ≤ depth_{𝔪_S}(S)`, by Stacks 00LM.
  have hRle : ringKrullDim R ≤ (Module.depth S (maximalIdeal S) S : WithBot ℕ∞) :=
    hR' ▸ WithBot.coe_le_coe.mpr (depth_le_depth_of_flat_of_isLocalHom R S)
  -- `depth_{𝔪_S}(S) ≤ dim(Supp(S)) = dim(S)`, by Stacks 00LK.
  have hSle : (Module.depth S (maximalIdeal S) S : WithBot ℕ∞) ≤ ringKrullDim S :=
    Module.supportDim_self_eq_ringKrullDim S ▸
      Module.depth_le_supportDim S _ S (Module.maximalIdeal_smul_top_ne_top S)
  -- `dim(S) ≤ dim(R)`: assumed in the second case; in the first, `S` is finite and faithfully
  -- flat over `R`, hence integral with injective structure map, so Stacks 00OK gives equality.
  have hdimS : ringKrullDim S ≤ ringKrullDim R := by
    rcases h with hfin | hle
    · have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := R) (B := S)
      have := Algebra.IsIntegral.of_finite R S
      exact (Algebra.IsIntegral.ringKrullDim_eq R S).ge
    · exact hle
  have hdim : ringKrullDim R = ringKrullDim S := le_antisymm (hRle.trans hSle) hdimS
  exact ⟨le_antisymm hSle (hdim ▸ hRle), hdim⟩

end DCAG.CohenMacaulay.FlatLocalAscent

end

open IsLocalRing TensorProduct

namespace DCAG.CohenMacaulay.FlatFibreCriterion

/-- **Depth is at most the dimension of the support** (Stacks 00LK) for a nonzero finite module
`M` over a local ring, read in `ℕ∞` against any height `d` computing `dim Supp M`. The
hypothesis `𝔪 • M ≠ M` of Stacks 00LK is Nakayama's lemma here, so it does not appear. -/
private lemma depth_maximalIdeal_le_of_supportDim_eq (R : Type*) [CommRing R] [IsLocalRing R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M] {d : ℕ∞}
    (hd : Module.supportDim R M = (d : WithBot ℕ∞)) :
    Module.depth R (maximalIdeal R) M ≤ d := by
  have h := Module.depth_le_supportDim R (maximalIdeal R) M
    (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator (maximalIdeal_le_jacobson _)).symm
  rw [hd] at h
  exact_mod_cast h

/-- **Dimension is additive along a flat local homomorphism** (Stacks 00ON): for `R → S` a flat
local homomorphism of Noetherian local rings, `dim S = dim R + dim (S ⧸ 𝔪_R S)`. It is stated as
an equation of heights of maximal ideals, which is what the height formula in a going-down
extension gives; `IsLocalRing.maximalIdeal_height_eq_ringKrullDim` and
`ringKrullDim_quotient_eq_height_map_maximalIdeal` turn the three heights into the three
dimensions. Going down is available because `S` is flat over `R`, and `𝔪_S` lies over `𝔪_R`
because the homomorphism is local. -/
@[ega "IV 21.10.1" "partial",
  ega "IV 6.1.1" "Flat case of (6.1.1.1)",
  ega "IV 6.1.2",
  ega "IV 6.1.3" "special case"]
private lemma height_maximalIdeal_eq_height_add_height_map_maximalIdeal (R S : Type*)
    [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R]
    [IsNoetherianRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] [Module.Flat R S] :
    (maximalIdeal S).height = (maximalIdeal R).height
      + ((maximalIdeal S).map
          (Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R S)))).height :=
  have : (maximalIdeal S).LiesOver (maximalIdeal R) :=
    ⟨(maximalIdeal_comap (algebraMap R S)).symm⟩
  Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown _ _

/-- Two sums in `ℕ∞` of comparable terms with finite right-hand summands are equal exactly when
the summands agree: neither piece can compensate for the other. This is the `WithTop` analogue of
`add_eq_add_iff_eq_and_eq`, which needs a strict monotonicity `ℕ∞` does not have. -/
private lemma add_eq_add_iff_of_le_of_ne_top {a b A B : ℕ∞} (ha : a ≤ A) (hb : b ≤ B)
    (hA : A ≠ ⊤) (hB : B ≠ ⊤) : a + b = A + B ↔ a = A ∧ b = B := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => by rw [h₁, h₂]⟩
  have hbB : b = B := WithTop.add_left_cancel hA
    (le_antisymm (add_le_add le_rfl hb) (h.symm.trans_le (add_le_add ha le_rfl)))
  rw [hbB] at h
  exact ⟨WithTop.add_right_cancel hB h, hbB⟩

/-- **Cohen–Macaulayness along a flat local homomorphism.** Let `R → S` be a flat local
homomorphism of local rings with `S` Noetherian. Then `S` is Cohen–Macaulay, that is
`depth_{𝔪_S}(S) = dim(S)`, if and only if `R` is Cohen–Macaulay and the fibre ring `S/𝔪_R S` is
Cohen–Macaulay, the latter written as `depth_{𝔪_S}(S/𝔪_R S) = dim(S/𝔪_R S)` with the depth taken
over `S`, which is the depth of `S/𝔪_R S` as a local ring in its own right. -/
@[stacks 045J "Cohen-Macaulayness of a Noetherian local ring `A` (Definition 00N8) is \
  `Module.IsMaximalCohenMacaulay A A`, i.e. `depth_{𝔪_A}(A) = dim A`; for the fibre that \
  equation is written out, with its depth taken over `S` along `𝔪_S` as in Tag 0337, since a \
  quotient of a local ring carries no `IsLocalRing` instance. `IsNoetherianRing R` is dropped, \
  being a consequence of faithful flatness.",
  ega "IV 6.3.5" "CM clauses of (i),(ii)", ega "IV 15.4.2" "partial", ega "IV 6.3.3" "Case M = A"]
public theorem _root_.Module.isMaximalCohenMacaulay_self_iff_of_flat (R S : Type*) [CommRing R]
    [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [Module.Flat R S] :
    Module.IsMaximalCohenMacaulay S S ↔
      Module.IsMaximalCohenMacaulay R R ∧
        (Module.depth S (IsLocalRing.maximalIdeal S)
              (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S)) : WithBot ℕ∞) =
          ringKrullDim (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S)) := by
  -- `R` is Noetherian because `S ⊗[R] R ≃ₗ[S] S` is and `R → S` is faithfully flat.
  have : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : IsNoetherianRing R :=
    Submodule.IsNoetherian.of_isNoetherian_tensorProduct_of_faithfullyFlat (A := S)
      (isNoetherian_of_linearEquiv (AlgebraTensorModule.rid R S S).symm)
  set I : Ideal S := (maximalIdeal R).map (algebraMap R S)
  have hItop : I ≠ ⊤ := (map_maximalIdeal_lt_top (algebraMap R S)).ne
  have : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hItop
  have : IsLocalRing (S ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  unfold Module.IsMaximalCohenMacaulay
  rw [← maximalIdeal_height_eq_ringKrullDim (R := R),
    ← maximalIdeal_height_eq_ringKrullDim (R := S),
    ringKrullDim_quotient_eq_height_map_maximalIdeal hItop,
    Module.depth_self_eq_depth_self_add_depth_quotient_map_maximalIdeal R S,
    height_maximalIdeal_eq_height_add_height_map_maximalIdeal R S]
  simp only [WithBot.coe_inj]
  exact add_eq_add_iff_of_le_of_ne_top
    (depth_maximalIdeal_le_of_supportDim_eq R R
      (by rw [Module.supportDim_self_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim]))
    (depth_maximalIdeal_le_of_supportDim_eq S (S ⧸ I)
      (by rw [Module.supportDim_quotient_eq_ringKrullDim,
        ringKrullDim_quotient_eq_height_map_maximalIdeal hItop]))
    Ideal.height_ne_top_of_isPrime
    (by rw [map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
        exact Ideal.height_ne_top_of_isPrime)

end DCAG.CohenMacaulay.FlatFibreCriterion

namespace Module

end Module

