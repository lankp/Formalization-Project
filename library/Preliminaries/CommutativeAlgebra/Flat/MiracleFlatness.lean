/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/MiracleFlatness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Dimension
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.DimensionCriterion
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.Depth
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.ReesExchange
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.LocalRingMap
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriterionVariant.TorVanishing
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriterionVariant.Criterion
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriterionVariant.BaseChangeSquare
public import Preliminaries.CommutativeAlgebra.Flat.RegularSequence
public import Preliminaries.CommutativeAlgebra.Kaehler.SmoothRingMapsInTheNoetherianCase
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Miracle flatness

## Main results

* `Module.Flat.of_isMaximalCohenMacaulay_of_ringKrullDim_eq_add`: a local homomorphism `R → S` of
  Noetherian local rings with `R` regular, `S` Cohen–Macaulay and `dim S = dim R + dim(S ⧸ 𝔪_R S)`
  is flat.

## References

* [Stacks Project, Tag 00ML](https://stacks.math.columbia.edu/tag/00ML)
* [Stacks Project, Tag 00R4](https://stacks.math.columbia.edu/tag/00R4)
* [Stacks Project, Tag 02JN](https://stacks.math.columbia.edu/tag/02JN)
-/

@[expose] public section

universe u v

namespace DCAG.Flatness.MiracleFlatness

open IsLocalRing RingTheory.Sequence TensorProduct

/-- The module fibre `S ⧸ (I • ⊤)` and the ring fibre `S ⧸ IS` are the same `R`-module: the two
submodules of `S` coincide by `Ideal.smul_top_eq_map`, and restricting the scalars of an
`S`-submodule to `R` does not change the quotient group. -/
private def fibreEquiv {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (I : Ideal R) :
    (S ⧸ (I • (⊤ : Submodule R S))) ≃ₗ[R] (S ⧸ I.map (algebraMap R S)) :=
  (Submodule.quotEquivOfEq _ _ (Ideal.smul_top_eq_map I)).trans
    (Submodule.Quotient.restrictScalarsEquiv R _)

/-- A module over a local ring with zero maximal ideal, that is over a field, is flat. -/
private lemma flat_of_maximalIdeal_eq_bot (R : Type u) [CommRing R] [IsLocalRing R] (M : Type v)
    [AddCommGroup M] [Module R M] (h : maximalIdeal R = ⊥) : Module.Flat R M :=
  let : Field R := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr h).toField
  Module.Flat.of_free

/-- The map of fibres `R ⧸ I → S ⧸ IS` of a local homomorphism `R → S` is local. -/
private lemma isLocalHom_algebraMap_quotient {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] (I : Ideal R)
    [IsLocalRing (S ⧸ I.map (algebraMap R S))] :
    IsLocalHom (algebraMap (R ⧸ I) (S ⧸ I.map (algebraMap R S))) where
  map_nonunit a ha := by
    have : IsLocalHom (Ideal.Quotient.mk (I.map (algebraMap R S))) :=
      IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.algebraMap_quotient_map_quotient] at ha
    exact (IsLocalHom.map_nonunit (f := algebraMap R S) r
      (IsLocalHom.map_nonunit (f := Ideal.Quotient.mk _) _ ha)).map _

/-- **One step of the induction**: the local criterion of flatness of tag 00ML for the principal
ideal `xR`, with both fibres taken as ring quotients. If `xR ≠ R`, `x` is a nonzerodivisor on `S`
and the fibre `S ⧸ xS` is flat over `R ⧸ xR`, then `S` is flat over `R`. -/
private theorem flat_of_isSMulRegular_of_flat_quotient {R : Type u} (S : Type v) [CommRing R]
    [CommRing S] [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)] {x : R} (hI : Ideal.span {x} ≠ ⊤)
    (hreg : IsSMulRegular S x)
    (hflat : Module.Flat (R ⧸ Ideal.span {x}) (S ⧸ (Ideal.span {x}).map (algebraMap R S))) :
    Module.Flat R S :=
  Module.Flat.of_rTensor_subtype_injective_of_flat_quotient S S (Ideal.span {x})
    hI
    (DCAG.Flatness.RegularParameters.rTensor_subtype_span_singleton_injective_of_isSMulRegular
      S hreg)
    (Module.Flat.of_linearEquiv
      ((fibreEquiv _).extendScalarsOfSurjective Ideal.Quotient.mk_surjective))

/-- **The induction behind miracle flatness.** Let `R → S` be a local homomorphism of Noetherian
local rings and let `xs` be a list of elements of `R` generating `𝔪_R` and weakly regular on `S`.
Then `S` is flat over `R`.

The induction is on the length of `xs`, so both rings vary: the empty list makes `R` a field, and
cutting the head `x` off `xs` replaces `R → S` by `R/xR → S/xS`, over which the tail generates
the maximal ideal and stays weakly regular, so the induction hypothesis gives flatness of the
fibre and `flat_of_isSMulRegular_of_flat_quotient` lifts it back. -/
private theorem flat_of_isWeaklyRegular_of_ofList_eq_maximalIdeal {R : Type u} (S : Type v)
    [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R]
    [IsNoetherianRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] (n : ℕ) (xs : List R)
    (hlen : xs.length = n) (hspan : Ideal.ofList xs = maximalIdeal R)
    (hreg : IsWeaklyRegular S xs) : Module.Flat R S := by
  induction n generalizing R S with
  | zero =>
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp hlen
    exact flat_of_maximalIdeal_eq_bot R S (by rw [← hspan, Ideal.ofList_nil])
  | succ n ih =>
    obtain ⟨x, ys, rfl⟩ : ∃ x ys, xs = x :: ys := by
      cases xs with
      | nil => simp at hlen
      | cons x ys => exact ⟨x, ys, rfl⟩
    obtain ⟨hxreg, hysreg⟩ := (isWeaklyRegular_cons_iff S x ys).mp hreg
    have hxm : x ∈ maximalIdeal R := hspan ▸ Ideal.subset_span (by simp)
    have hIne : Ideal.span {x} ≠ (⊤ : Ideal R) := by
      simpa [Ideal.span_singleton_eq_top] using (mem_maximalIdeal x).mp hxm
    have hJne : (Ideal.span {x}).map (algebraMap R S) ≠ (⊤ : Ideal S) := by
      rw [Ideal.map_span, Set.image_singleton, ne_eq, Ideal.span_singleton_eq_top]
      exact fun hu => (mem_maximalIdeal x).mp hxm (isUnit_of_map_unit _ x hu)
    have := isLocalRing_quotient hIne
    have := isLocalRing_quotient hJne
    have := isLocalHom_algebraMap_quotient (S := S) (Ideal.span {x})
    -- the fibre `S ⧸ xS` as an `R`-module is `S ⧸ xS` taken over `S`
    have hequiv : QuotSMulTop x S ≃ₗ[R] (S ⧸ (Ideal.span {x}).map (algebraMap R S)) :=
      (Submodule.quotEquivOfEq _ _
        (Submodule.ideal_span_singleton_smul x (⊤ : Submodule R S)).symm).trans (fibreEquiv _)
    refine flat_of_isSMulRegular_of_flat_quotient S hIne hxreg
      (ih (S ⧸ (Ideal.span {x}).map (algebraMap R S)) (ys.map (Ideal.Quotient.mk _))
        (by simpa using hlen)
          (DCAG.Flatness.RegularParameters.ofList_map_mk_eq_maximalIdeal x ys hspan) ?_)
    rw [← Ideal.Quotient.algebraMap_eq]
    exact (isWeaklyRegular_map_algebraMap_iff _ _ ys).mpr
      ((hequiv.isWeaklyRegular_congr ys).mp hysreg)

/-- A Noetherian local ring has a list of elements generating `𝔪_R` of minimal length, the
minimal number of generators `spanFinrank 𝔪_R`. -/
private lemma exists_ofList_eq_maximalIdeal_length_eq_spanFinrank (R : Type u) [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] : ∃ xs : List R, Ideal.ofList xs = maximalIdeal R ∧
      xs.length = (maximalIdeal R).spanFinrank := by
  obtain ⟨t, hcard, hspan⟩ :=
    (IsNoetherian.noetherian (maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
  refine ⟨t.toList, ?_, by simpa using hcard⟩
  rw [Ideal.ofList, show {r | r ∈ t.toList} = (↑t : Set R) by ext r; simp]
  exact hspan

open IsLocalRing in
/-- **Miracle flatness, Stacks 00R4.** Let `R → S` be a local homomorphism of Noetherian local
rings with `R` regular and `S` Cohen–Macaulay, i.e. `depth_{𝔪_S}(S) = dim(S)`. If
`dim(S) = dim(R) + dim(S/𝔪_R S)`, then `S` is flat over `R`. -/
@[stacks 00R4 "Regularity of the Noetherian local ring `R` is `IsRegularLocalRing R`;
Cohen-Macaulayness of `S` (Definition 00N8) is `Module.IsMaximalCohenMacaulay S S`, i.e.
`depth_{𝔪_S}(S) = dim S`; and `dim(S/𝔪_R S)` is the Krull dimension of the quotient of `S` by the
image ideal of the maximal ideal of `R`.",
  ega "IV 6.1.5" "case M = B",
  ega "IV 15.4.2" "e′)⇒b), partial"]
public theorem _root_.Module.Flat.of_isMaximalCohenMacaulay_of_ringKrullDim_eq_add
    {R S : Type*} [CommRing R] [IsRegularLocalRing R] [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    (hS : Module.IsMaximalCohenMacaulay S S)
    (hdim : ringKrullDim S =
      ringKrullDim R + ringKrullDim (S ⧸ (maximalIdeal R).map (algebraMap R S))) :
    Module.Flat R S := by
  obtain ⟨xs, hspan, hlen⟩ := exists_ofList_eq_maximalIdeal_length_eq_spanFinrank R
  -- the dimension identity says the images of `xs` cut `dim S` down by their number
  have hdimeq : ringKrullDim (S ⧸ Ideal.ofList (xs.map (algebraMap R S)))
      + (xs.map (algebraMap R S)).length = ringKrullDim S := by
    rw [← Ideal.map_ofList, hspan, hdim, List.length_map, hlen,
      IsRegularLocalRing.spanFinrank_maximalIdeal, add_comm]
  -- so by the numerical criterion of tag 02JN they are a regular sequence on `S`
  have hreg : IsWeaklyRegular S (xs.map (algebraMap R S)) :=
    ((isRegular_iff S _).mp ((hS.isRegular_iff_ringKrullDim_add_length_eq_ringKrullDim _
      (by
        rintro y hy
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
        exact map_maximalIdeal_le (algebraMap R S)
          (Ideal.mem_map_of_mem _ (hspan ▸ Ideal.subset_span hr)))).1.mpr hdimeq)).1
  exact flat_of_isWeaklyRegular_of_ofList_eq_maximalIdeal S xs.length xs rfl hspan
    ((isWeaklyRegular_map_algebraMap_iff S S xs).mp hreg)

end DCAG.Flatness.MiracleFlatness

@[expose] public section

end
