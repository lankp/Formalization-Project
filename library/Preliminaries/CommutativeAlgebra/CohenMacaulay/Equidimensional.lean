/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CohenMacaulay/Equidimensional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.SimpleRing.Principal

public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.LocalDimension
public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.DimensionCriterion
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.Depth
import Preliminaries.Topology.Dimension.Krull
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Equidimensional Cohen–Macaulay algebras over a field

Let `k` be a field and `S` a Cohen–Macaulay `k`-algebra of finite type.

## Main results

* `Module.IsMaximalCohenMacaulay.ringKrullDim_quotient_add_length_eq_and_isRegular`: if `S` is
  equidimensional of dimension `d` and `f₁, …, f_i` generate a proper ideal with
  `dim V(f₁, …, f_i) ≤ d - i`, then equality holds and the images of `f₁, …, f_i` in the local rings
  at the points of `V(f₁, …, f_i)` form regular sequences.

## References

* [Stacks Project, Tag 00OV](https://stacks.math.columbia.edu/tag/00OV)
* [Stacks Project, Tag 00R9](https://stacks.math.columbia.edu/tag/00R9)
-/

@[expose] public section

universe u v

section

namespace DCAG.CohenMacaulay.EquidimensionalCut

open IsLocalRing RingTheory.Sequence TopologicalSpace

section Dimension

/-- A prime containing `(f₁, …, f_i)` has height at most `dim V(f₁, …, f_i) + i`. -/
theorem height_le_ringKrullDim_quotient_ofList_add_length {R : Type*} [CommRing R]
    [IsNoetherianRing R] {p : Ideal R} [p.IsPrime] {f : List R} (hf : Ideal.ofList f ≤ p) :
    (p.height : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ Ideal.ofList f) + f.length := by
  classical
  refine (height_le_ringKrullDim_quotient_add_spanFinrank hf).trans (add_le_add le_rfl ?_)
  have hle : (Ideal.ofList f).spanFinrank ≤ f.length := by
    refine (Submodule.spanFinrank_span_le_ncard_of_finite f.finite_toSet).trans ?_
    rw [show {x | x ∈ f} = (f.toFinset : Set R) by simp, Set.ncard_coe_finset]
    exact List.toFinset_card_le f
  exact_mod_cast hle

/-- If `A` is a localization of `R` and `I` is an ideal of `R`, then `dim(A/IA) ≤ dim(R/I)`. -/
@[ega "0 16.1.7" "special case"]
private theorem ringKrullDim_quotient_map_le {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (T : Submonoid R) [IsLocalization T A] (I : Ideal R) :
    ringKrullDim (A ⧸ I.map (algebraMap R A)) ≤ ringKrullDim (R ⧸ I) := by
  rw [ringKrullDim_quotient, ringKrullDim_quotient]
  refine Order.krullDim_le_of_strictMono
    (fun p ↦ ⟨PrimeSpectrum.comap (algebraMap R A) p.1, ?_⟩) (fun {p p'} h ↦ ?_)
  · exact Ideal.map_le_iff_le_comap.mp p.2
  · refine lt_of_le_of_ne (Ideal.comap_mono h.le) fun he ↦ ?_
    exact absurd (Subtype.ext (PrimeSpectrum.localization_comap_injective A T
      (Subtype.ext_iff.mp he))) (ne_of_lt h)

/-- On an equidimensional `Spec S` the local dimension is constant, equal to `dim S`. -/
theorem topologicalKrullDimAt_eq_ringKrullDim (k : Type*) {S : Type*} [Field k] [CommRing S]
    [Algebra k S] [Algebra.FiniteType k S] (hequi : Equidimensional (PrimeSpectrum S))
    (x : PrimeSpectrum S) : topologicalKrullDimAt (PrimeSpectrum S) x = ringKrullDim S := by
  have hcomp : ∀ y : PrimeSpectrum S,
      topologicalKrullDimAt (PrimeSpectrum S) y = topologicalKrullDim (irreducibleComponent y) := by
    intro y
    rw [(PrimeSpectrum.topologicalKrullDimAt_eq_iSup_irreducibleComponents_and_eq_iInf_height
      k y).1]
    refine le_antisymm (iSup₂_le fun Z hZ ↦ le_of_eq (hequi Z hZ.1 _
        (irreducibleComponent_mem_irreducibleComponents y)))
      (le_iSup₂_of_le (irreducibleComponent y)
        ⟨irreducibleComponent_mem_irreducibleComponents y, mem_irreducibleComponent⟩ le_rfl)
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    topologicalKrullDim_eq_iSup_topologicalKrullDimAt]
  refine le_antisymm (le_iSup _ x) (iSup_le fun y ↦ ?_)
  rw [hcomp y, hcomp x]
  exact le_of_eq (hequi _ (irreducibleComponent_mem_irreducibleComponents y) _
    (irreducibleComponent_mem_irreducibleComponents x))

/-- At a closed point the local dimension of `Spec S` is the height of the point. -/
private theorem topologicalKrullDimAt_eq_height_of_isMaximal (k : Type*) {S : Type*} [Field k]
    [CommRing S] [Algebra k S] [Algebra.FiniteType k S] (𝔪 : Ideal S) (h𝔪 : 𝔪.IsMaximal) :
    topologicalKrullDimAt (PrimeSpectrum S) ⟨𝔪, h𝔪.isPrime⟩ = (𝔪.height : WithBot ℕ∞) := by
  rw [(PrimeSpectrum.topologicalKrullDimAt_eq_iSup_irreducibleComponents_and_eq_iInf_height k
    (⟨𝔪, h𝔪.isPrime⟩ : PrimeSpectrum S)).2]
  refine le_antisymm (iInf₂_le 𝔪 ⟨h𝔪, le_rfl⟩) (le_iInf₂ fun 𝔫 h ↦ le_of_eq ?_)
  rw [h𝔪.eq_of_le h.1.ne_top h.2]

/-- Every closed point of an equidimensional `Spec S` has height `dim S`. -/
private theorem height_eq_ringKrullDim_of_isMaximal (k : Type*) {S : Type*} [Field k] [CommRing S]
    [Algebra k S] [Algebra.FiniteType k S] (hequi : Equidimensional (PrimeSpectrum S))
    (𝔪 : Ideal S) [h𝔪 : 𝔪.IsMaximal] : (𝔪.height : WithBot ℕ∞) = ringKrullDim S :=
  (topologicalKrullDimAt_eq_height_of_isMaximal k 𝔪 h𝔪).symm.trans
    (topologicalKrullDimAt_eq_ringKrullDim k hequi _)

end Dimension

section Regular

/-- The image of a list of elements of a prime `q` of `S` lies in the maximal ideal of any model
of `S_q`. -/
private theorem forall_mem_maximalIdeal_map_algebraMap {S : Type*} [CommRing S] (q : Ideal S)
    [q.IsPrime] (Sq : Type*) [CommRing Sq] [Algebra S Sq] [IsLocalization.AtPrime Sq q]
    [IsLocalRing Sq] {f : List S} (hf : Ideal.ofList f ≤ q) :
    ∀ r ∈ f.map (algebraMap S Sq), r ∈ maximalIdeal Sq := by
  intro r hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff Sq q x).mpr (hf (Ideal.subset_span hx))

/-- Let `𝔪 ⊇ (f₁, …, f_i)` be a maximal ideal. If `dim V(f₁, …, f_i) ≤ dim S - i`, then `f₁, …, f_i`
is a regular sequence in `S_𝔪`. -/
private theorem isRegular_localizationAtPrime (k : Type*) {S : Type*} [Field k] [CommRing S]
    [Algebra k S] [Algebra.FiniteType k S] [IsNoetherianRing S]
    (hS : ∀ (p : Ideal S) [p.IsPrime],
      Module.IsMaximalCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p))
    (hequi : Equidimensional (PrimeSpectrum S)) {f : List S}
    (hdim : ringKrullDim (S ⧸ Ideal.ofList f) + f.length ≤ ringKrullDim S)
    (𝔪 : Ideal S) [𝔪.IsMaximal] (hfle : Ideal.ofList f ≤ 𝔪) :
    IsRegular (Localization.AtPrime 𝔪) (f.map (algebraMap S (Localization.AtPrime 𝔪))) := by
  have hnoeth : IsNoetherianRing (Localization.AtPrime 𝔪) :=
    IsLocalization.isNoetherianRing 𝔪.primeCompl (Localization.AtPrime 𝔪) ‹_›
  have hmem := forall_mem_maximalIdeal_map_algebraMap 𝔪 (Localization.AtPrime 𝔪) hfle
  refine ((hS 𝔪).isRegular_iff_ringKrullDim_add_length_eq_ringKrullDim _ hmem).1.mpr
    (le_antisymm ?_ ?_)
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height 𝔪 (Localization.AtPrime 𝔪),
      height_eq_ringKrullDim_of_isMaximal k hequi 𝔪, ← Ideal.map_ofList, List.length_map]
    exact le_trans (add_le_add (ringKrullDim_quotient_map_le 𝔪.primeCompl (Ideal.ofList f)) le_rfl)
      hdim
  · rw [← maximalIdeal_height_eq_ringKrullDim]
    exact height_le_ringKrullDim_quotient_ofList_add_length (Submodule.span_le.mpr hmem)

/-- If a sequence in a prime `𝔮 ≤ 𝔪` is weakly regular in `S_𝔪`, it is regular in `S_𝔮`. -/
private theorem isRegular_of_isWeaklyRegular_localization {S : Type*} [CommRing S] {q 𝔪 : Ideal S}
    [q.IsPrime] [𝔪.IsPrime] (hle : q ≤ 𝔪) {f : List S} (hq : Ideal.ofList f ≤ q)
    (hreg : IsWeaklyRegular (Localization.AtPrime 𝔪)
      (f.map (algebraMap S (Localization.AtPrime 𝔪))))
    (Sq : Type*) [CommRing Sq] [Algebra S Sq] [IsLocalization.AtPrime Sq q] :
    IsRegular Sq (f.map (algebraMap S Sq)) := by
  have : IsLocalRing Sq := IsLocalization.AtPrime.isLocalRing Sq q
  have hcompl : 𝔪.primeCompl ≤ q.primeCompl := fun x hx hx' ↦ hx (hle hx')
  let algSq : Algebra (Localization.AtPrime 𝔪) Sq :=
    IsLocalization.localizationAlgebraOfSubmonoidLe _ Sq 𝔪.primeCompl q.primeCompl hcompl
  have : IsScalarTower S (Localization.AtPrime 𝔪) Sq :=
    IsLocalization.localization_isScalarTower_of_submonoid_le _ Sq 𝔪.primeCompl q.primeCompl hcompl
  have : IsLocalization (q.primeCompl.map (algebraMap S (Localization.AtPrime 𝔪))) Sq :=
    IsLocalization.isLocalization_of_submonoid_le _ Sq 𝔪.primeCompl q.primeCompl hcompl
  have hw := hreg.of_isLocalization Sq (q.primeCompl.map (algebraMap S (Localization.AtPrime 𝔪)))
  rw [List.map_map] at hw
  simp only [Function.comp_def, ← IsScalarTower.algebraMap_apply] at hw
  have : Nontrivial Sq := IsLocalization.AtPrime.nontrivial Sq q
  exact (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal
    (forall_mem_maximalIdeal_map_algebraMap q Sq hq)).mpr hw

end Regular

/-- **Stacks 00R9.** Let `k` be a field and `S` a finite type `k`-algebra which is Cohen–Macaulay
(every local ring `S_𝔭` satisfies `depth_{𝔪}(S_𝔭) = dim S_𝔭`) and equidimensional of dimension
`d`. Let `f = f₁, …, f_i` be elements of `S` cutting out a nonempty closed subset
`V(f₁, …, f_i)` of `Spec S` of dimension at most `d - i`. Then that dimension is exactly `d - i`,
and `f₁, …, f_i` is a regular sequence in `S_𝔮` for every prime `𝔮 ⊇ (f₁, …, f_i)`. -/
@[stacks 00R9]
theorem
    _root_.Module.IsMaximalCohenMacaulay.ringKrullDim_quotient_add_length_eq_and_isRegular
    {k S : Type*} [Field k] [CommRing S] [Algebra k S] [Algebra.FiniteType k S]
    (hS : ∀ (p : Ideal S) [p.IsPrime],
      Module.IsMaximalCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p))
    (hequi : TopologicalSpace.Equidimensional (PrimeSpectrum S)) (d : ℕ)
    (hd : ringKrullDim S = d) (f : List S) (hf : Ideal.ofList f ≠ ⊤)
    (hdim : ringKrullDim (S ⧸ Ideal.ofList f) + f.length ≤ (d : WithBot ℕ∞)) :
    ringKrullDim (S ⧸ Ideal.ofList f) + f.length = (d : WithBot ℕ∞) ∧
      ∀ (q : Ideal S) [q.IsPrime], Ideal.ofList f ≤ q →
        ∀ (Sq : Type*) [CommRing Sq] [Algebra S Sq] [IsLocalization.AtPrime Sq q],
          RingTheory.Sequence.IsRegular Sq (f.map (algebraMap S Sq)) := by
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  have hdim' : ringKrullDim (S ⧸ Ideal.ofList f) + f.length ≤ ringKrullDim S := by
    rw [hd]; exact hdim
  refine ⟨le_antisymm hdim ?_, ?_⟩
  · -- `d ≤ dim V(f₁, …, f_i) + i`, Krull's height theorem at a maximal ideal of `V(f₁, …, f_i)`.
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hf
    have : 𝔪.IsMaximal := h𝔪
    rw [← hd, ← height_eq_ringKrullDim_of_isMaximal k hequi 𝔪]
    exact height_le_ringKrullDim_quotient_ofList_add_length hle
  · -- Pass to a closed point `𝔪 ⊇ 𝔮` of `V(f₁, …, f_i)`, then localise once more.
    intro q _ hq Sq _ _ _
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal q ‹q.IsPrime›.ne_top
    have : 𝔪.IsMaximal := h𝔪
    exact isRegular_of_isWeaklyRegular_localization hle hq
      (isRegular_localizationAtPrime k hS hequi hdim' 𝔪 (hq.trans hle)).toIsWeaklyRegular Sq

end DCAG.CohenMacaulay.EquidimensionalCut

end
