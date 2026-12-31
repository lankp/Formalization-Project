/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Sequence/QuasiRegular/DegreeOne.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Defs.Defs

/-!
# Quasi-regular sequences in degree one

## Main results

* `RingTheory.Sequence.IsQuasiRegular.coeff_mem_Jid`: let `g_1, …, g_c` be a quasi-regular sequence
  that generates the ideal `J`. If `∑ aᵢ gᵢ ∈ J²`, then every `aᵢ` lies in `J`.
-/

@[expose] public section

open RingTheory.Sequence

namespace RingTheory.Sequence

variable {R : Type*} [CommRing R] {c : ℕ}

/-- For `M = R`, the submodule `J^k R` is the ideal `J^k`. -/
lemma mem_JpowM_iff (g : Fin c → R) (k : ℕ) (z : R) :
    z ∈ JpowM R g k ↔ z ∈ Jid g ^ k := by
  simp [JpowM]

/-- Let `J = (g₁, …, g_c)`. If the canonical map of `g₁, …, g_c` is injective and `∑ aᵢ gᵢ ∈ J²`,
then every `aᵢ` lies in `J`. -/
theorem mem_Jid_of_sum_mul_mem_sq (g : Fin c → R)
    (h : Function.Injective (quasiRegularCanonicalMap (M := R) g))
    (a : Fin c → R) (hsum : ∑ j, a j * g j ∈ Jid g ^ 2) (i : Fin c) :
    a i ∈ Jid g := by
  have hf (j : Fin c) : fpow g (Finsupp.single j 1) = g j := by
    rw [fpow, Finset.prod_eq_single j (fun i _ hij ↦ by simp [hij.symm]) (by simp)]
    simp
  simpa using mem_of_sum_fpow_smul_mem_of_unique h 1 Finset.univ (Finsupp.single · 1) a
    (fun j _ ↦ by simp [qrMdeg, Finsupp.single_apply])
    ((mem_JpowM_iff g _ _).mpr (by simpa [hf, mul_comm] using hsum)) i (Finset.mem_univ i)
    fun _ _ hk ↦ Finsupp.single_left_injective one_ne_zero hk

omit [CommRing R] in
/-- The entries of `List.ofFn v` have the same range as `v`. -/
lemma range_getElem_ofFn (v : Fin c → R) :
    (Set.range fun i : Fin (List.ofFn v).length ↦ (List.ofFn v)[i]) = Set.range v := by
  ext a
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Fin.cast (List.length_ofFn ..) i, by simp [Fin.cast]⟩
  · rintro ⟨j, rfl⟩
    exact ⟨Fin.cast (List.length_ofFn ..).symm j, by simp [Fin.cast]⟩

/-- The entries of `List.ofFn v` generate the same ideal as `v`. -/
lemma Jid_getElem_ofFn (v : Fin c → R) :
    Jid (fun i : Fin (List.ofFn v).length ↦ (List.ofFn v)[i]) = Jid v := by
  rw [Jid, Jid, range_getElem_ofFn]

/-- Let `v₁, …, v_c` be quasi-regular and `J = (v₁, …, v_c)`. If `∑ aⱼ vⱼ ∈ J²`, then every `aⱼ`
lies in `J`. -/
theorem IsQuasiRegular.coeff_mem_Jid {v : Fin c → R}
    (h : IsQuasiRegular R (List.ofFn v)) (a : Fin c → R)
    (hsum : ∑ j, a j * v j ∈ Jid v ^ 2) (j : Fin c) : a j ∈ Jid v := by
  set v' : Fin (List.ofFn v).length → R := fun i ↦ (List.ofFn v)[i] with hv'
  have hlen : (List.ofFn v).length = c := List.length_ofFn ..
  have hJ : Jid v' = Jid v := Jid_getElem_ofFn v
  have hsum' : ∑ i, (a ∘ Fin.cast hlen) i * v' i = ∑ i, a i * v i := by
    refine Fintype.sum_bijective (Fin.cast hlen) (finCongr hlen).bijective _ _ fun i ↦ ?_
    simp [hv', Fin.cast]
  have hb : Function.Bijective (quasiRegularCanonicalMap (M := R) v') := h
  have hres := mem_Jid_of_sum_mul_mem_sq v' hb.injective (a ∘ Fin.cast hlen)
    (by rw [hsum', hJ]; exact hsum) (Fin.cast hlen.symm j)
  rw [hJ] at hres
  simpa [Fin.cast] using hres

end RingTheory.Sequence
