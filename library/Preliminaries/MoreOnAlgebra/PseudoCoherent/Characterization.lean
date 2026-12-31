/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/PseudoCoherent/Characterization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Basic

/-!
# Direct summands of pseudo-coherent complexes

If the direct sum of two objects of `D(R)` is pseudo-coherent, or `m`-pseudo-coherent, so are both.

## Main results

* `PseudoCoherence.isPseudoCoherentFrom_and_pseudoCoherent_of_biproduct`: both forms of
  pseudo-coherence pass from a binary biproduct to its two summands.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DCAG.PseudoCoherence
open scoped ZeroObject

attribute [local instance] HasDerivedCategory.standard

namespace PseudoCoherence

universe u v u' w

/-! ### Pseudo-coherence -/
export DCAG.PseudoCoherence (IsBoundedAboveFiniteFree IsPseudoCoherent
  mapDerivedCategoryHomologyIso
  pseudoCoherent_iff_of_ringEquiv
  pseudoCoherent_of_isZero
  finiteProjectiveRepresentative_of_pseudoCoherent
  isBoundedFiniteFree_single
  pseudoCoherent_iff_pseudoCoherentFrom_all_iff_finiteProjective
  pseudoCoherent_iff_all
  exists_finiteFree_representative_le
  isPseudoCoherentFrom_of_homology_isZero)

/-- The cohomology of an `m`-pseudo-coherent object vanishes in large degrees. -/
private theorem exists_forall_isZero_homology {R : Type u} [Ring R]
    {K : DerivedCategory (ModuleCat.{v} R)} {m : ℤ} (h : IsPseudoCoherentFrom K m) :
    ∃ N, m ≤ N ∧ ∀ i, N ≤ i →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj K) := by
  obtain ⟨E, hE, α, hα, -⟩ := h
  obtain ⟨b, hb⟩ := hE.upperBound
  refine ⟨max m b + 1, by lia, fun i hi ↦ ?_⟩
  have hE' : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj
      (DerivedCategory.Q.obj E)) :=
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{v} R) i).app E).isZero_iff.mpr
      (ShortComplex.isZero_homology_of_isZero_X₂ (E.sc i) (E.isZero_of_isStrictlyLE b i (by lia)))
  have := hα i (by lia)
  exact hE'.of_iso (asIso ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map α)).symm

/-- If `K ⊞ L` is `i`-pseudo-coherent and `K` is `(i + 1)`-pseudo-coherent, then `L` is
`i`-pseudo-coherent. -/
private theorem isPseudoCoherentFrom_snd_of_biprod {R : Type u} [Ring R]
    {K L : DerivedCategory (ModuleCat.{v} R)} {i : ℤ} (h : IsPseudoCoherentFrom (K ⊞ L) i)
    (hK : IsPseudoCoherentFrom K (i + 1)) : IsPseudoCoherentFrom L i :=
  isPseudoCoherent_of_distinguished_one i (binaryBiproductTriangle K L)
    (binaryBiproductTriangle_distinguished K L) hK h

/-- The summands of an `m`-pseudo-coherent direct sum are `m`-pseudo-coherent. -/
private theorem isPseudoCoherentFrom_of_biprod {R : Type u} [Ring R]
    {K L : DerivedCategory (ModuleCat.{v} R)} {m : ℤ} (h : IsPseudoCoherentFrom (K ⊞ L) m) :
    IsPseudoCoherentFrom K m ∧ IsPseudoCoherentFrom L m := by
  obtain ⟨N, hmN, hN⟩ := exists_forall_isZero_homology h
  have hK : IsPseudoCoherentFrom K N := isPseudoCoherentFrom_of_homology_isZero K N fun i hi ↦
    IsZero.of_mono ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map biprod.inl) (hN i hi)
  have hL : IsPseudoCoherentFrom L N := isPseudoCoherentFrom_of_homology_isZero L N fun i hi ↦
    IsZero.of_mono ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map biprod.inr) (hN i hi)
  have descend : ∀ (i : ℤ) (_ : i ≤ N),
      m ≤ i → IsPseudoCoherentFrom K i ∧ IsPseudoCoherentFrom L i :=
    Int.leInductionDown (m := N) (fun _ ↦ ⟨hK, hL⟩) (fun i _ ih hi ↦ by
      have hs : IsPseudoCoherentFrom (K ⊞ L) (i - 1) := h.mono hi
      obtain ⟨hKi, hLi⟩ := ih (by lia)
      rw [← sub_add_cancel i 1] at hKi hLi
      exact ⟨isPseudoCoherentFrom_snd_of_biprod (hs.of_iso (biprod.braiding K L)) hLi,
        isPseudoCoherentFrom_snd_of_biprod hs hKi⟩)
  exact descend m hmN le_rfl

/-- Stacks 064X. Each summand of an `m`-pseudo-coherent binary biproduct is
`m`-pseudo-coherent, and each summand of a pseudo-coherent binary biproduct is
pseudo-coherent. See also [SGA, 6 I 2.12]. -/
@[stacks 064X]
theorem isPseudoCoherentFrom_and_pseudoCoherent_of_biproduct
    {R : Type u} [Ring R] (K L : DerivedCategory (ModuleCat.{v} R)) (m : ℤ) :
    (IsPseudoCoherentFrom (K ⊞ L) m →
      IsPseudoCoherentFrom K m ∧ IsPseudoCoherentFrom L m) ∧
    (IsPseudoCoherent (K ⊞ L) → IsPseudoCoherent K ∧ IsPseudoCoherent L) := by
  refine ⟨isPseudoCoherentFrom_of_biprod, fun h ↦ ?_⟩
  have hall n := isPseudoCoherentFrom_of_biprod ((pseudoCoherent_iff_all (K ⊞ L)).1 h n)
  exact ⟨(pseudoCoherent_iff_all K).2 fun n ↦ (hall n).1,
    (pseudoCoherent_iff_all L).2 fun n ↦ (hall n).2⟩

end PseudoCoherence
