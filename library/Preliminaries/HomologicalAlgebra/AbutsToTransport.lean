/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/SpectralSequence/AbutsToTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.RingNF
public import Preliminaries.HomologicalAlgebra.Abelian.Subobject
public import Preliminaries.HomologicalAlgebra.AbutsTo
public import Preliminaries.HomologicalAlgebra.Renumbering

/-!
# Abutments under isomorphisms and renumbering

## Main results

* `CategoryTheory.SpectralSequence.AbutsTo.of_iso`: the abutment may be replaced by an isomorphic
  family.
* `CategoryTheory.SpectralSequence.AbutsTo.truncationRenumber`: the renumbering
  `(i, j) ↦ (-j, i + 2j)` of a spectral sequence has the same abutment.

## References

* [Stacks Project, Tag 015N](https://stacks.math.columbia.edu/tag/015N)
-/

@[expose] public section

universe v u

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- If a cohomological spectral sequence abuts to `H` and `H n ≅ H' n` for every `n`, then it
abuts to `H'`. -/
theorem AbutsTo.of_iso {r₀ : ℤ} {E : CohomologicalSpectralSequence C r₀} {H H' : ℤ → C}
    (hE : AbutsTo E H) (e : ∀ n : ℤ, H n ≅ H' n) : AbutsTo E H' := by
  obtain ⟨hinf, F, hF, hbounds, hgr⟩ := hE
  refine ⟨hinf, fun n p ↦ (Subobject.map (e n).hom).obj (F n p),
    fun n _ _ hpq ↦ (Subobject.map (e n).hom).monotone (hF n hpq), fun n ↦ ?_, fun p q ↦ ?_⟩
  · obtain ⟨a, b, hab, ha, hb⟩ := hbounds n
    refine ⟨a, b, hab, ?_, ?_⟩
    · change (Subobject.map (e n).hom).obj (F n a) = ⊤
      rw [ha, Subobject.map_top, Subobject.mk_eq_top_of_isIso]
    · change (Subobject.map (e n).hom).obj (F n b) = ⊥
      rw [hb, Subobject.map_bot]
  · exact ⟨(hgr p q).some ≪≫
      (Abelian.Subobject.cokernelOfLEMapIso (e (p + q)).hom (hF (p + q) (by lia))).symm⟩

/-- If a cohomological spectral sequence `E` that starts at the first page abuts to `H`, then so
does its renumbering, whose term `(i, j)` on the page `r` is the term `(-j, i + 2j)` of `E` on the
page `r - 1`. -/
theorem AbutsTo.truncationRenumber {E : CohomologicalSpectralSequence C 1} {H : ℤ → C}
    (hE : AbutsTo E H) : AbutsTo E.truncationRenumber H := by
  obtain ⟨hinf, F, hF, hbounds, hgr⟩ := hE
  have hinf' : ∀ i j : ℤ, E.truncationRenumber.HasPageInfinityAt (i, j) := by
    intro i j
    have := hinf (-j) (i + 2 * j)
    exact truncationRenumber_hasPageInfinityAt E i j
  have hgr' : ∀ (p q n a b : ℤ) (_ : n = p + q) (ha : a = p + 1) (hb : b = p),
      Nonempty (E.pageInfinity (p, q) ≅
        cokernel (Subobject.ofLE (F n a) (F n b) (hF n (by lia)))) := by
    intro p q n a b hn ha hb
    subst hn
    subst ha
    subst hb
    exact hgr _ _
  refine ⟨hinf', fun n s ↦ F n (s - n), fun n _ _ h ↦ hF n (Int.sub_le_sub_right h n), fun n ↦ ?_,
    ?_⟩
  · obtain ⟨a, b, hab, ha, hb⟩ := hbounds n
    exact ⟨a + n, b + n, Int.add_le_add_right hab n, by simpa using ha, by simpa using hb⟩
  · intro i j
    have := hinf (-j) (i + 2 * j)
    exact ⟨truncationRenumberPageInfinityIso E i j ≪≫
      (hgr' (-j) (i + 2 * j) (i + j) (i + 1 - (i + j)) (i - (i + j))
        (by ring) (by ring) (by ring)).some⟩

end CategoryTheory.SpectralSequence
