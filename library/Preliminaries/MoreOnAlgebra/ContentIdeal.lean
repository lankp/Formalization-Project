/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/ContentIdeal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Preliminaries.CommutativeAlgebra.Flat.ShortExact
public import Preliminaries.CommutativeAlgebra.MittagLeffler.Flat
import Mathlib.GroupTheory.GroupAction.Ring

/-!
# Content ideals

Let `M` be an `A`-module and `x ∈ M`. The content ideal of `x` is the smallest ideal `I` of `A` with
`x ∈ I M`, if there is one. It is finitely generated. Every element of a projective module has a
content ideal.

## Main definitions

* `IsContentIdeal`: an ideal is the content ideal of an element.

## Main results

* `IsContentIdeal.fg`: a content ideal is finitely generated.
* `exists_isContentIdeal_of_projective`: the elements of a projective module have content ideals.

## References

* [Stacks Project, Tag 0ASA](https://stacks.math.columbia.edu/tag/0ASA)
* [Stacks Project, Tag 0ASB](https://stacks.math.columbia.edu/tag/0ASB)
-/

@[expose] public section

variable {A : Type*} [CommSemiring A] {M : Type*} [AddCommMonoid M] [Module A M]

/-- If `x` lies in `I N`, then `x` lies in `J N` for a finitely generated ideal `J ≤ I`. -/
theorem Submodule.exists_fg_le_of_mem_smul {I : Ideal A} {N : Submodule A M} {x : M}
    (hx : x ∈ I • N) : ∃ J : Ideal A, J.FG ∧ J ≤ I ∧ x ∈ J • N := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr n hn
    refine ⟨Ideal.span {r}, Submodule.fg_span_singleton r, ?_, ?_⟩
    · rw [Ideal.span_le]
      simpa using hr
    · exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self r) hn
  · rintro y z ⟨J₁, hJ₁fg, hJ₁le, hJ₁mem⟩ ⟨J₂, hJ₂fg, hJ₂le, hJ₂mem⟩
    exact ⟨J₁ ⊔ J₂, Submodule.FG.sup hJ₁fg hJ₂fg, sup_le hJ₁le hJ₂le,
      Submodule.add_mem _ (Submodule.smul_mono_left le_sup_left hJ₁mem)
        (Submodule.smul_mono_left le_sup_right hJ₂mem)⟩

/-- The ideal `I₀` is the content ideal of `x`: it is the smallest ideal `I` with `x ∈ I M`. See
also [SGA, 3 XXII 5.1.1]. -/
@[stacks 0ASA]
def IsContentIdeal (x : M) (I₀ : Ideal A) : Prop :=
  IsLeast {I : Ideal A | x ∈ I • (⊤ : Submodule A M)} I₀

/-- If `x ∈ I₀ M` and `I₀` is contained in every ideal `I` with `x ∈ I M`, then `I₀` is the content
ideal of `x`. -/
theorem isContentIdeal_of_forall_le {x : M} {I₀ : Ideal A}
    (hmem : x ∈ I₀ • (⊤ : Submodule A M))
    (hle : ∀ I : Ideal A, x ∈ I • (⊤ : Submodule A M) → I₀ ≤ I) : IsContentIdeal x I₀ :=
  ⟨hmem, fun _ hI ↦ hle _ hI⟩

/-- The content ideal `I₀` of `x` satisfies `x ∈ I₀ M`. -/
theorem IsContentIdeal.mem_smul_top {x : M} {I₀ : Ideal A} (h : IsContentIdeal x I₀) :
    x ∈ I₀ • (⊤ : Submodule A M) := h.left

/-- The content ideal of `x` is contained in every ideal `I` with `x ∈ I M`. -/
theorem IsContentIdeal.le_of_mem_smul_top {x : M} {I₀ I : Ideal A} (h : IsContentIdeal x I₀)
    (hI : x ∈ I • (⊤ : Submodule A M)) : I₀ ≤ I := h.right hI

/-- A content ideal is finitely generated. -/
theorem IsContentIdeal.fg {x : M} {I₀ : Ideal A} (h : IsContentIdeal x I₀) : I₀.FG := by
  obtain ⟨J, hJfg, hJle, hJmem⟩ := Submodule.exists_fg_le_of_mem_smul h.mem_smul_top
  rw [le_antisymm (h.le_of_mem_smul_top hJmem) hJle]
  exact hJfg

/-- Every element of a projective module has a content ideal, and it is finitely generated. -/
theorem exists_isContentIdeal_of_projective {A : Type*} [CommRing A] {M : Type*}
    [AddCommGroup M] [Module A M] [Module.Projective A M] (x : M) :
    ∃ I₀ : Ideal A, I₀.FG ∧ IsContentIdeal x I₀ := by
  classical
  obtain ⟨s, hs⟩ := Module.Projective.out (R := A) (P := M)
  have hcontent : IsContentIdeal x (Ideal.span (Set.range (s x))) := by
    refine isContentIdeal_of_forall_le ?_ ?_
    · have hx := (Submodule.mem_ideal_smul_span_iff_exists_sum
        (Ideal.span (Set.range (s x))) (id : M → M) x).2
        ⟨s x, fun i ↦ Ideal.subset_span ⟨i, rfl⟩, hs x⟩
      simpa only [Set.range_id, Submodule.span_univ] using hx
    · intro J hx
      refine Ideal.span_le.mpr ?_
      rintro c ⟨i, rfl⟩
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro r hr y _
        change (s (r • y)) i ∈ J
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
        exact Ideal.mul_mem_right ((s y) i) J hr
      · intro y z hy hz
        change (s (y + z)) i ∈ J
        rw [map_add, Finsupp.add_apply]
        exact J.add_mem hy hz
  exact ⟨_, hcontent.fg, hcontent⟩
