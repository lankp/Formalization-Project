/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/Ring/Epi/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Logic.Equiv.PartialEquiv
public import Preliminaries.Tags.StacksAttribute

/-!
# Epimorphisms of rings

An epimorphism of commutative rings is an epimorphism of the category `CommRingCat`.

## Main results

* `Algebra.IsEpi.surjective_algebraMap_of_field`: an epimorphism of rings `k → S` from a field is
  surjective.

## References

* [Stacks Project, Tag 04VV](https://stacks.math.columbia.edu/tag/04VV)
-/

@[expose] public section

universe u v

open TensorProduct

namespace Algebra.IsEpi

/-- An epimorphism of rings from a field is surjective. -/
@[stacks 04VV]
theorem surjective_algebraMap_of_field {k S : Type*} [Field k] [Ring S] [Algebra k S]
    [Algebra.IsEpi k S] : Function.Surjective (algebraMap k S) := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact fun s ↦ ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap k S).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap k S).injective)
  have hφ1 : φ (1 : S) = 1 := by simpa using LinearMap.congr_fun hφ 1
  refine fun s ↦ ⟨φ s, ?_⟩
  simpa [hφ1, Algebra.algebraMap_eq_smul_one] using
    congrArg (fun x ↦ TensorProduct.lid k S (φ.rTensor S x))
      ((Algebra.isEpi_iff_forall_one_tmul_eq k S).mp ‹Algebra.IsEpi k S› s).symm

end Algebra.IsEpi

section

add_to_stacks 04VP "The case `C = CommRingCat` of the general categorical fact."
  CategoryTheory.epi_comp
add_to_sga "3 IV 1.4" CategoryTheory.epi_comp

end

open CategoryTheory TensorProduct

open CategoryTheory

add_to_stacks 04VT "a ring map is surjective iff it is a finite epimorphism"
  RingHom.surjective_iff_epi_and_finite
