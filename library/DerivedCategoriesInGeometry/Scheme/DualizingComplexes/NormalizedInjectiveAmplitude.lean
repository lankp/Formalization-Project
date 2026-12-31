/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/NormalizedInjectiveAmplitude.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Support
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ExtDegreeBounds
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs

/-!
# Injective amplitude of a normalized dualizing complex

A normalized dualizing complex over a Noetherian local ring `A` of dimension `d` has injective
amplitude in `[-d, 0]`.

## Main results

* `Dualizing.hasInjectiveAmplitude_neg_ringKrullDim`: injective amplitude in `[-dim A, 0]`.

## References

* [Stacks Project, Tag 0A7U](https://stacks.math.columbia.edu/tag/0A7U)
* [Stacks Project, Tag 0A5T](https://stacks.math.columbia.edu/tag/0A5T)
-/

@[expose] public section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]

/-- If `dim A ≤ n`, the Ext groups of a cyclic module `A ⧸ I` into a normalized dualizing complex
vanish in every degree outside `[-n, 0]`. -/
private lemma subsingleton_ext_quotient (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsNormalizedDualizingComplex.{u, v} K) (n : ℕ) (hn : ringKrullDim A ≤ (n : WithBot ℕ∞))
    (I : Ideal A) (i : ℤ) (hi : i < -(n : ℤ) ∨ 0 < i) :
    Subsingleton (DerivedCategory.Ext
      ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
        (ModuleCat.of A (Shrink.{max v u} (A ⧸ I)))) K i) := by
  rcases subsingleton_or_nontrivial (Shrink.{max v u} (A ⧸ I)) with hsub | hnt
  · exact ⟨((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).map_isZero
      (ModuleCat.isZero_of_subsingleton _)).eq_of_src⟩
  have hfin : Module.Finite A (Shrink.{max v u} (A ⧸ I)) :=
    Module.Finite.equiv (Shrink.linearEquiv A (A ⧸ I)).symm
  obtain ⟨d, hd⟩ := Module.exists_supportDim_eq_natCast A (Shrink.{max v u} (A ⧸ I))
  have hdn : d ≤ n := by
    exact_mod_cast hd.symm.le.trans ((Module.supportDim_le_ringKrullDim A _).trans hn)
  by_contra hcon
  obtain ⟨hlo, hhi⟩ := ext_degree_mem_Icc_of_nontrivial.{u, v} K hK d hd i
    (not_subsingleton_iff_nontrivial.mp hcon)
  lia

/-- Over a Noetherian local ring `A` of dimension `d`, a normalized dualizing complex has injective
amplitude in `[-d, 0]`. -/
theorem hasInjectiveAmplitude_neg_ringKrullDim (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsNormalizedDualizingComplex.{u, v} K) (d : ℕ)
    (hd : ringKrullDim A = (d : WithBot ℕ∞)) :
    DCAG.InjectiveDimension.HasInjectiveAmplitude K (-(d : ℤ)) 0 :=
  have key :=
    DCAG.InjectiveDimension.hasInjectiveAmplitude_iff_ext_vanishing_iff_quotient_vanishing
      K (-(d : ℤ)) 0
  key.1.2 (key.2.2 (subsingleton_ext_quotient K hK d hd.le))

end Dualizing

end
