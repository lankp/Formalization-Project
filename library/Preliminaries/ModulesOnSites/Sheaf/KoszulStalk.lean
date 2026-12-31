/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/KoszulStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Geometry.RingedSpace.Basic
public import Preliminaries.MoreOnAlgebra.RingTheory.Koszul.Defs

/-!
# Bases of exterior powers for the Koszul complex

## Main definitions

* `DCAG.RegularSequence.wedgeBasis`: the basis of the `n`-th exterior power of `A^r` indexed by the
  subsets of `Fin r` with `n` elements.

## Main results

* `DCAG.RegularSequence.koszulD_ιMulti`: the differential of the Koszul complex on an exterior
  product.

## References

* [Stacks Project, Tag 0639](https://stacks.math.columbia.edu/tag/0639)
* [Stacks Project, Tag 062K](https://stacks.math.columbia.edu/tag/062K)
* [Stacks Project, Tag 063B](https://stacks.math.columbia.edu/tag/063B)
* [Stacks Project, Tag 063C](https://stacks.math.columbia.edu/tag/063C)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry

universe u v

namespace DCAG.RegularSequence

variable (X : RingedSpace.{u}) {r : ℕ} (f : Fin r → X.presheaf.obj (op (⊤ : Opens X)))

/-! ### The Koszul complex and change of rings -/

section BaseChange

open scoped ExteriorAlgebra

universe u₁ u₂ u₃

variable {A : Type u₁} [CommRing A] {B : Type u₂} [CommRing B] {r : ℕ}

/-- The basis of the `n`-th exterior power of `A^r` indexed by the subsets of `Fin r` with `n`
elements. -/
noncomputable abbrev wedgeBasis (A : Type u₁) [CommRing A] (r n : ℕ) :
    Module.Basis ↑(Set.powersetCard (Fin r) n) A (⋀[A]^n (Fin r → A)) :=
  Module.Basis.exteriorPower n (Pi.basisFun A (Fin r))

/-- The basis vector of `wedgeBasis A r n` indexed by `t` is the wedge of the standard basis
vectors indexed by the elements of `t` in increasing order. -/
theorem wedgeBasis_apply (A : Type u₁) [CommRing A] (r n : ℕ)
    (t : ↑(Set.powersetCard (Fin r) n)) :
    wedgeBasis A r n t = exteriorPower.ιMulti A n
      (fun j => Pi.single ((Set.powersetCard.ofFinEmbEquiv.symm t) j) (1 : A)) := by
  rw [exteriorPower.basis_apply]
  simp only [exteriorPower.ιMulti_family, Function.comp_def, Pi.basisFun_apply]

/-- The Koszul differential on a wedge of `n + 1` vectors. -/
theorem koszulD_ιMulti {M : Type u₁} [AddCommGroup M] [Module A M]
    (φ : Module.Dual A M) (n : ℕ) (v : Fin (n + 1) → M) :
    Koszul.d φ n (exteriorPower.ιMulti A (n + 1) v) =
      ∑ k : Fin (n + 1), ((-1 : A) ^ (k : ℕ) * φ (v k)) •
        exteriorPower.ιMulti A n (fun j => v (k.succAbove j)) := by
  refine Subtype.ext ?_
  rw [Koszul.d_apply_coe, exteriorPower.ιMulti_apply_coe, Koszul.contraction_ιMulti]
  push_cast
  simp [exteriorPower.ιMulti_apply_coe, Function.comp_def]

end BaseChange

/-! ### The stalk of the Koszul complex of a sequence of global sections -/

section StalkComparison

open scoped ExteriorAlgebra

variable {X}

variable (X)

variable (E : ℕ → PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat RingCat))
  (ξ : ∀ (n : ℕ) (U : Opens X), (E n).obj (op U) ≃ₗ[X.presheaf.obj (op U)]
    (⋀[X.presheaf.obj (op U)]^n (Fin r → X.presheaf.obj (op U))))
  (b : ∀ n : ℕ, (Fin n → Fin r) → (E n).obj (op (⊤ : Opens X)))

/-- The increasing tuple of indices attached to an `n`-element subset of `Fin r`. -/
noncomputable abbrev wedgeIndex (n : ℕ) (t : ↑(Set.powersetCard (Fin r) n)) : Fin n → Fin r :=
  fun j => (Set.powersetCard.ofFinEmbEquiv.symm t) j

end StalkComparison

end DCAG.RegularSequence
