/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/KFlat/QuasiIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import Preliminaries.MoreOnAlgebra.Homology.KFlat
public import Preliminaries.MoreOnAlgebra.TensorComplex.Monoidal
public import Preliminaries.Tags.StacksAttribute

/-!
# K-flat tensor products preserve quasi-isomorphisms

Let `R` be a commutative ring and `K` a K-flat cochain complex of `R`-modules. Tensoring with
`K` and taking the total complex sends quasi-isomorphisms in the homotopy category
`K(Mod_R)` to quasi-isomorphisms.

## Main results

* `CochainComplex.KFlat.kFlat_tright_preserves_quasiIso`: the tensor-total functor
  `CochainComplex.tright K` associated to a K-flat complex `K` preserves quasi-isomorphisms.

## References

* [The Stacks Project, Tag 06Y0](https://stacks.math.columbia.edu/tag/06Y0)
-/

@[expose] public section

open CategoryTheory

namespace CochainComplex.KFlat

universe u v

/-- Tensoring with a K-flat complex and taking the total complex preserves
quasi-isomorphisms in the homotopy category. -/
@[stacks 06Y0]
theorem kFlat_tright_preserves_quasiIso {R : Type u} [CommRing R]
    (K : CochainComplex (ModuleCat.{max u v} R) ℤ) (hK : K.KFlat) :
    HomotopyCategory.quasiIso (ModuleCat.{max u v} R) (ComplexShape.up ℤ) ≤
      (HomotopyCategory.quasiIso (ModuleCat.{max u v} R) (ComplexShape.up ℤ)).inverseImage
        (CochainComplex.tright K) := by
  obtain ⟨_, _⟩ := TotalTensorComplex.tright_isTriangulated K
  rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  let P := HomotopyCategory.subcategoryAcyclic (ModuleCat.{max u v} R)
  have hobj : P ≤ P.inverseImage (CochainComplex.tright K) := by
    intro X hX
    obtain ⟨L, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
    rw [ObjectProperty.prop_inverseImage_iff]
    change HomotopyCategory.subcategoryAcyclic _
      ((HomotopyCategory.quotient _ _).obj L) at hX
    change HomotopyCategory.subcategoryAcyclic _
      ((HomotopyCategory.quotient _ _).obj ((CochainComplex.trightCochain K).obj L))
    rw [HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic] at hX ⊢
    exact hK L hX
  intro X Y f hf
  rw [MorphismProperty.inverseImage_iff]
  rw [← ObjectProperty.inverseImage_trW_iff (P := P) (F := CochainComplex.tright K)]
  exact ObjectProperty.trW_monotone hobj _ hf

end CochainComplex.KFlat
