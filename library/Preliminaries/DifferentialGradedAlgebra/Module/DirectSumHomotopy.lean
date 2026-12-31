/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DirectSumHomotopy.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the homotopy between homomorphisms
from a direct sum; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.DirectSum
public import Preliminaries.DifferentialGradedAlgebra.Module.HomotopyCategory

/-!
# Direct sums in the homotopy category of differential graded modules

A homotopy between homomorphisms from `⨁ᵢ Nᵢ` is a family of homotopies between their restrictions
to the `Nᵢ`. So the direct sum of differential graded modules is also a direct sum in `K(A)`.

## References

* [Stacks Project, Tag 09JR](https://stacks.math.columbia.edu/tag/09JR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum

universe t u v w

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, v} R} {ι : Type t}
  [DecidableEq ι]
  {N : ι → DifferentialGradedModule.{u, v, max t w} A}

/-- The homotopy between homomorphisms from `⨁ᵢ Nᵢ` given by homotopies between their restrictions
to the `Nᵢ`. -/
def directSumHomotopy {T : DifferentialGradedModule.{u, v, max t w} A} {f g : directSumObj N ⟶ T}
    (h : ∀ i, Homotopy (directSumInj N i ≫ f) (directSumInj N i ≫ g)) : Homotopy f g :=
  let H : (directSumObj N).M →ₗ[MulOpposite A.A] T.M :=
    DirectSum.toModule (MulOpposite A.A) ι T.M fun i ↦ (h i).toLinearMap
  have hH (i : ι) (y : (N i).M) : H ((directSumInj N i).toFun y) = (h i).toLinearMap y :=
    DirectSum.toModule_lof (MulOpposite A.A) (φ := fun i ↦ (h i).toLinearMap) i y
  { toLinearMap := H
    map_grading n := fun (x : ⨁ i, (N i).M) hx ↦ by
      classical
      rw [← DirectSum.sum_support_of x]
      refine (map_sum H _ _).symm ▸ Submodule.sum_mem _ fun j _ ↦ ?_
      exact (hH j (x j)).symm ▸ (h j).map_grading n (x j) (hx j)
    homotopy_eq x := by
      induction x using directSumObj_induction with
      | zero =>
        rw [map_zero (directSumObj N).d, map_zero f.toFun, map_zero g.toFun, map_zero H,
          map_zero T.d, sub_zero, add_zero]
      | of i y =>
        rw [← (directSumInj N i).toFun_d_apply, hH, hH]
        exact (h i).homotopy_eq y
      | add x y hx hy =>
        simp only [map_add]
        rw [add_sub_add_comm, hx, hy, add_add_add_comm] }

/-- Two morphisms in `K(A)` from `⨁ᵢ Nᵢ` are equal if their restrictions to the `Nᵢ` are. -/
theorem directSum_homotopyCategory_hom_ext {Y : HomotopyCategory A}
    (f g : (toHomotopyCategory A).obj (directSumObj N) ⟶ Y)
    (hfg : ∀ i, (toHomotopyCategory A).map (directSumInj N i) ≫ f =
      (toHomotopyCategory A).map (directSumInj N i) ≫ g) : f = g := by
  obtain ⟨f, rfl⟩ := (toHomotopyCategory A).map_surjective (X := directSumObj N) (Y := Y.as) f
  obtain ⟨g, rfl⟩ := (toHomotopyCategory A).map_surjective (X := directSumObj N) (Y := Y.as) g
  have h (i : ι) : Homotopic (directSumInj N i ≫ f) (directSumInj N i ≫ g) :=
    (toHomotopyCategory_map_eq_iff _ _).mp
      ((Functor.map_comp _ _ _).trans ((hfg i).trans (Functor.map_comp _ _ _).symm))
  exact (toHomotopyCategory_map_eq_iff f g).mpr ⟨directSumHomotopy fun i ↦ (h i).some⟩

variable (N) in
/-- The direct sum of differential graded modules is a direct sum in `K(A)`. -/
def isColimitToHomotopyCategoryDirectSumObj :
    IsColimit ((toHomotopyCategory A).mapCocone (Cofan.mk (directSumObj N) (directSumInj N))) := by
  refine IsColimit.ofExistsUnique fun s ↦ ?_
  choose g hg using fun i ↦ (toHomotopyCategory A).map_surjective (X := N i) (Y := s.pt.as)
    (s.ι.app ⟨i⟩)
  have h (i : ι) : (toHomotopyCategory A).map (directSumInj N i) ≫ (toHomotopyCategory A).map
    (directSumDesc g) =
      s.ι.app ⟨i⟩ :=
    (Functor.map_comp _ _ _).symm.trans ((congrArg _ (directSumInj_comp_directSumDesc g i)).trans
      (hg i))
  exact ⟨(toHomotopyCategory A).map (directSumDesc g), fun ⟨i⟩ ↦ h i,
    fun m hm ↦ directSum_homotopyCategory_hom_ext _ _ fun i ↦ (hm ⟨i⟩).trans (h i).symm⟩

end DifferentialGradedModule
