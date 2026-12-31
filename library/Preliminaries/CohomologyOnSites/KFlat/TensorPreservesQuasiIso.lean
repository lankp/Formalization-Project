/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/TensorPreservesQuasiIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Mathlib.Algebra.Homology.Localization
public import Preliminaries.CohomologyOfSheaves.KFlat.Defs
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.TotalComplexDescent
import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Preliminaries.CohomologyOnSites.DerivedTensor.TensorSymmetry
import Preliminaries.MoreOnAlgebra.KFlat.BifunctorLocalization
import Preliminaries.Tags.StacksAttribute

/-!
# Tensoring with a K-flat complex preserves quasi-isomorphisms

Let `R` be a sheaf of commutative rings on a site and `K` a K-flat complex of `R`-modules.

## Main results

* `DCAG.SheafOfModules.IsKFlat.quasiIso_le_inverseImage_bifunctorPhiR`: the functor `- ⊗ K` on the
  homotopy category preserves quasi-isomorphisms.
* `DCAG.SheafOfModules.IsKFlat.quasiIso_le_inverseImage_bifunctorPhi`: so does the functor `K ⊗ -`.
* `DCAG.SheafOfModules.IsKFlat.quasiIso_tensorComplex_map_app`: `f ⊗ K` is a quasi-isomorphism of
  complexes if `f` is.
* `DCAG.SheafOfModules.IsKFlat.quasiIso_tensorComplex_obj_map`: `K ⊗ g` is a quasi-isomorphism of
  complexes if `g` is.

## References

* [Stacks Project, Tag 06YA](https://stacks.math.columbia.edu/tag/06YA)
* [Stacks Project, Tag 06YP](https://stacks.math.columbia.edu/tag/06YP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace DCAG.SheafOfModules

/-- A triangulated functor `K(A) ⥤ K(A)` that preserves acyclic complexes preserves
quasi-isomorphisms. -/
private theorem quasiIso_le_inverseImage_of_acyclic {A : Type*} [Category A] [Abelian A]
    (Φ : HomotopyCategory A (ComplexShape.up ℤ) ⥤ HomotopyCategory A (ComplexShape.up ℤ))
    [Φ.CommShift ℤ] [Φ.IsTriangulated] (G : CochainComplex A ℤ → CochainComplex A ℤ)
    (hΦ : ∀ L, Φ.obj ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj L) =
      (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj (G L))
    (hG : ∀ L, L.Acyclic → (G L).Acyclic) :
    HomotopyCategory.quasiIso A (ComplexShape.up ℤ) ≤
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).inverseImage Φ := by
  rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  have hobj : HomotopyCategory.subcategoryAcyclic A ≤
      (HomotopyCategory.subcategoryAcyclic A).inverseImage Φ := by
    intro X hX
    obtain ⟨L, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
    rw [ObjectProperty.prop_inverseImage_iff, hΦ]
    rw [HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic] at hX ⊢
    exact hG L hX
  intro X Y f hf
  rw [MorphismProperty.inverseImage_iff,
    ← ObjectProperty.inverseImage_trW_iff (P := HomotopyCategory.subcategoryAcyclic A) (F := Φ)]
  exact ObjectProperty.trW_monotone hobj _ hf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{w})
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(Tensor.sheafTensor.{u, v, w, w, w} R).Additive]
  [∀ M, ((Tensor.sheafTensor.{u, v, w, w, w} R).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor R) (ComplexShape.up ℤ)]
  (K : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf R)) ℤ) (hK : IsKFlat R K)

include hK

/-- For a K-flat complex `K`, the functor `- ⊗ K` on the homotopy category preserves
quasi-isomorphisms. -/
@[stacks 06YA "on the homotopy category, as the tag states it",
  stacks 06YP "the K-flat complex as right tensor factor"]
theorem IsKFlat.quasiIso_le_inverseImage_bifunctorPhiR :
    HomotopyCategory.quasiIso (SheafOfModules.{w} (Tensor.ringSheaf R)) (ComplexShape.up ℤ) ≤
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)).inverseImage
        (Tensor.Reduction.bifunctorPhiR (Tensor.sheafTensor R) K) :=
  let _ := Tensor.Reduction.bifunctorXiR (Tensor.sheafTensor R) K
  have := Tensor.Reduction.bifunctorPhiR_isTriangulated (Tensor.sheafTensor R) K
  quasiIso_le_inverseImage_of_acyclic _ _ (fun _ ↦ rfl) hK

/-- For a K-flat complex `K`, the functor `K ⊗ -` on the homotopy category preserves
quasi-isomorphisms. -/
@[stacks 06YP "the K-flat complex as left tensor factor"]
theorem IsKFlat.quasiIso_le_inverseImage_bifunctorPhi :
    HomotopyCategory.quasiIso (SheafOfModules.{w} (Tensor.ringSheaf R)) (ComplexShape.up ℤ) ≤
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)).inverseImage
        (Tensor.Reduction.bifunctorPhi (Tensor.sheafTensor R) K) :=
  let _ := Tensor.Reduction.bifunctorXi (Tensor.sheafTensor R) K
  have := Tensor.Reduction.bifunctorPhi_isTriangulated (Tensor.sheafTensor R) K
  quasiIso_le_inverseImage_of_acyclic _ _ (fun _ ↦ rfl) (IsKFlat.acyclic_tensor_left R hK)

variable {A B : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf R)) ℤ}

/-- If `K` is K-flat and `f` is a quasi-isomorphism of complexes, then so is `Tot(f ⊗ K)`. -/
@[stacks 06YP "for complexes, the K-flat complex as right tensor factor"]
theorem IsKFlat.quasiIso_tensorComplex_map_app (f : A ⟶ B) (hf : QuasiIso f) :
    QuasiIso (((Tensor.tensorComplex R).map f).app K) :=
  CochainComplex.KFlatBifunctor.quasiIso_of_kFlat (Tensor.sheafTensor R) K hK f hf

/-- If `K` is K-flat and `g` is a quasi-isomorphism of complexes, then so is `Tot(K ⊗ g)`. -/
@[stacks 06YP "for complexes, the K-flat complex as left tensor factor"]
theorem IsKFlat.quasiIso_tensorComplex_obj_map (g : A ⟶ B) (hg : QuasiIso g) :
    QuasiIso (((Tensor.tensorComplex R).obj K).map g) :=
  CochainComplex.KFlatBifunctor.quasiIso_of_kFlatLeft (Tensor.sheafTensor R) K
    (IsKFlat.acyclic_tensor_left R hK) g hg

end DCAG.SheafOfModules

end
