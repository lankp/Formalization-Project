/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/TensorPreservesQuasiIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import Mathlib.Algebra.Homology.Localization
public import Preliminaries.CohomologyOfSheaves.KFlat.Defs
import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CohomologyOnSites.DerivedTensor.TensorSymmetry
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport

/-!
# Tensoring with a K-flat complex of sheaves of modules

Let `(C, O)` be a ringed site and `K` a K-flat complex of `O`-modules.

## Main results

* `DCAG.SheafOfModules.IsKFlat.quasiIso_le_inverseImage`: tensoring with `K` preserves
  quasi-isomorphisms, as a containment of morphism properties of the homotopy category.
* `DCAG.SheafOfModules.IsKFlat.tensorRight_preserves_quasiIso`: the same for the functor `- ⊗ K` on
  the homotopy category.
* `DCAG.SheafOfModules.IsKFlat.tensorLeft_preserves_quasiIso`: the same for `K ⊗ -`.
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

namespace DCAG.SheafOfModules

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{w})
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).Additive]
  [∀ X, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).obj X).Additive]
  [∀ (K₁ K₂ : HomologicalComplex
      (SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf R)) (ComplexShape.up ℤ)),
    K₁.HasMapBifunctor K₂ (DCAG.SheafOfModules.Tensor.sheafTensor R) (ComplexShape.up ℤ)]

/-- A triangulated functor on `K(A)` carrying acyclic complexes to acyclic complexes
preserves quasi-isomorphisms. -/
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

/-- **[Stacks, Tag 06YA].** For a K-flat complex `K` of `𝒪`-modules, the exact functor
`F ↦ Tot(F ⊗_𝒪 K)` of `K(Mod(𝒪))` carries quasi-isomorphisms to quasi-isomorphisms. -/
@[stacks 06YA "on the homotopy category, as the tag states it"]
theorem IsKFlat.quasiIso_le_inverseImage
    (K : CochainComplex (SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf R)) ℤ)
    (hK : IsKFlat R K) :
    HomotopyCategory.quasiIso
        (SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf R)) (ComplexShape.up ℤ) ≤
      (HomotopyCategory.quasiIso
          (SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf R))
          (ComplexShape.up ℤ)).inverseImage
        (DCAG.SheafOfModules.Tensor.Reduction.bifunctorPhiR
          (DCAG.SheafOfModules.Tensor.sheafTensor R) K) := by
  let _ := DCAG.SheafOfModules.Tensor.Reduction.bifunctorXiR
    (DCAG.SheafOfModules.Tensor.sheafTensor R) K
  let _ := DCAG.SheafOfModules.Tensor.Reduction.bifunctorPhiR_isTriangulated
    (DCAG.SheafOfModules.Tensor.sheafTensor R) K
  exact quasiIso_le_inverseImage_of_acyclic _ _ (fun _ => rfl) hK

end DCAG.SheafOfModules

-- ===== merged from DCAG.Ch21.Sec17.KFlatTensorQuasiIso =====

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v w

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{w})
  [HasSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} R)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor R)
      (ComplexShape.up ℤ)]

/-- Tensoring with a K-flat complex on the right and totalising preserves
quasi-isomorphisms of the homotopy category. -/
@[stacks 06YP "the K-flat complex as right tensor factor"]
theorem IsKFlat.tensorRight_preserves_quasiIso
    (K : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) ℤ)
    (hK : IsKFlat R K) :
    HomotopyCategory.quasiIso
        (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) (ComplexShape.up ℤ) ≤
      MorphismProperty.inverseImage
        (HomotopyCategory.quasiIso
          (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) (ComplexShape.up ℤ))
        (DCAG.SheafOfModules.Tensor.Reduction.bifunctorPhiR
          (DCAG.SheafOfModules.Tensor.sheafTensor R) K) :=
  IsKFlat.quasiIso_le_inverseImage R K hK

/-- Tensoring with a K-flat complex on the left and totalising preserves
quasi-isomorphisms of the homotopy category. -/
@[stacks 06YP "the K-flat complex as left tensor factor"]
theorem IsKFlat.tensorLeft_preserves_quasiIso
    (K : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) ℤ)
    (hK : IsKFlat R K) :
    HomotopyCategory.quasiIso
        (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) (ComplexShape.up ℤ) ≤
      MorphismProperty.inverseImage
        (HomotopyCategory.quasiIso
          (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) (ComplexShape.up ℤ))
        (DCAG.SheafOfModules.Tensor.Reduction.bifunctorPhi
          (DCAG.SheafOfModules.Tensor.sheafTensor R) K) := by
  let _ := DCAG.SheafOfModules.Tensor.Reduction.bifunctorXi
    (DCAG.SheafOfModules.Tensor.sheafTensor R) K
  let _ := DCAG.SheafOfModules.Tensor.Reduction.bifunctorPhi_isTriangulated
    (DCAG.SheafOfModules.Tensor.sheafTensor R) K
  exact quasiIso_le_inverseImage_of_acyclic _ _ (fun _ => rfl) (IsKFlat.acyclic_tensor_left R hK)

end DCAG.SheafOfModules

end

-- ===== merged from DCAG.Ch21.Sec17.KFlatTensorQuasiIsoComplexes =====

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{w})
  [HasSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} R)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor R)
      (ComplexShape.up ℤ)]

/-- For `K` K-flat and `f` a quasi-isomorphism, the total tensor product `Tot(f ⊗ 1_K)` is a
quasi-isomorphism. -/
@[stacks 06YP "for complexes, the K-flat complex as right tensor factor"]
theorem IsKFlat.quasiIso_tensorComplex_map_app
    (K : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) ℤ)
    (hK : IsKFlat R K)
    {A B : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) ℤ}
    (f : A ⟶ B) (hf : QuasiIso f) :
    QuasiIso (((DCAG.SheafOfModules.Tensor.tensorComplex R).map f).app K) := by
  have h0 : HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map f) :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff f).2 hf
  exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).1
    (MorphismProperty.of_natIso_map
      (e := DCAG.SheafOfModules.Tensor.Reduction.bifunctorPhiRFactors
        (DCAG.SheafOfModules.Tensor.sheafTensor R) K)
      (IsKFlat.tensorRight_preserves_quasiIso R K hK _ h0))

/-- For `K` K-flat and `g` a quasi-isomorphism, the total tensor product `Tot(1_K ⊗ g)` is a
quasi-isomorphism. -/
@[stacks 06YP "for complexes, the K-flat complex as left tensor factor"]
theorem IsKFlat.quasiIso_tensorComplex_obj_map
    (K : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) ℤ)
    (hK : IsKFlat R K)
    {A B : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) ℤ}
    (g : A ⟶ B) (hg : QuasiIso g) :
    QuasiIso (((DCAG.SheafOfModules.Tensor.tensorComplex R).obj K).map g) := by
  have h0 : HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map g) :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff g).2 hg
  exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).1
    (MorphismProperty.of_natIso_map
      (e := DCAG.SheafOfModules.Tensor.Reduction.bifunctorPhiFactors
        (DCAG.SheafOfModules.Tensor.sheafTensor R) K)
      (IsKFlat.tensorLeft_preserves_quasiIso R K hK _ h0))

end DCAG.SheafOfModules

end
