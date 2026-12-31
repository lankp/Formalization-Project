/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedCategoryDevissage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; general universes; induction along
a filtration as in property (P); names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategoryCoproducts

/-!
# Dévissage in the derived category of a differential graded algebra

A property of objects of `D(A, d)` that holds for the shifts of `A`, passes to direct sums and
satisfies the two-out-of-three rule in distinguished triangles holds for all objects.

## Main results

* `DifferentialGradedModule.property_of_coproducts_of_two_out_of_three_of_shifts`.

## References

* [Stacks Project, Tag 0FQE](https://stacks.math.columbia.edu/tag/0FQE)
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

universe u v

/-- A property of objects that holds for some object and satisfies the two-out-of-three rule in
distinguished triangles is invariant under isomorphisms. -/
private theorem iso_invariant_of_two_out_of_three {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C] (T : C → Prop)
    (h : ∀ Δ ∈ distTriang C, (T Δ.obj₁ → T Δ.obj₂ → T Δ.obj₃) ∧ (T Δ.obj₁ → T Δ.obj₃ → T Δ.obj₂) ∧
      (T Δ.obj₂ → T Δ.obj₃ → T Δ.obj₁)) {X₀ : C} (h₀ : T X₀) {X Y : C} (e : X ≅ Y) (hX : T X) :
        T Y :=
  (h _ ((Triangle.distinguished_iff_of_isZero₃ (.mk e.hom (0 : Y ⟶ 0) 0) (isZero_zero C)).mpr
    e.isIso_hom)).2.1 hX
    ((h _ (contractible_distinguished X₀)).1 h₀ h₀)

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]

/-- Let `T` be a property of objects of `D(A, d)` such that

1. if `T` holds for the objects `Kᵢ`, then it holds for `⨁ᵢ Kᵢ`;
2. if `T` holds for two of the objects of a distinguished triangle, then it holds for the third;
3. `T` holds for all `A[k]`.

Then `T` holds for all objects of `D(A, d)`. -/
@[stacks 0FQE]
theorem property_of_coproducts_of_two_out_of_three_of_shifts
    (A : DifferentialGradedAlgebra.{u, v} R) (T : derivedCategory.{u, v, v} A → Prop)
    (hsum : ∀ {ι : Type v} (K : ι → derivedCategory.{u, v, v} A), (∀ i, T (K i)) → T (∐ K))
    (htriangle : ∀ Δ : Triangle (derivedCategory.{u, v, v} A), Δ ∈ distinguishedTriangles →
      (T Δ.obj₁ → T Δ.obj₂ → T Δ.obj₃) ∧ (T Δ.obj₁ → T Δ.obj₃ → T Δ.obj₂) ∧
        (T Δ.obj₂ → T Δ.obj₃ → T Δ.obj₁))
    (hshift : ∀ k : ℤ,
      T (((toHomotopyCategory A ⋙ (quasiIsomorphisms A).Q).obj (regularModule A))⟦k⟧)) :
    ∀ K, T K := by
  let L := (quasiIsomorphisms.{u, v, v} A).Q
  let Q := toHomotopyCategory.{u, v, v} A ⋙ L
  have hiso {X Y : derivedCategory.{u, v, v} A} (e : X ≅ Y) : T X → T Y :=
    iso_invariant_of_two_out_of_three T htriangle (hshift 0) e
  have hcoprod {ι : Type v} (N : ι → DifferentialGradedModule.{u, v, v} A)
    (hN : ∀ i, T (Q.obj (N i))) :
      T (Q.obj (directSumObj N)) := by
    classical
    have : HasColimit (Discrete.functor N) := ⟨⟨_, isColimitDirectSumObj N⟩⟩
    exact hiso ((Q.mapIso ((isColimitDirectSumObj N).coconePointUniqueUpToIso
      (coproductIsCoproduct N))).trans
      (PreservesCoproduct.iso Q N)).symm (hsum _ hN)
  have hses {K₁ K₂ K₃ : DifferentialGradedModule.{u, v, v} A} (f : K₁ ⟶ K₂) (g : K₂ ⟶ K₃)
    (h : IsAdmissibleShortExact f g) :=
    htriangle _ (L.map_distinguished _ (isDistinguishedTriangle_associatedTriangle f g h))
  intro K
  obtain ⟨P, f, hf, ⟨F⟩⟩ := exists_propertyP_resolution.{u, v, v} (L.objPreimage K).as
  have : IsIso (Q.map f) := isIso_q_map_toHomotopyCategory_map f
    (quasiIso_of_isQuasiIsomorphism f hf)
  refine hiso (asIso (Q.map f) ≪≫ L.objObjPreimageIso K) ?_
  exact PropertyPFiltration.induction.{u, v, v} (fun M ↦ T (Q.obj M)) (fun e ↦ hiso (Q.mapIso e))
    (fun ι k ↦ hcoprod _ fun i ↦ hiso ((Q.commShiftIso (k i)).app (regularModule A)).symm
      (hshift (k i)))
    (fun _ _ N hN ↦ hcoprod N hN)
    (fun i p h ↦ (hses i p h).2.1) (fun i p h ↦ (hses i p h).1) F

end DifferentialGradedModule
