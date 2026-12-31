/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/DiagonalComplementDistinct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.DiagonalComplementObj

/-!
# The projections of the complement of the diagonals are distinct

## Main results

* `AlgebraicGeometry.Space.SpacesEtale.comp_yoneda_map_diagonalComplementProj_ne`: a nonempty `T`
  over the complement `V` of the diagonals has distinct composites with the projections `V ⟶ W`.

## References

* [Stacks Project, Tag 0726](https://stacks.math.columbia.edu/tag/0726)
* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The point of the spectrum of a field, as an algebraic space. -/
def fieldSpecPoint {K : Type u} [Field K] (hK : B.Contains (Spec (.of K)))
    (b : Spec (.of K) ⟶ S) :
    points B S hS (yoneda.obj (siteObject B S hS hK b)) :=
  FieldValuedPoint.class B S hS _
    { carrier := K, contained := hK, toBase := b, value := 𝟙 (siteObject B S hS hK b) }

namespace SpacesEtale

variable (X : AlgebraicSpaces B S hS)

/-- A morphism `h` to the power `Uⁿ` over `X` maps to the diagonal under the pair of projections `i`
and `j` if and only if its components `i` and `j` are equal. -/
theorem comp_projPair_eq_iff (U : SpacesEtale B S hS X) (n : ℕ) (i j : Fin n)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (h : F ⟶ (underlying B S hS X (selfProd B S hS X U n)).obj)
    (v : F ⟶ (underlying B S hS X U).obj) :
    h ≫ ((toSpaces B S hS X).map (projPair B S hS X U n i j)).hom =
        v ≫ ((toSpaces B S hS X).map (diagTwo B S hS X U)).hom ↔
      h ≫ ((toSpaces B S hS X).map (Pi.π (fun _ : Fin n ↦ U) i)).hom = v ∧
        h ≫ ((toSpaces B S hS X).map (Pi.π (fun _ : Fin n ↦ U) j)).hom = v := by
  have sq := AlgebraicSpaces.isPullback_hom B S hS (isPullback_toSpaces_prodTwo B S hS X U)
  have hid : ((toSpaces B S hS X).map (𝟙 U)).hom = 𝟙 _ :=
    congrArg (fun f ↦ f.hom) ((toSpaces B S hS X).map_id U)
  have h₁ := hom_toSpaces_map_comp B S hS X (diagTwo B S hS X U)
    (pullback.fst (toFinal B S hS U) (toFinal B S hS U))
  have h₂ := hom_toSpaces_map_comp B S hS X (diagTwo B S hS X U)
    (pullback.snd (toFinal B S hS U) (toFinal B S hS U))
  rw [diagTwo_comp_fst, hid] at h₁
  rw [diagTwo_comp_snd, hid] at h₂
  rw [← projPair_comp_fst B S hS X U n i j, ← projPair_comp_snd B S hS X U n i j,
    hom_toSpaces_map_comp, hom_toSpaces_map_comp]
  refine ⟨fun e ↦ ⟨?_, ?_⟩, fun e ↦ sq.hom_ext ?_ ?_⟩
  · rw [← Category.assoc, e, Category.assoc, ← h₁, Category.comp_id]
  · rw [← Category.assoc, e, Category.assoc, ← h₂, Category.comp_id]
  · rw [Category.assoc, e.1, Category.assoc, ← h₁, Category.comp_id]
  · rw [Category.assoc, e.2, Category.assoc, ← h₂, Category.comp_id]

/-- Let `F` have a point. The composites of a morphism from `F` to the complement of the diagonals
with two different projections are different. -/
theorem comp_diagonalComplementπ_ne (U : SpacesEtale B S hS X) (n : ℕ)
    (hsep : IsSeparated B S hS U.obj.hom.hom)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (g : F ⟶ (underlying B S hS X (diagonalComplement B S hS X U n hsep)).obj)
    (t : points B S hS F) {i j : Fin n} (hij : i ≠ j) :
    g ≫ ((toSpaces B S hS X).map (diagonalComplementπ B S hS X U n hsep i)).hom ≠
      g ≫ ((toSpaces B S hS X).map (diagonalComplementπ B S hS X U n hsep j)).hom := by
  intro heq
  have hπ := hom_toSpaces_map_diagonalComplementπ B S hS X U n hsep
  have hpair := (comp_projPair_eq_iff B S hS X U n i j
    (g ≫ ((toSpaces B S hS X).map (diagonalComplementι B S hS X U n hsep)).hom) _).2
    ⟨(Category.assoc _ _ _).trans (congrArg (g ≫ ·) (hπ i).symm),
      (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (hπ j).symm).trans heq.symm)⟩
  -- every point of the source has equal components `i` and `j`
  have hcol : pointsMap B S hS F (g ≫ ((toSpaces B S hS X).map
      (diagonalComplementι B S hS X U n hsep)).hom) t ∈ collisionPoints B S hS X U n i j := by
    rw [collisionPoints, Set.mem_preimage, ← pointsMap_comp_apply, hpair, pointsMap_comp_apply]
    exact ⟨_, rfl⟩
  rw [pointsMap_comp_apply] at hcol
  exact (mem_diagonalComplementPoints_iff B S hS X U n _).1
    (mem_diagonalComplementPoints_pointsMap_diagonalComplementι B S hS X U n hsep
      (pointsMap B S hS F g t)) i j hij hcol

/-- Let `V` represent the complement of the diagonals of the chart `W`, and let `F` have a point.
The composites of `F ⟶ V` with two different projections `V ⟶ W` are different. -/
theorem comp_yoneda_map_diagonalComplementProj_ne (W : BigFppfOver B S hS)
    (c : yoneda.obj W ⟶ X.obj) (hc : IsEtale B S hS c) (hsep : IsSeparated B S hS c) (n : ℕ)
    (V : BigFppfOver B S hS)
    (e : yoneda.obj V ≅ (underlying B S hS X
      (diagonalComplement B S hS X (chartObj B S hS X W c hc) n hsep)).obj)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (g : F ⟶ yoneda.obj V)
    (t : points B S hS F) {i j : Fin n} (hij : i ≠ j) :
    g ≫ yoneda.map (diagonalComplementProj B S hS X W c hc hsep n V e i) ≠
      g ≫ yoneda.map (diagonalComplementProj B S hS X W c hc hsep n V e j) := by
  have key := comp_diagonalComplementπ_ne B S hS X (chartObj B S hS X W c hc) n hsep
    (g ≫ e.hom) t hij
  rw [yoneda_map_diagonalComplementProj B S hS X W c hc hsep n V e i,
    yoneda_map_diagonalComplementProj B S hS X W c hc hsep n V e j]
  intro heq
  refine key ?_
  rw [Category.assoc, Category.assoc]
  exact heq

end SpacesEtale

end AlgebraicGeometry.Space

end
