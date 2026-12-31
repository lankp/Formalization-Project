/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Monoidal/PullbackComparisonDevissage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Monoidal.ProjectionFormulaDualizable
public import Preliminaries.MoreOnAlgebra.Devissage.IsoLocusOfNatTrans

/-!
# The comparison map of the projection formula on a compactly generated category

Let `F : C ⥤ D` be a strong monoidal functor between monoidal pretriangulated categories with a
right adjoint `G` that has a right adjoint `a`. Let `C` have direct sums and a family of compact
generators whose shifts have right duals. If the functors involved are exact and commute with direct
sums, then the maps `K ⊗ G E ⟶ G (F K ⊗ E)` and `F K ⊗ a 𝟙 ⟶ a K` are isomorphisms for every `K`.

## Main definitions

* `CategoryTheory.MonoidalProjectionFormula.comparisonUnit`: the natural transformation
  `F K ⊗ a 𝟙 ⟶ a K`

## Main results

* `CategoryTheory.MonoidalProjectionFormula.isIso_projectionFormulaMap`: the projection formula
* `CategoryTheory.MonoidalProjectionFormula.isIso_comparisonUnit_app`: `F K ⊗ a 𝟙 ⟶ a K` is an
  isomorphism

## References

* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
* [Stacks Project, Tag 0A9S](https://stacks.math.columbia.edu/tag/0A9S)
* [Stacks Project, Tag 0A9U](https://stacks.math.columbia.edu/tag/0A9U)
-/

@[expose] public noncomputable section

namespace CategoryTheory.MonoidalProjectionFormula

open MonoidalCategory Limits Pretriangulated ObjectProperty

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C} (adj : F ⊣ G)

/-! ### The projection formula -/

/-- The projection-formula map at a fixed `E`, as a morphism of functors of `K`. -/
@[simps]
def projectionFormulaNatTransLeft (E : D) : tensorRight (G.obj E) ⟶ F ⋙ tensorRight E ⋙ G where
  app K := projectionFormulaMap adj E K
  naturality _ _ f := projectionFormulaMap_naturality_left adj E f

/-- Let `C` have direct sums and a family of compact generators whose shifts have right duals, and
let `K ↦ K ⊗ G E` and `K ↦ G (F K ⊗ E)` be exact and commute with direct sums. Then
`K ⊗ G E ⟶ G (F K ⊗ E)` is an isomorphism for every `K`. -/
theorem isIso_projectionFormulaMap
    [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [HasCoproducts.{v₁} C]
    [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] (M : D)
    [(tensorRight (G.obj M)).CommShift ℤ] [(F ⋙ tensorRight M ⋙ G).CommShift ℤ]
    [(tensorRight (G.obj M)).IsTriangulated] [(F ⋙ tensorRight M ⋙ G).IsTriangulated]
    [∀ J : Type v₁, PreservesColimitsOfShape (Discrete J) (tensorRight (G.obj M))]
    [∀ J : Type v₁, PreservesColimitsOfShape (Discrete J) (F ⋙ tensorRight M ⋙ G)]
    {ι : Type v₁} (E : ι → C) (hEc : ∀ i, IsCompactObject.{v₁} (E i))
    (hE : ∀ Y : C, ((ofObj E).shiftClosure ℤ).rightOrthogonal Y → IsZero Y)
    (hdual : ∀ i (n : ℤ), HasRightDual ((E i)⟦n⟧)) (K : C) :
    IsIso (projectionFormulaMap adj M K) :=
  DCAG.CompactDevissage.isIso_app_of_isCompactlyGenerated_of_forall_shift
    (projectionFormulaNatTransLeft adj M) E hEc hE
    (fun i n ↦ isIso_projectionFormulaMap_of_exactPairing adj _ ((E i)⟦n⟧)ᘁ M) K

/-! ### The comparison map at the unit object -/

variable {a : C ⥤ D} (adj' : G ⊣ a) [∀ (E : D) (K : C), IsIso (projectionFormulaMap adj E K)]

/-- The natural transformation `F K ⊗ a 𝟙 ⟶ a K`: the map `F K ⊗ a 𝟙 ⟶ a (K ⊗ 𝟙)` followed by `a` of
the right unitor. -/
@[simps]
def comparisonUnit : F ⋙ tensorRight (a.obj (𝟙_ C)) ⟶ a where
  app K := comparison adj adj' K (𝟙_ C) ≫ a.map (ρ_ K).hom
  naturality K K' f := by
    dsimp
    rw [comparison_naturality_left_assoc, ← a.map_comp, Category.assoc, ← a.map_comp,
      rightUnitor_naturality]

/-- The map `F K ⊗ a 𝟙 ⟶ a K` is an isomorphism if `K` has a right dual. -/
lemma isIso_comparisonUnit_app_of_exactPairing (K K' : C) [ExactPairing K K'] :
    IsIso ((comparisonUnit adj adj').app K) := by
  have := isIso_comparison_of_exactPairing adj adj' K K' (𝟙_ C)
  rw [comparisonUnit_app]
  infer_instance

/-- Let `C` have direct sums and a family of compact generators whose shifts have right duals, and
let `K ↦ F K ⊗ a 𝟙` and `a` be exact and commute with direct sums. Then `F K ⊗ a 𝟙 ⟶ a K` is an
isomorphism for every `K`. -/
theorem isIso_comparisonUnit_app
    [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [HasCoproducts.{v₁} C]
    [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D]
    [(F ⋙ tensorRight (a.obj (𝟙_ C))).CommShift ℤ] [a.CommShift ℤ]
    [(F ⋙ tensorRight (a.obj (𝟙_ C))).IsTriangulated] [a.IsTriangulated]
    [∀ J : Type v₁, PreservesColimitsOfShape (Discrete J) (F ⋙ tensorRight (a.obj (𝟙_ C)))]
    [∀ J : Type v₁, PreservesColimitsOfShape (Discrete J) a]
    {ι : Type v₁} (E : ι → C) (hEc : ∀ i, IsCompactObject.{v₁} (E i))
    (hE : ∀ Y : C, ((ofObj E).shiftClosure ℤ).rightOrthogonal Y → IsZero Y)
    (hdual : ∀ i (n : ℤ), HasRightDual ((E i)⟦n⟧)) (K : C) :
    IsIso ((comparisonUnit adj adj').app K) :=
  DCAG.CompactDevissage.isIso_app_of_isCompactlyGenerated_of_forall_shift
    (comparisonUnit adj adj') E hEc hE
    (fun i n ↦ isIso_comparisonUnit_app_of_exactPairing adj adj' _ ((E i)⟦n⟧)ᘁ) K

end CategoryTheory.MonoidalProjectionFormula
