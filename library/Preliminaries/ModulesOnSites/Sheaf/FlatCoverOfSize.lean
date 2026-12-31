/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatCoverOfSize.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatCoverTensorExactness
import Preliminaries.ModulesOnSites.Sheaf.FlatRetract

/-!
# Flat sheaves of modules in an arbitrary universe

The sections of the sheaves of modules lie in a universe that is independent of the site.

## Main results

* `DCAG.SheafOfModules.FlatCoproduct.isFlat_colimit_ofSize`: a colimit of flat sheaves of modules is
  flat if colimits of its shape are exact.
* `DCAG.SheafOfModules.FlatCover.exists_epi_from_isFlat_ofSize`: every sheaf of modules is a
  quotient of a flat one.

## References

* [Stacks Project, Tag 03ER](https://stacks.math.columbia.edu/tag/03ER)
* [Stacks Project, Tag 03EU](https://stacks.math.columbia.edu/tag/03EU)
* [Stacks Project, Tag 03EW](https://stacks.math.columbia.edu/tag/03EW)
* [Stacks Project, Tag 05NB](https://stacks.math.columbia.edu/tag/05NB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u w

namespace DCAG.SheafOfModules.FlatCoproduct

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- The functor `F ↦ (G ↦ G ⊗ F)` from sheaves of modules to endofunctors preserves colimits. -/
lemma preservesColimitsOfShape_sheafTensor_flip_ofSize (O : Sheaf J CommRingCat.{w})
    (K : Type) [SmallCategory K] :
    PreservesColimitsOfShape K
      (Tensor.sheafTensor.{u, v, w, w, w} O).flip :=
  preservesColimitsOfShape_of_evaluation _ K fun G ↦ by
    have : PreservesColimitsOfSize.{w, w} ((Tensor.sheafTensor.{u, v, w, w, w} O).obj G) :=
      DCAG.SheafOfModules.preservesColimits_sheafTensorObj O G
    have : PreservesColimitsOfSize.{0, 0} ((Tensor.sheafTensor.{u, v, w, w, w} O).obj G) :=
      preservesSmallestColimits_of_preservesColimits _
    rw [flip_comp_evaluation]
    exact this.preservesColimitsOfShape

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- A colimit of flat sheaves of modules is flat if colimits of its shape are exact. -/
theorem isFlat_colimit_ofSize (O : Sheaf J CommRingCat.{w}) {I : Type} [SmallCategory I]
    [HasColimitsOfShape I (_root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O))]
    [HasExactColimitsOfShape I
      (_root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O))]
    (F : I ⥤ _root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O))
    (hF : ∀ i, AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := O) (F.obj i)) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := O) (colimit F) := by
  let := preservesColimitsOfShape_sheafTensor_flip_ofSize O I
  have hcol := exactFunctor_colimit (F ⋙ (Tensor.sheafTensor.{u, v, w, w, w} O).flip)
    fun i ↦ (isFlat_iff_exactFunctor_sheafTensor O (F.obj i)).1 (hF i)
  have preservation : PreservesColimit (F : I ⥤ _root_.SheafOfModules.{w} (Tensor.ringSheaf O))
      (Tensor.sheafTensor.{u, v, w, w, w} O).flip :=
    (preservesColimitsOfShape_sheafTensor_flip_ofSize O I).preservesColimit
  have comparison := @preservesColimitIso _ _ _ _
    (Tensor.sheafTensor.{u, v, w, w, w} O).flip I _ F preservation
    (inferInstance : HasColimit F)
  rw [isFlat_iff_exactFunctor_sheafTensor]
  exact (exactFunctor _ _).prop_of_iso comparison.symm hcol

/-- A colimit of flat sheaves of modules over a finite discrete shape is flat. -/
private theorem isFlat_of_isColimit_discrete_ofSize {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify J AddCommGrpCat.{w}] (O : Sheaf J CommRingCat.{w}) {ι : Type} [Finite ι]
    {F : Discrete ι ⥤ _root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)}
    (hF : ∀ i, AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := O) (F.obj i))
    {c : Cocone F} (hc : IsColimit c) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := O) c.pt := by
  let : Abelian (_root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :=
    AlgebraicGeometry.SheafOfModules.instAbelianSheafOfModules _
  let : HasFiniteBiproducts
      (_root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  have : Fintype ι := Fintype.ofFinite ι
  have : HasFiniteCoproducts
      (_root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :=
    CategoryTheory.Limits.hasFiniteCoproducts_of_hasFiniteBiproducts _
  have : HasColimitsOfShape (Discrete ι)
      (_root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :=
    CategoryTheory.Limits.hasColimitsOfShape_discrete _ ι
  exact FlatRetract.isFlat_of_iso O (hc.coconePointUniqueUpToIso (colimit.isColimit F)).symm
    (isFlat_colimit_ofSize O F hF)

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- A binary biproduct of flat sheaves of modules is flat, being their coproduct. -/
theorem isFlat_biprod_ofSize (O : Sheaf J CommRingCat.{w})
    (M N : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O))
    (hM : AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := O) M)
    (hN : AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := O) N) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := O) (M ⊞ N) := by
  have hpair : ∀ i : Discrete WalkingPair,
      AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := O) ((pair M N).obj i) := by
    rintro ⟨j⟩
    cases j
    exacts [hM, hN]
  have := isFlat_of_isColimit_discrete_ofSize O hpair (BinaryBiproduct.isColimit M N)
  exact this

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- Flatness of sheaves of modules, as a property of objects of `Mod(O)`, holds of a zero
object, namely of the direct sum of the empty family. -/
theorem containsZero_isFlat_ofSize (O : Sheaf J CommRingCat.{w}) :
    ObjectProperty.ContainsZero
      ((fun F ↦ AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := O) F) :
        ObjectProperty (_root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O))) := by
  let : Abelian (_root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :=
    AlgebraicGeometry.SheafOfModules.instAbelianSheafOfModules _
  let : HasFiniteBiproducts
      (_root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  have : HasFiniteCoproducts
      (_root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :=
    CategoryTheory.Limits.hasFiniteCoproducts_of_hasFiniteBiproducts _
  have : HasInitial (_root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :=
    CategoryTheory.Limits.hasColimitsOfShape_discrete _ PEmpty
  exact ⟨_, initialIsInitial.isZero,
    isFlat_of_isColimit_discrete_ofSize O (c := asEmptyCocone (⊥_ _)) (fun i ↦ i.as.elim)
      initialIsInitial⟩

end DCAG.SheafOfModules.FlatCoproduct

namespace DCAG.SheafOfModules.FlatCover


attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- Every sheaf of modules is a quotient of a flat sheaf of modules. -/
theorem exists_epi_from_isFlat_ofSize (R : Sheaf J CommRingCat.{w})
    (M : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} R)) :
    ∃ (N : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} R))
      (p : N ⟶ M), AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := R) N ∧ Epi p :=
  exists_epi_from_isFlat R M

end DCAG.SheafOfModules.FlatCover

end
