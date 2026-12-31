/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/FlatTensorComplexGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; one general
statement; docstrings.
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Preliminaries.CohomologyOnSites.DerivedTensor.Interface
public import Preliminaries.ModulesOnSites.FlatTensorProduct
public import Preliminaries.ModulesOnSites.Sheaf.FlatRetract
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits

/-!
# The total tensor complex of complexes of flat modules

Let `O` be a sheaf of commutative rings on a site, and let `K` and `L` be complexes of flat
`O`-modules. The terms of `Tot(K ⊗ L)` are direct sums of the flat modules `K^p ⊗ L^q`, so they are
flat.

## Main results

* `DCAG.Sheaves.DerivedPullback.isFlat_tensorComplex_X`

## References

* [Stacks Project, Tag 03EU](https://stacks.math.columbia.edu/tag/03EU)
* [Stacks Project, Tag 0G6Q](https://stacks.math.columbia.edu/tag/0G6Q)
* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

namespace DCAG.Sheaves.DerivedPullback

universe v u w

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (O : Sheaf J CommRingCat.{w})

/-- A direct sum of flat modules over a type in the lowest universe is flat. -/
private theorem isFlat_coproduct {ι : Type} (F : ι → SheafOfModules.{w} (ringSheaf.{u, v, w} O))
    [HasCoproduct F] (hF : ∀ i, SheafOfModules.IsFlat.{v, u, w, w} (O := O) (F i)) :
    SheafOfModules.IsFlat.{v, u, w, w} (O := O) (∐ F) := by
  let G : ULift.{w} ι → SheafOfModules.{w} (ringSheaf.{u, v, w} O) := fun i ↦ F i.down
  let _ : HasCoproduct G := hasCoproduct_of_equiv_of_iso F G Equiv.ulift fun _ ↦ Iso.refl _
  refine DCAG.SheafOfModules.FlatRetract.isFlat_of_iso O ?_
    (DCAG.SheafOfModules.FlatColimits.isFlat_coproduct (O := O) G fun i ↦ hF i.down)
  exact
    { hom := Sigma.desc fun i ↦ Sigma.ι F i.down
      inv := Sigma.desc fun i ↦ Sigma.ι G (ULift.up i)
      hom_inv_id := by apply colimit.hom_ext; rintro ⟨i⟩; simp [G]
      inv_hom_id := by apply colimit.hom_ext; rintro ⟨i⟩; simp [G] }

/-- The total tensor complex of two complexes of flat modules has flat terms. -/
theorem isFlat_tensorComplex_X (K L : CochainComplex (SheafOfModules.{w} (ringSheaf O)) ℤ)
    (hK : ∀ i : ℤ, SheafOfModules.IsFlat.{v, u, w, w} (O := O) (K.X i))
    (hL : ∀ i : ℤ, SheafOfModules.IsFlat.{v, u, w, w} (O := O) (L.X i)) (n : ℤ) :
    SheafOfModules.IsFlat.{v, u, w, w} (O := O)
      ((((DCAG.SheafOfModules.Tensor.tensorComplex O).obj K).obj L).X n) :=
  isFlat_coproduct O _ fun j ↦ DCAG.SheafOfModules.FlatTensor.isFlat_tensor (K.X j.1.1)
    (L.X j.1.2) (hK _) (hL _)

end DCAG.Sheaves.DerivedPullback

end
