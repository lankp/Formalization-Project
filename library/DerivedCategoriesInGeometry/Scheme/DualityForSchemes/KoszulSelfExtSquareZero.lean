/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/KoszulSelfExtSquareZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulExtDegreeOneGenerated

/-!
# Degree-one self-Ext classes of a Koszul-regular quotient have square zero

Let `(X, O♯)` be a ringed space and `K` a Koszul complex that resolves the quotient `O♯/I`, read as
a cochain complex. The product of a local section of `H¹(SheafHom(K, K))` with itself is zero, since
it is locally a linear combination of classes of contractions. Graded commutativity would give this
only up to a factor two.

## Main results

* `DCAG.RegularSequence.KoszulChainData.squareZero_id_homologyGradedAlgebra`: this statement.

## References

* [Stacks Project, Tag 0BQY](https://stacks.math.columbia.edu/tag/0BQY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open AlgebraicGeometry HomologicalComplex
open DCAG.ChainComplex DCAG.SheafOfModules

universe u

namespace DCAG.RegularSequence.KoszulChainData

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  {r : ℕ}
  {A : SheafOfModules.TensorExteriorSymmetricAlgebras (Opens.grothendieckTopology ↥X)
    (koszulFreeSheaf Rc r)}
  {φ : koszulFreeSheaf Rc r ⟶
    SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X) Rc)}
  (K : KoszulChainData.{u, u, u} A φ)

/-- The product of a local section of the first cohomology sheaf of `SheafHom^•(K, K)` with itself
is zero. -/
theorem squareZero_id_homologyGradedAlgebra [QuasiIso K.augmentation] :
    SheafOfModules.GradedAlgebra.SquareZero
      (A := homologyGradedAlgebra Rc (cochain Rc K))
      (𝟙 ((endComplex Rc (cochain Rc K)).homology 1)) := by
  intro U s
  refine DCAG.eq_of_forall_lift (R := (structureSheaf Rc).obj)
    (((endComplex Rc (cochain Rc K)).homology (1 + 1)).isSheaf.isSeparated)
    (extGenerator Rc K).val s _ _ ?_
  intro Y f m hm
  refine Eq.trans ((homologyMul Rc (cochain Rc K) (cochain Rc K) (cochain Rc K) 1 1).naturality
    f s s) ?_
  refine Eq.trans ?_ (map_zero _).symm
  refine Eq.trans (congrArg (fun z ↦
    (homologyMul Rc (cochain Rc K) (cochain Rc K) (cochain Rc K) 1 1).app Y z z) hm.symm) ?_
  refine Eq.trans (congrArg (fun z ↦
    (homologyMul Rc (cochain Rc K) (cochain Rc K) (cochain Rc K) 1 1).app Y z z)
    (extGenerator_val_app Rc K Y m)) ?_
  exact homologyMul_contraction_combination Rc K Y.unop (koszulCoord Rc Y m)

end DCAG.RegularSequence.KoszulChainData
