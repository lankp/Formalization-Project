/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedSheaf/EmptySupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import SchemeTheory.LimitsOfSchemes.LocalSchemesFpqcCover.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import Preliminaries.DerivedCategories.RightDerivedBiprod
public import Preliminaries.SheavesOfModules.InvertibleDual.Evaluation
public import Preliminaries.SheavesOnSpaces.OneDimensionalLocal.Basic
public import Preliminaries.Topology.Dimension.Krull
public import SchemeTheory.ConstructionsOfSchemes.DevissageNoetherian.EmptySupportVanishing
public import SchemeTheory.Varieties.EulerCharIso.Basic
public import SchemeTheory.Varieties.TwistedSheaf.Polynomial

/-!
# Euler characteristics of twists of a coherent sheaf with empty support

A sheaf of modules with empty support is zero, and so are its twists by invertible sheaves. Hence
the Euler characteristics of the twists of a coherent sheaf with empty support are all zero.

## Main results

* `DCAG.SheafOfModules.isZero_tensorSheaf_of_isZero`: the tensor product of a zero module with an
  invertible sheaf is zero.
* `AlgebraicGeometry.eulerCharacteristic_eq_zero_of_isZero`: the Euler characteristic of a zero
  module is zero.
* `AlgebraicGeometry.topologicalKrullDim_supp_eq_bot_iff`: the dimension of the support is `⊥` if
  and only if the support is empty.
* `AlgebraicGeometry.isZero_twistedSheaf_of_isZero`: the twists of a zero module are zero.
* `AlgebraicGeometry.exists_eulerPolynomial_twistedSheaf_of_supp_eq_empty`: for empty support, the
  Euler characteristics of the twists are the values of the polynomial zero.

## References

* [Stacks Project, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM)
* [Stacks Project, Tag 0BEJ](https://stacks.math.columbia.edu/tag/0BEJ)
* [Stacks Project, Tag 056J](https://stacks.math.columbia.edu/tag/056J)
-/

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace

universe v u

namespace DCAG.SheafOfModules

/-- The tensor product of a zero module with an invertible sheaf of modules is zero. -/
theorem isZero_tensorSheaf_of_isZero {X : AlgebraicGeometry.Scheme.{u}} (M A : X.Modules)
    [hA : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    (hM : IsZero M) :
    IsZero (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
      X.presheaf (forget₂ CommRingCat RingCat) X.ringCatSheaf.2⟩).obj M).obj A) :=
  let T := (DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
    X.presheaf (forget₂ CommRingCat RingCat) X.ringCatSheaf.2⟩).obj A
  have : T.IsEquivalence :=
    (isInvertible_iff_tensorLeftFunctor_isEquivalence X.presheaf X.ringCatSheaf.2 A).mp hA
  (T.map_isZero hM).of_iso (tensorSheafBraiding X.presheaf X.ringCatSheaf.2 M A)

end DCAG.SheafOfModules

namespace AlgebraicGeometry

section EulerCharacteristic

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The Euler characteristic of a zero module is zero. -/
theorem eulerCharacteristic_eq_zero_of_isZero [IsProper f] (G : X.Modules)
    (hG : SheafOfModules.IsCoherent G) (h : IsZero G) :
    eulerCharacteristic k f G = 0 := by
  rw [eulerCharacteristic_eq_finsum]
  refine finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_
  have := ModuleCat.subsingleton_of_isZero (isZero_cohomologyOverField_of_isZero k f h n)
  simp [Module.finrank_zero_of_subsingleton]

end EulerCharacteristic

/-- The dimension of the support of a module is `⊥` if and only if the support is empty. -/
theorem topologicalKrullDim_supp_eq_bot_iff {X : Scheme.{u}} (F : X.Modules) :
    topologicalKrullDim (SheafOfModules.supp F) = ⊥ ↔ SheafOfModules.supp F = ∅ := by
  rw [topologicalKrullDim_eq_bot_iff_isEmpty, Set.isEmpty_coe_sort]

section Twists

variable {X : Scheme.{u}} {r : ℕ} (L : Fin r → X.Modules)
  [∀ i, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L i)]

/-- The twist of a zero module along a list is zero. -/
theorem isZero_twistList_of_isZero (e : Fin r → ℤ) :
    ∀ (l : List (Fin r)) (M : X.Modules), IsZero M → IsZero (twistList L e l M)
  | [], _, hM => hM
  | i :: t, M, hM =>
    have := DCAG.SheafOfModules.TensorPower.isInvertible_tensorPower X.presheaf
      X.ringCatSheaf.2 (L i) (e i)
    isZero_twistList_of_isZero e t _ (DCAG.SheafOfModules.isZero_tensorSheaf_of_isZero M _ hM)

/-- The twists of a zero module are zero. -/
theorem isZero_twistedSheaf_of_isZero {F : X.Modules} (hF : IsZero F) (n : Fin r → ℤ) :
    IsZero (twistedSheaf F L n) :=
  isZero_twistList_of_isZero L n (List.finRange r) F hF

end Twists

attribute [local instance] twistedSheaf_isCoherent

/-- For a coherent sheaf `ℱ` with empty support on a proper scheme over a field, the Euler
characteristics of the twists of `ℱ` are the values of a rational polynomial which is zero. -/
theorem exists_eulerPolynomial_twistedSheaf_of_supp_eq_empty (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] {r : ℕ} (L : Fin r → X.Modules)
    [∀ i, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L i)] (F : X.Modules)
    (hF : SheafOfModules.IsCoherent F) (hsupp : SheafOfModules.supp F = ∅) :
    ∃ P : MvPolynomial (Fin r) ℚ,
      (P = 0 ∨ (P.totalDegree : WithBot ℕ∞) ≤
        topologicalKrullDim (SheafOfModules.supp F)) ∧
      ∀ n : Fin r → ℤ, MvPolynomial.eval (fun j ↦ (n j : ℚ)) P
        = (eulerCharacteristic k f (twistedSheaf F L n) : ℚ) := by
  refine ⟨0, Or.inl rfl, fun n ↦ ?_⟩
  rw [map_zero, eulerCharacteristic_eq_zero_of_isZero k f _ (twistedSheaf_isCoherent F L n)
    (isZero_twistedSheaf_of_isZero L (SheafOfModules.isZero_of_supp_eq_empty F hsupp) n),
    Int.cast_zero]

end AlgebraicGeometry

end
