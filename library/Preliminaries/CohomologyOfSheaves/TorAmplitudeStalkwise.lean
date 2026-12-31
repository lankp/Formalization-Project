/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/TorAmplitudeStalkwise.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Preliminaries.SheavesOfModules.Colimits
import Preliminaries.SheavesOfModules.StalkExactness

/-!
# Tor amplitude for a tensor product given as a bifunctor

## Main definitions

* `CategoryTheory.DerivedCategory.HasTorAmplitudeIn`: Tor amplitude in `[a, b]` with respect to a
  bifunctor on the derived category of an abelian category.

## Main results

* `AlgebraicGeometry.SheafOfModules.isZero_iff_forall_isZero_stalkFunctor_obj`: a sheaf of modules
  is zero if and only if its stalks are zero. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe w u

namespace CategoryTheory.DerivedCategory

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory.{w} A]

/-- Let `T` be a bifunctor on `D(A)`, written `⊗^L`. An object `E` of `D(A)` has Tor amplitude in
`[a, b]` if `H^i(E ⊗^L F[0]) = 0` for every object `F` of `A` and every `i` outside `[a, b]`. -/
def HasTorAmplitudeIn (T : DerivedCategory A ⥤ DerivedCategory A ⥤ DerivedCategory A)
    (E : DerivedCategory A) (a b : ℤ) : Prop :=
  ∀ (F : A) (i : ℤ), i ∉ Set.Icc a b →
    IsZero ((DerivedCategory.homologyFunctor A i).obj
      ((T.obj E).obj ((DerivedCategory.singleFunctor A 0).obj F)))

end CategoryTheory.DerivedCategory

namespace AlgebraicGeometry.SheafOfModules

variable {X : TopCat.{u}} (O : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- A sheaf of `O`-modules is zero if and only if its stalk at every point is zero. -/
theorem isZero_iff_forall_isZero_stalkFunctor_obj (M : _root_.SheafOfModules.{u} O) :
    IsZero M ↔ ∀ x : X, IsZero ((stalkFunctor O x).obj M) := by
  refine ⟨fun h x ↦ Functor.map_isZero _ h, fun h ↦ ?_⟩
  have hM : IsZero ((_root_.SheafOfModules.toSheaf O).obj M) :=
    (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).2
      fun x ↦ (isZero_stalkFunctor_obj_iff O x M).1 (h x)
  exact (IsZero.iff_id_eq_zero M).2
    ((_root_.SheafOfModules.toSheaf O).map_injective (hM.eq_of_src _ _))

end AlgebraicGeometry.SheafOfModules

end
