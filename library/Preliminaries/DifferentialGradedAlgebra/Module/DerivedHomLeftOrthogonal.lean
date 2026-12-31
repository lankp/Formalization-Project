/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedHomLeftOrthogonal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategoryHom
public import Preliminaries.DifferentialGradedAlgebra.Module.InternalHomCommShift
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategoryIsoDetection
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedHomFunctor
public import Preliminaries.DifferentialGradedAlgebra.Module.InternalHomShiftFunctor
public import Preliminaries.Tags.StacksAttribute

/-!
# Hom out of a module that is orthogonal to the acyclic modules computes `RHom`

Let `N` be a differential graded `(A, B)`-bimodule such that
`Hom_{K(B, d)}(N, N') ⟶ Hom_{D(B, d)}(N, N')` is bijective for all `N'`. Then
`RHom(N, M) ≅ Hom_B(N, M)`, functorially in the object `M` of `D(B, d)`.

## Main definitions

* `DifferentialGradedModule.homShiftCoyonedaIso`: the isomorphism
  `H^n(Hom_B(N, M)) ≅ Hom_{K(B, d)}(N, M[n])`.

## Main results

* `DifferentialGradedModule.DerivedHomData.isIso_comparison_of_bijective_q_map`: the morphism
  `Hom_B(N, M) ⟶ RHom(N, M)` is an isomorphism.

## References

* [Stacks Project, Tag 0BYW](https://stacks.math.columbia.edu/tag/0BYW)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]

variable (A B : DifferentialGradedAlgebra R) (N : DifferentialGradedModule B)
  (L : BimoduleStructure A B N)

/-- The isomorphism `H^n(Hom_B(N, M)) ≅ Hom_{K(B, d)}(N, M[n])`, natural in the object `M` of
`K(B, d)`. -/
def homShiftCoyonedaIso (n : ℤ) :
    homHomotopyCategoryFunctor A B N L ⋙
        (CategoryTheory.shiftFunctor (HomotopyCategory A) n ⋙
          degreeZeroHomologyOnHomotopy A) ≅
      CategoryTheory.shiftFunctor (HomotopyCategory B) n ⋙
        (linearCoyoneda R (HomotopyCategory B)).obj
          (Opposite.op ((toHomotopyCategory B).obj N)) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((homHomotopyCategoryFunctor A B N L).commShiftIso n).symm
      (degreeZeroHomologyOnHomotopy A) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (CategoryTheory.shiftFunctor (HomotopyCategory B) n)
      (homCohomologyZeroNatIso A B N L)

/-- Let `Hom_{K(B, d)}(N, P) ⟶ Hom_{D(B, d)}(N, P)` be bijective for all `P` and let `t : X ⟶ Y` be
a morphism of `K(B, d)` that is an isomorphism in `D(B, d)`. Then
`Hom_{K(B, d)}(N, X) ⟶ Hom_{K(B, d)}(N, Y)` is bijective. -/
theorem bijective_comp_right_of_bijective_q_map
    (hN : ∀ P : HomotopyCategory B, Function.Bijective
      ((quasiIsomorphisms B).Q.map : ((toHomotopyCategory B).obj N ⟶ P) → _))
    {X Y : HomotopyCategory B} (t : X ⟶ Y)
    (ht : IsIso ((quasiIsomorphisms B).Q.map t)) :
    Function.Bijective (fun f : (toHomotopyCategory B).obj N ⟶ X ↦ f ≫ t) := by
  set Q := (quasiIsomorphisms B).Q
  set M := (toHomotopyCategory B).obj N
  have himage : Function.Bijective (fun g : Q.obj M ⟶ Q.obj X ↦ g ≫ Q.map t) :=
    (asIso (Q.map t)).homToEquiv.bijective
  refine (Function.Bijective.of_comp_iff' (hN Y) _).mp ?_
  convert himage.comp (hN X) using 1
  exact funext fun f ↦ Q.map_comp f t

/-- Let `Hom_{K(B, d)}(N, P) ⟶ Hom_{D(B, d)}(N, P)` be bijective for all `P`. Then `Hom_B(N, -)`
preserves quasi-isomorphisms. -/
theorem isInvertedBy_homToDerivedCategory_of_bijective_q_map
    (hN : ∀ P : HomotopyCategory B, Function.Bijective
      ((quasiIsomorphisms B).Q.map : ((toHomotopyCategory B).obj N ⟶ P) → _)) :
    (quasiIsomorphisms B).IsInvertedBy (homToDerivedCategory A B N L) := by
  intro X Y s hs
  have hQs : IsIso ((quasiIsomorphisms B).Q.map s) :=
    Localization.inverts (quasiIsomorphisms B).Q (quasiIsomorphisms B) s hs
  have hhom : quasiIsomorphisms A ((homHomotopyCategoryFunctor A B N L).map s) := by
    rw [quasiIsomorphisms_iff_forall_isIso_degreeZeroCohomology]
    intro n
    have hshift : IsIso ((quasiIsomorphisms B).Q.map (s⟦n⟧')) :=
      (NatIso.isIso_map_iff ((quasiIsomorphisms B).Q.commShiftIso n) s).2
        (by dsimp; infer_instance)
    have hcoyoneda : IsIso (((linearCoyoneda R (HomotopyCategory B)).obj
        (Opposite.op ((toHomotopyCategory B).obj N))).map (s⟦n⟧')) :=
      (ConcreteCategory.isIso_iff_bijective _).2
        (bijective_comp_right_of_bijective_q_map B N hN (s⟦n⟧') hshift)
    exact (NatIso.isIso_map_iff (homShiftCoyonedaIso A B N L n) s).2 hcoyoneda
  change IsIso ((quasiIsomorphisms A).Q.map ((homHomotopyCategoryFunctor A B N L).map s))
  exact Localization.inverts (quasiIsomorphisms A).Q (quasiIsomorphisms A) _ hhom

namespace DerivedHomData

/-- Let `Hom_{K(B, d)}(N, P) ⟶ Hom_{D(B, d)}(N, P)` be bijective for all `P`. Then
`Hom_B(N, M) ⟶ RHom(N, M)` is an isomorphism in `D(A, d)`, functorially in the object `M` of
`D(B, d)`. -/
@[stacks 0BYW "the comparison under the Hom hypothesis"]
theorem isIso_comparison_of_bijective_q_map (D : DerivedHomData A B N L)
    (hN : ∀ P : HomotopyCategory B, Function.Bijective
      ((quasiIsomorphisms B).Q.map : ((toHomotopyCategory B).obj N ⟶ P) → _)) :
    IsIso D.comparison :=
  let := D.isRightDerived
  Functor.isIso_of_isRightDerivedFunctor_of_inverts D.functor D.comparison
    (isInvertedBy_homToDerivedCategory_of_bijective_q_map A B N L hN)

end DerivedHomData

end DifferentialGradedModule

end
