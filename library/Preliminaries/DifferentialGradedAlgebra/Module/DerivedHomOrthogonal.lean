/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedHomOrthogonal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategoryHom
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedHom

/-!
# The derived Hom functor at right orthogonal modules

Let `N` be a differential graded `(A, B)`-bimodule and `I` a differential graded `B`-module such
that `Hom_{K(B, d)}(K, I) = 0` for all acyclic `K`. Then `Hom_B(N, I) ⟶ RHom(N, I)` is an
isomorphism in `D(A, d)`.

## Main results

* `CategoryTheory.Functor.isIso_app_of_bijective_of_isRightDerivedFunctor`: the unit of a right
  derived functor is invertible at `I` if the localization functor is bijective on morphisms to `I`.
* `DifferentialGradedModule.DerivedHomData.isIso_comparison_app_of_rightOrthogonal`: the statement
  above.

## References

* [Stacks Project, Tag 09LI](https://stacks.math.columbia.edu/tag/09LI)
* [Stacks Project, Tag 0CS5](https://stacks.math.columbia.edu/tag/0CS5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ v₃ u₁ u₂ u₃ v w

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {H : Type u₃} [Category.{v₃} H]

/-- The unit of a right derived functor is invertible at an object `I` into which the
localization functor is bijective on morphisms. -/
theorem isIso_app_of_bijective_of_isRightDerivedFunctor (F : C ⥤ H) (L : C ⥤ D)
    (W : MorphismProperty C) [L.IsLocalization W] [F.HasPointwiseRightDerivedFunctor W]
    {RF : D ⥤ H} (α : F ⟶ L ⋙ RF) [RF.IsRightDerivedFunctor α W] (I : C)
    (h : ∀ Y : C, Function.Bijective (L.map : (Y ⟶ I) → (L.obj Y ⟶ L.obj I))) :
    IsIso (α.app I) := by
  simpa using (isPointwiseLeftKanExtensionOfHasPointwiseRightDerivedFunctor RF α W
    (L.obj I)).isIso_ι_app_of_isTerminal _ (costructuredArrowMkIdIsTerminal L I h)

end CategoryTheory.Functor

namespace DifferentialGradedModule

variable {R : Type u₁} [CommRing R] (A : DifferentialGradedAlgebra.{u₁, v} R)
  {H : Type u₃} [Category.{v₃} H]

/-- If every module has a quasi-isomorphism to a module `I` with `Hom_{K(A, d)}(N, I) = 0` for all
acyclic `N`, then every functor on `K(A, d)` has a pointwise right derived functor. -/
theorem hasPointwiseRightDerivedFunctor_of_exists_quasiIso_rightOrthogonal
    (F : HomotopyCategory.{u₁, v, w} A ⥤ H)
    (hres : ∀ M : DifferentialGradedModule.{u₁, v, w} A,
      ∃ (I : DifferentialGradedModule.{u₁, v, w} A) (f : M ⟶ I),
      QuasiIso ((forgetToCochainComplex A).map f) ∧
        (acyclic A).rightOrthogonal ((toHomotopyCategory A).obj I)) :
    F.HasPointwiseRightDerivedFunctor (quasiIsomorphisms A) := by
  rw [← acyclic_trW_eq_quasiIsomorphisms]
  exact (acyclic A).hasPointwiseRightDerivedFunctor_of_rightOrthogonal_resolutions F
    (exists_trW_rightOrthogonal_of_exists_quasiIso_rightOrthogonal A hres)

/-- If there are enough modules `I` with `Hom_{K(A, d)}(N, I) = 0` for all acyclic `N`, then the
unit of a right derived functor is invertible at these modules. -/
theorem isIso_app_of_rightOrthogonal (F : HomotopyCategory.{u₁, v, w} A ⥤ H)
    (hres : ∀ M : DifferentialGradedModule.{u₁, v, w} A,
      ∃ (I : DifferentialGradedModule.{u₁, v, w} A) (f : M ⟶ I),
      QuasiIso ((forgetToCochainComplex A).map f) ∧
        (acyclic A).rightOrthogonal ((toHomotopyCategory A).obj I))
    {RF : (quasiIsomorphisms A).Localization ⥤ H}
    (α : F ⟶ (quasiIsomorphisms A).Q ⋙ RF)
    [RF.IsRightDerivedFunctor α (quasiIsomorphisms A)]
    {I : HomotopyCategory A} (hI : (acyclic A).rightOrthogonal I) :
    IsIso (α.app I) :=
  have := hasPointwiseRightDerivedFunctor_of_exists_quasiIso_rightOrthogonal A F hres
  Functor.isIso_app_of_bijective_of_isRightDerivedFunctor F (quasiIsomorphisms A).Q
    (quasiIsomorphisms A) α I (bijective_q_map_of_rightOrthogonal hI)

namespace DerivedHomData

variable (A B : DifferentialGradedAlgebra.{u₁, u₁} R) {N : DifferentialGradedModule.{u₁, u₁, u₁} B}

/-- The map `Hom_B(N, I) ⟶ RHom(N, I)` is an isomorphism if `Hom_{K(B, d)}(K, I) = 0` for all
acyclic `K`. -/
theorem isIso_comparison_app_of_rightOrthogonal (L : BimoduleStructure A B N)
    (D : DerivedHomData A B N L)
    (hres : ∀ M : DifferentialGradedModule.{u₁, u₁, u₁} B,
      ∃ (I : DifferentialGradedModule.{u₁, u₁, u₁} B) (f : M ⟶ I),
      QuasiIso ((forgetToCochainComplex B).map f) ∧
        (acyclic B).rightOrthogonal ((toHomotopyCategory B).obj I))
    {I : HomotopyCategory B} (hI : (acyclic B).rightOrthogonal I) :
    IsIso (D.comparison.app I) :=
  have := D.isRightDerived
  isIso_app_of_rightOrthogonal B (homToDerivedCategory A B N L) hres D.comparison hI

end DerivedHomData

end DifferentialGradedModule

end
