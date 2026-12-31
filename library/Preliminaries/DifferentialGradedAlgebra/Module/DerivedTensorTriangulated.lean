/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedTensorTriangulated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.DifferentialGradedAlgebra.Module.HomotopyLifting
public import Preliminaries.Categories.EqToHomAbsorption
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Mathlib.LinearAlgebra.FreeProduct.Basic
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerivedTriangulated
public import Preliminaries.Categories.Localization.LeftDerivedByResolutions
public import Preliminaries.DerivedCategories.OrthogonalResolutions
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorTriangulated
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategoryHom
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorFunctor
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange

/-!
# The derived tensor product with a differential graded bimodule is exact

Let `N` be a differential graded `(A, B)`-bimodule. The functor `- ⊗_A^𝐋 N : D(A, d) ⥤ D(B, d)`
commutes with shifts and is exact.

## Main results

* `DifferentialGraded.Bimodule.isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal`: the morphism
  `P ⊗_A^𝐋 N ⟶ P ⊗_A N` is an isomorphism if `Hom_{K(A, d)}(P, M) = 0` for all acyclic `M`.
* `DifferentialGraded.Bimodule.derivedTensorFunctor_isTriangulated`: `- ⊗_A^𝐋 N` is exact.

## References

* [Stacks Project, Tag 09LS](https://stacks.math.columbia.edu/tag/09LS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Pretriangulated

universe u

variable {R : Type u} [CommRing R]

namespace DifferentialGradedModule

/-- Every object `X` of `K(A, d)` has a quasi-isomorphism `P ⟶ X` such that
`Hom_{K(A, d)}(P, M) = 0` for all acyclic `M`. -/
theorem exists_quasiIsomorphisms_leftOrthogonal
    (A : DifferentialGradedAlgebra.{u, u} R) (X : HomotopyCategory.{u, u, u} A) :
    ∃ (P : HomotopyCategory A) (_ : (acyclic A).leftOrthogonal P) (s : P ⟶ X),
      quasiIsomorphisms A s := by
  obtain ⟨P, s, hs, hP⟩ := exists_trW_leftOrthogonal_of_exists_quasiIso_leftOrthogonal A
    (exists_quasiIso_leftOrthogonal_acyclic A) X
  exact ⟨P, hP, s, acyclic_trW_eq_quasiIsomorphisms A ▸ hs⟩

end DifferentialGradedModule

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule

variable {A B : DifferentialGradedAlgebra.{u, u} R}

/-- If `Hom_{K(A, d)}(X, M) = 0` for all acyclic `M`, then `X ⊗_A^𝐋 N ⟶ X ⊗_A N` is an isomorphism.
-/
theorem isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal (N : Bimodule A B)
    (X : HomotopyCategory A) (hX : (acyclic A).leftOrthogonal X) :
    IsIso ((derivedTensorFunctorCounit N).app X) :=
  LeftDerivedByResolutions.isIso_app_of_resolutions (quasiIsomorphisms A)
    (acyclic A).leftOrthogonal (exists_quasiIsomorphisms_leftOrthogonal A)
    (tensorFunctorToDerivedCategory N)
    (fun s hs hX hY ↦
      have : IsIso s := (acyclic A).isIso_of_trW_of_leftOrthogonal s
        (acyclic_trW_eq_quasiIsomorphisms A ▸ hs) hX hY
      inferInstance)
    (quasiIsomorphisms A).Q (derivedTensorFunctor N) (derivedTensorFunctorCounit N) X hX

/-- The functor `- ⊗_A^𝐋 N` commutes with shifts. -/
@[instance_reducible]
instance derivedTensorFunctorCommShift (N : Bimodule A B) :
    (derivedTensorFunctor N).CommShift ℤ :=
  DCAG.PseudoCoherence.leftDerivedCommShift (derivedTensorFunctor N)
    (derivedTensorFunctorCounit N) (quasiIsomorphisms A) ℤ

/-- The morphism `- ⊗_A^𝐋 N ⟶ - ⊗_A N` commutes with shifts. -/
instance derivedTensorFunctorCounit_commShift (N : Bimodule A B) :
    NatTrans.CommShift (derivedTensorFunctorCounit N) ℤ :=
  DCAG.PseudoCoherence.leftDerivedCommShift_compatibility (derivedTensorFunctor N)
    (derivedTensorFunctorCounit N) (quasiIsomorphisms A) ℤ

/-- The functor `- ⊗_A^𝐋 N : D(A, d) ⥤ D(B, d)` is exact. -/
instance derivedTensorFunctor_isTriangulated (N : Bimodule A B) :
    (derivedTensorFunctor N).IsTriangulated := by
  let L := (quasiIsomorphisms A).Q
  have hres (X : (quasiIsomorphisms A).Localization) :
      ∃ P, (acyclic A).leftOrthogonal P ∧ Nonempty (L.obj P ≅ X) := by
    obtain ⟨P, hP, s, hs⟩ := exists_quasiIsomorphisms_leftOrthogonal A (L.objPreimage X)
    have : IsIso (L.map s) := Localization.inverts L (quasiIsomorphisms A) s hs
    exact ⟨P, hP, ⟨asIso (L.map s) ≪≫ L.objObjPreimageIso X⟩⟩
  refine Functor.isTriangulated_of_rightExtension (derivedTensorFunctor N)
    (derivedTensorFunctorCounit N) fun {X Y} φ ↦ ?_
  obtain ⟨P, hP, ⟨eP⟩⟩ := hres X
  obtain ⟨P', hP', ⟨eP'⟩⟩ := hres Y
  obtain ⟨g, hg⟩ := (bijective_q_map_of_leftOrthogonal hP P').surjective (eP.hom ≫ φ ≫ eP'.inv)
  obtain ⟨Z, u, v, hT⟩ := distinguished_cocone_triangle g
  exact ⟨Triangle.mk g u v, hT, isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal N _ hP,
    isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal N _ hP',
    isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal N _
      ((acyclic A).leftOrthogonal.ext_of_isTriangulatedClosed₃ _ hT hP hP'),
    ⟨Arrow.isoMk eP eP' (by simp [L, hg])⟩⟩

end DifferentialGraded.Bimodule
