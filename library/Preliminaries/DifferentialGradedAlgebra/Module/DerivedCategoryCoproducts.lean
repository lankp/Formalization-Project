/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedCategoryCoproducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; general universes; the direct sum
in the homotopy category; names of modules.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Preliminaries.Categories.Limits.MapCocone
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategory
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategoryHom
public import Preliminaries.DifferentialGradedAlgebra.Module.LeftOrthogonalAcyclic
public import Preliminaries.DifferentialGradedAlgebra.Module.PropertyPResolution

/-!
# Direct sums in the derived category of a differential graded algebra

The functor from differential graded modules to `D(A, d)` preserves direct sums. For modules without
maps to acyclic modules in `K(A)` the morphisms in `D(A, d)` are those in `K(A)`, and there the
direct sum is that of modules. The general case follows with resolutions.

## Main results

* `DifferentialGradedModule.hasCoproducts_derivedCategory`: `D(A, d)` has direct sums.
* `DifferentialGradedModule.derivedCategoryQ_preservesCoproducts`: the functor to `D(A, d)`
  preserves direct sums.

## References

* [Stacks Project, Tag 09QI](https://stacks.math.columbia.edu/tag/09QI)
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, v} R}

/-- Every differential graded module `M` receives a quasi-isomorphism from a module `P` with
`Hom_{K(A)}(P, N) = 0` for all acyclic `N`. -/
theorem exists_isQuasiIsomorphism_leftOrthogonal (M : DifferentialGradedModule.{u, v, max v w} A) :
    ∃ (P : DifferentialGradedModule.{u, v, max v w} A) (f : P ⟶ M),
      IsQuasiIsomorphism f ∧ (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj P) := by
  obtain ⟨P, f, hf, ⟨F⟩⟩ := exists_propertyP_resolution M
  exact ⟨P, f, hf, leftOrthogonal_acyclic_of_propertyP F⟩

/-- The direct sum of modules without maps to acyclic modules in `K(A)` is a direct sum in
`D(A, d)`. -/
private theorem nonempty_isColimit_q_directSumObj {ι : Type w} [DecidableEq ι]
    (P : ι → DifferentialGradedModule.{u, v, max v w} A)
    (hP : ∀ i, (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj (P i))) :
    Nonempty (IsColimit ((toHomotopyCategory A ⋙ (quasiIsomorphisms A).Q).mapCocone
      (Cofan.mk (directSumObj P) (directSumInj P)))) :=
  nonempty_isColimit_mapCocone_of_bijective (quasiIsomorphisms A).Q
    (isColimitToHomotopyCategoryDirectSumObj P)
    (fun i ↦ bijective_q_map_of_leftOrthogonal (hP i.as))
    fun Y ↦
      (bijective_q_map_of_leftOrthogonal (leftOrthogonal_acyclic_directSumObj P hP) Y).surjective

/-- The functor from differential graded modules to `D(A, d)` preserves direct sums. -/
@[stacks 09QI "direct sums"]
instance derivedCategoryQ_preservesCoproducts (A : DifferentialGradedAlgebra.{u, v} R)
    (ι : Type w) :
    PreservesColimitsOfShape (Discrete ι)
      (toHomotopyCategory.{u, v, max v w} A ⋙ (quasiIsomorphisms A).Q) := by
  classical
  let Q := toHomotopyCategory.{u, v, max v w} A ⋙ (quasiIsomorphisms A).Q
  have (M : ι → DifferentialGradedModule.{u, v, max v w} A) : PreservesColimit (Discrete.functor M)
    Q := by
    choose P f hf hP using fun i ↦ exists_isQuasiIsomorphism_leftOrthogonal.{u, v, w} (M i)
    have (i : ι) : IsIso (Q.map (f i)) := isIso_q_map_toHomotopyCategory_map
      _ (quasiIso_of_isQuasiIsomorphism _ (hf i))
    have : IsIso (Q.map (directSumMap f)) := isIso_q_map_toHomotopyCategory_map
      _ (quasiIso_directSumMap f hf)
    obtain ⟨h⟩ := nonempty_isColimit_q_directSumObj P hP
    let e : Discrete.functor P ⋙ Q ≅ Discrete.functor M ⋙ Q := Discrete.natIso fun i ↦
      asIso (Q.map (f i.as))
    refine preservesColimit_of_preserves_colimit_cocone (isColimitDirectSumObj M)
      ((IsColimit.precomposeHomEquiv e _)
        (h.ofIsoColimit (Cocone.ext (asIso (Q.map (directSumMap f))) fun ⟨i⟩ ↦ ?_)))
    exact (Q.map_comp _ _).symm.trans ((congrArg Q.map (directSumInj_comp_directSumMap f i)).trans
      (Q.map_comp _ _))
  exact preservesColimitsOfShape_of_discrete Q

/-- The derived category of a differential graded algebra has direct sums. -/
@[stacks 09QI "existence of direct sums"]
instance hasCoproducts_derivedCategory (A : DifferentialGradedAlgebra.{u, v} R) :
    HasCoproducts.{w} (derivedCategory.{u, v, max v w} A) := fun ι ↦ ⟨fun D ↦ by
  let Q := (quasiIsomorphisms.{u, v, max v w} A).Q
  let N (i : ι) : DifferentialGradedModule.{u, v, max v w} A := (Q.objPreimage (D.obj ⟨i⟩)).as
  classical
  have : HasColimit (Discrete.functor N) := ⟨⟨_, isColimitDirectSumObj N⟩⟩
  exact hasColimit_of_iso (F := Discrete.functor N ⋙ toHomotopyCategory A ⋙ Q)
    (Discrete.natIso fun i ↦ Q.objObjPreimageIso (D.obj i)).symm⟩

end DifferentialGradedModule
