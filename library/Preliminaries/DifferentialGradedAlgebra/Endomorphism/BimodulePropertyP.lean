/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Endomorphism/BimodulePropertyP.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Endomorphism.BimoduleTensorEquivalence
public import Preliminaries.DifferentialGradedAlgebra.Module.IsQuasiIsomorphism
public import Preliminaries.DifferentialGradedAlgebra.Module.PropertyPResolution

/-!
# Resolutions of differential graded bimodules with property (P)

A differential graded `(A, B)`-bimodule `P` has property (P) if it has an exhaustive filtration
`0 = F_{-1}P ⊆ F_0P ⊆ F_1P ⊆ ⋯` by differential graded sub-bimodules whose inclusions split as maps
of graded bimodules and whose quotients are direct sums of shifts of `Aᵒᵖ ⊗_R B`. Every differential
graded bimodule has a quasi-isomorphism from one with property (P).

## Main results

* `DifferentialGraded.Bimodule.exists_propertyP_resolution`: the quasi-isomorphism `P ⟶ M`

## References

* [Stacks Project, Tag 0FQK](https://stacks.math.columbia.edu/tag/0FQK)
* [Stacks Project, Tag 0FQJ](https://stacks.math.columbia.edu/tag/0FQJ)
* [Stacks Project, Tag 09KP](https://stacks.math.columbia.edu/tag/09KP)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGraded.Bimodule

variable {R : Type u} [CommRing R]

/-- A property-(P) filtration is transported along an isomorphism of differential graded
modules: the stages and all their data are unchanged, only the embeddings into the filtered
module are composed with the isomorphism. -/
private def propertyPFiltrationOfIso {C : DifferentialGradedAlgebra.{u, u} R}
    {Q P : DifferentialGradedModule.{u, u, u} C} (e : Q ≅ P)
    (F : DifferentialGradedModule.PropertyPFiltration Q) :
    DifferentialGradedModule.PropertyPFiltration P := by
  have he : Function.Injective e.hom.toFun := fun x y h ↦
    (DifferentialGradedModule.iso_inv_hom_apply e x).symm.trans
      ((congrArg e.inv.toFun h).trans (DifferentialGradedModule.iso_inv_hom_apply e y))
  exact
    { F := F.F
      ι := fun i ↦ F.ι i ≫ e.hom
      injective := fun i ↦ he.comp (F.injective i)
      incl := F.incl
      incl_comp := fun i x ↦ congrArg e.hom.toFun (F.incl_comp i x)
      admissible := F.admissible
      exhaustive := fun x ↦ by
        obtain ⟨i, y, hy⟩ := F.exhaustive (e.inv.toFun x)
        exact ⟨i, y, (congrArg e.hom.toFun hy).trans
          (DifferentialGradedModule.iso_inv_hom_apply e.symm x)⟩
      bottomIndex := F.bottomIndex
      bottomShift := F.bottomShift
      bottomMap := F.bottomMap
      bottom_bijective := F.bottom_bijective
      quotientIndex := F.quotientIndex
      quotientShift := F.quotientShift
      quotientMap := F.quotientMap
      quotient_surjective := F.quotient_surjective
      quotient_ker := F.quotient_ker }

/-- For every differential graded `(A, B)`-bimodule `M` there is a quasi-isomorphism `P → M` of
differential graded bimodules such that `P` has property (P), as a right differential graded module
over `Aᵒᵖ ⊗_R B`. -/
@[stacks 0FQK]
theorem exists_propertyP_resolution (A B : DifferentialGradedAlgebra.{u, u} R)
    (M : Bimodule A B) :
    ∃ (P : Bimodule A B) (f : P ⟶ M),
      QuasiIso ((DifferentialGradedModule.forgetToCochainComplex B).map f.rightHom) ∧
        Nonempty (DifferentialGradedModule.PropertyPFiltration (toTensorModule A B P)) := by
  obtain ⟨Q, g, hg, ⟨F⟩⟩ := DifferentialGradedModule.exists_propertyP_resolution.{u, u, u}
    (toTensorModule A B M)
  set e := toTensorModuleOfTensorModuleIso A B Q
  refine ⟨ofTensorModule A B Q, tensorMapPreimage A B (e.hom ≫ g), ?_,
    ⟨propertyPFiltrationOfIso e.symm F⟩⟩
  have hcomp : QuasiIso ((DifferentialGradedModule.forgetToCochainComplex
      (tensorAlgebra A B)).map (e.hom ≫ g)) := by
    have := DifferentialGradedModule.quasiIso_of_isQuasiIsomorphism g hg
    rw [Functor.map_comp]
    infer_instance
  exact DifferentialGradedModule.quasiIso_of_isQuasiIsomorphism _
    (DifferentialGradedModule.isQuasiIsomorphism_of_quasiIso _ hcomp)

end DifferentialGraded.Bimodule

end
