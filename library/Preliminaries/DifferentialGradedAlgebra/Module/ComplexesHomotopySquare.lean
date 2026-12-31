/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/ComplexesHomotopySquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.DGCategoryComp
public import Preliminaries.DifferentialGradedAlgebra.Module.DGCategoryHomotopyCategory

/-!
# Complexes and homotopy classes in the differential graded category of modules

The functor from the category of complexes of `Mod^dg(A)` to its homotopy category is the quotient
functor of differential graded modules to their homotopy category, under the equivalences of these
categories with those of differential graded modules.

## Main results

* `DifferentialGradedModule.complexesHomotopySquare`: the square of functors commutes
* `DifferentialGradedModule.modulesHomotopySquareIso`,
  `DifferentialGradedModule.complexesQuotientSquareIso`: the squares with an inverse of one of the
  two equivalences

## References

* [Stacks Project, Tag 09LC](https://stacks.math.columbia.edu/tag/09LC)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace DifferentialGradedModule

universe u

variable {R : Type u} [CommRing R]

/-- The homotopy classes of two closed morphisms of degree zero with equal underlying maps, between
equal objects, are heterogeneously equal. -/
private theorem cocycleClass_heq {A : DifferentialGradedAlgebra.{u, u} R}
    {L M L' M' : DifferentialGradedModule.{u, u, u} A} (hL : L = L') (hM : M = M')
    (f : (dgCategory.{u, u, u} A).Cocycle L M) (g : (dgCategory.{u, u, u} A).Cocycle L' M')
    (h : HEq f.1.1 g.1.1) :
    HEq (Quotient.mk _ f : (dgCategory.{u, u, u} A).HomotopyClass L M)
      (Quotient.mk _ g : (dgCategory.{u, u, u} A).HomotopyClass L' M') := by
  subst L'
  subst M'
  exact heq_of_eq (congrArg (Quotient.mk _) (Subtype.ext (Subtype.ext (eq_of_heq h))))

/-- The functor `Comp(Mod^dg(A)) ⥤ K(Mod^dg(A))` is the composite
`Comp(Mod^dg(A)) ⥤ Mod(A, d) ⥤ K(A, d) ⥤ K(Mod^dg(A))`. -/
theorem complexesHomotopySquare (A : DifferentialGradedAlgebra.{u, u} R) :
    (dgCategoryCompEquivalence A).1.functor ⋙ toHomotopyCategory A ⋙
        (homotopyCategoryEquivalence A).functor =
      DGCategory.compToK (dgCategory.{u, u, u} A) := by
  apply Functor.hext
  · intro X
    change (homotopyCategoryEquivalence A).functor.obj
      ((toHomotopyCategory A).obj ((dgCategoryCompEquivalence A).1.functor.obj X)) = X
    rw [homotopyCategoryEquivalence_obj, (dgCategoryCompEquivalence A).2.1]
  · intro X Y f
    let E := (dgCategoryCompEquivalence A).1
    obtain ⟨c, hc, hq⟩ := homotopyCategoryHomEquiv_map A
      (E.functor.obj X) (E.functor.obj Y) (E.functor.map f)
    have hmap := homotopyCategoryEquivalence_map A (E.functor.obj X) (E.functor.obj Y)
      ((toHomotopyCategory A).map (E.functor.map f))
    exact hmap.trans ((heq_of_eq hq).trans
      (cocycleClass_heq ((dgCategoryCompEquivalence A).2.1 X)
        ((dgCategoryCompEquivalence A).2.1 Y) c f
        ((heq_of_eq hc).trans ((dgCategoryCompEquivalence A).2.2 X Y f))))

/-- The composite `Mod(A, d) ⥤ Comp(Mod^dg(A)) ⥤ K(Mod^dg(A))` is
`Mod(A, d) ⥤ K(A, d) ⥤ K(Mod^dg(A))`. -/
def modulesHomotopySquareIso (A : DifferentialGradedAlgebra.{u, u} R) :
    toHomotopyCategory A ⋙ (homotopyCategoryEquivalence A).functor ≅
      (dgCategoryCompEquivalence A).1.inverse ⋙ DGCategory.compToK (dgCategory.{u, u, u} A) :=
  let E := (dgCategoryCompEquivalence A).1
  let Q := toHomotopyCategory A ⋙ (homotopyCategoryEquivalence A).functor
  (Functor.leftUnitor Q).symm ≪≫ Functor.isoWhiskerRight E.counitIso.symm Q ≪≫
    Functor.associator E.inverse E.functor Q ≪≫
    Functor.isoWhiskerLeft E.inverse (eqToIso (complexesHomotopySquare A))

/-- The composite `Comp(Mod^dg(A)) ⥤ K(Mod^dg(A)) ⥤ K(A, d)` is
`Comp(Mod^dg(A)) ⥤ Mod(A, d) ⥤ K(A, d)`. -/
def complexesQuotientSquareIso (A : DifferentialGradedAlgebra.{u, u} R) :
    (dgCategoryCompEquivalence A).1.functor ⋙ toHomotopyCategory A ≅
      DGCategory.compToK (dgCategory.{u, u, u} A) ⋙ (homotopyCategoryEquivalence A).inverse :=
  let E := homotopyCategoryEquivalence A
  let F := (dgCategoryCompEquivalence A).1.functor ⋙ toHomotopyCategory A
  (Functor.rightUnitor F).symm ≪≫ Functor.isoWhiskerLeft F E.unitIso ≪≫
    (Functor.associator F E.functor E.inverse).symm ≪≫
    Functor.isoWhiskerRight (eqToIso (complexesHomotopySquare A)) E.inverse

end DifferentialGradedModule

end
