/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/TwistIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCompare.Twist
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Assembled
public import SchemeTheory.ConstructionsOfSchemes.TwistBaseChange.General
public import SchemeTheory.Divisors.RelativeProj

/-!
# The morphism of charts through the open where it is defined

For affine opens `U ⊆ V`, the morphism `Proj Γ(U, A) ⟶ Proj Γ(V, A)` is the isomorphism of
`Proj Γ(U, A)` with the open on which restriction induces a morphism, followed by that morphism.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProj.projInclusionTopSection`: this isomorphism, as a morphism.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProj.projInclusionTopSection_ι`: it is a section of the inclusion
  of the open.
* `DCAG.AlgebraicGeometry.RelativeProj.projInclusionMap_eq_comp`: the factorization.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.ProjTwistCompare
open DCAG.AlgebraicGeometry.RelativeProj DCAG.AlgebraicGeometry.RelativeProjBridge

namespace DCAG.AlgebraicGeometry.RelativeProj

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj

universe u

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S)

/-- The isomorphism of `Proj Γ(U, A)` with the open on which restriction from `V` induces a
morphism, as a morphism. -/
def projInclusionTopSection (U V : S.Opens) (h : U ≤ V) (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) :
    AlgebraicGeometry.Proj (A.grading U) ⟶
      (mapDomain (A.grading V) (A.grading U) (A.res h)).toScheme :=
  (Scheme.topIso _).inv ≫
    (Scheme.isoOfEq _ (projInclusionDomain_eq_top A U V h hU hV).symm).hom

/-- The morphism `projInclusionTopSection` followed by the inclusion of the open is the identity. -/
theorem projInclusionTopSection_ι (U V : S.Opens) (h : U ≤ V) (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) :
    projInclusionTopSection A U V h hU hV ≫
        (mapDomain (A.grading V) (A.grading U) (A.res h)).ι =
      𝟙 (AlgebraicGeometry.Proj (A.grading U)) := by
  rw [projInclusionTopSection, Category.assoc]
  exact topIso_inv_isoOfEq_hom_ι (A.grading V) (A.grading U) (A.res h)
    (projInclusionDomain_eq_top A U V h hU hV)

/-- The morphism `Proj Γ(U, A) ⟶ Proj Γ(V, A)` is `projInclusionTopSection` followed by the morphism
induced on the open. -/
theorem projInclusionMap_eq_comp (U V : S.Opens) (h : U ≤ V) (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) :
    projInclusionTopSection A U V h hU hV ≫
        (projMapData (A.grading V) (A.grading U) (A.res h)).hom =
      projInclusionMap A U V h hU hV :=
  Category.assoc _ _ _

end DCAG.AlgebraicGeometry.RelativeProj
