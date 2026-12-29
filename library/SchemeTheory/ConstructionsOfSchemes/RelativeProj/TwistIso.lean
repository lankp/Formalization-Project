/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/TwistIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Assembled
public import SchemeTheory.ConstructionsOfSchemes.TwistBaseChange.General

/-!
# The twist comparison along the inclusion of projective spectra is invertible

Let `A` be a sheaf of graded algebras on a scheme `S`, and let `U ⊆ V` be affine opens of `S`.
Restriction `Γ(V, A) → Γ(U, A)` induces a morphism of projective spectra defined on an open
domain of `Proj Γ(U, A)`, which is everything, and
`DCAG.AlgebraicGeometry.RelativeProj.projInclusionMap` is the resulting everywhere-defined
morphism `Proj Γ(U, A) → Proj Γ(V, A)`. This file shows that the comparison map from the pullback
along it of the `n`-th twisting sheaf of `Proj Γ(V, A)` to the `n`-th twisting sheaf of
`Proj Γ(U, A)` is an isomorphism, for every `n : ℤ`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProj.projInclusionTopSection`: the identification of
  `Proj Γ(U, A)` with the open domain, which is everything.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProj.projInclusionTopSection_ι`: the identification is a
  section of the inclusion of the open domain.
* `DCAG.AlgebraicGeometry.RelativeProj.projInclusionMap_eq_comp`: the everywhere-defined
  morphism is the identification followed by the morphism on the open domain.

## Implementation notes

The comparison map is the image under pullback of the twist map on the open domain, conjugated by
components of `AlgebraicGeometry.Scheme.Modules.pullbackComp`, `pullbackCongr` and `pullbackId`.
The reassociation `projInclusionMap_eq_comp` enters as an explicit `pullbackCongr` component
rather than through definitional unfolding, which keeps the kernel check fast.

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

/-- The identification of `Proj Γ(U, A)` with the open domain of the morphism induced by
restriction, which is everything by
`DCAG.AlgebraicGeometry.RelativeProj.projInclusionDomain_eq_top`. -/
public def projInclusionTopSection (U V : S.Opens) (h : U ≤ V) (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) :
    AlgebraicGeometry.Proj (A.grading U) ⟶
      (mapDomain (A.grading V) (A.grading U) (A.res h)).toScheme :=
  (Scheme.topIso _).inv ≫
    (Scheme.isoOfEq _ (projInclusionDomain_eq_top A U V h hU hV).symm).hom

/-- The identification is a section of the inclusion of the open domain. -/
public theorem projInclusionTopSection_ι (U V : S.Opens) (h : U ≤ V) (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) :
    projInclusionTopSection A U V h hU hV ≫
        (mapDomain (A.grading V) (A.grading U) (A.res h)).ι =
      𝟙 (AlgebraicGeometry.Proj (A.grading U)) := by
  rw [projInclusionTopSection, Category.assoc]
  exact topIso_inv_isoOfEq_hom_ι (A.grading V) (A.grading U) (A.res h)
    (projInclusionDomain_eq_top A U V h hU hV)

/-- The everywhere-defined morphism of projective spectra is the identification followed by the
morphism induced by restriction on the open domain. -/
public theorem projInclusionMap_eq_comp (U V : S.Opens) (h : U ≤ V) (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) :
    projInclusionTopSection A U V h hU hV ≫
        (projMapData (A.grading V) (A.grading U) (A.res h)).hom =
      projInclusionMap A U V h hU hV :=
  Category.assoc _ _ _

end DCAG.AlgebraicGeometry.RelativeProj

end
