/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleAtlasCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairRelation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleEquivalenceRelationQuotient
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Groupoids.GroupActionRelation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenCoverAlgebraic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.GroupoidSchemes.Relations.PreRelations
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationFromQuotient
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientSheafChartFromDiagonal
public import AlgebraicSpaceTheory.Bootstrap.Groupoids.QuotientSheaf.OpenSaturation
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import SchemeTheory.GroupoidSchemes.OverField.GroupoidOfEquivalenceRelation
public import SchemeTheory.GroupoidSchemes.Stabilizer.OverPullbackLeft
public import SchemeTheory.TopologiesOnSchemes.Fppf.StandardCoverings
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheafRestriction
public import Preliminaries.SetTheory.OpenCover
public import SchemeTheory.TopologiesOnSchemes.Fppf.Sheafification

/-!
# A surjective étale cover makes a sheaf an algebraic space

A sheaf `F` on the big fppf site over `S` is an algebraic space as soon as it admits a
representable, surjective, étale morphism from an object `U` of the site, and likewise as soon
as it admits one from an algebraic space. In particular the condition on the diagonal in the
definition of an algebraic space need not be checked.

Both criteria assume, beyond the hypotheses of Stacks 0BGQ and 0BGR, effective descent along the
covering sieves of the site at the monomorphisms locally of finite type
(`AlgebraicGeometry.Space.IsEffectiveDescentAlongCoveringSieve`).

## Main results

* `AlgebraicGeometry.isAlgebraicSpace_of_surjective_etale_atlas_of_descent`: a sheaf with a
  representable, surjective, étale atlas by an object of the site is an algebraic space.

## References

* [Stacks Project, Tag 0BGQ](https://stacks.math.columbia.edu/tag/0BGQ)
* [Stacks Project, Tag 0BGR](https://stacks.math.columbia.edu/tag/0BGR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- **Stacks 0BGQ**, granted effective descent along the covering sieves of the site at the
monomorphisms locally of finite type. A sheaf `F` on the big fppf site over `S` admitting a
representable, surjective, étale morphism `f : h_U ⟶ F` from an object `U` of the site is an
algebraic space over `S`. -/
theorem isAlgebraicSpace_of_surjective_etale_atlas_of_descent
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    (U : BigFppfOver B S hS) (f : yoneda.obj U ⟶ F)
    (hsurj : MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)) f)
    (hetale : MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)) f)
    (hdesc : Space.IsEffectiveDescentAlongCoveringSieve B S hS
      (MorphismProperty.monomorphisms Scheme.{u} ⊓ @LocallyOfFiniteType)) :
    IsAlgebraicSpace B S hS F := by
  have hrep := hsurj.rep
  let R := hrep.pullback f
  let t : R ⟶ U := yoneda.preimage (hrep.fst f)
  let s : R ⟶ U := hrep.snd f
  have hR : IsPullback (yoneda.map t) (yoneda.map s) f f := by
    simpa [s, t] using hrep.isPullback f
  let P : BigFppfOver B S hS ⥤ Over S := Over.post (X := B.obj hS) B.inclusion
  have hsource : (Space.relation B S hS s t).source = P.map s := prod.lift_snd _ _
  have htarget : (Space.relation B S hS s t).target = P.map t := prod.lift_fst _ _
  have : DCAG.Groupoids.IsEtaleEquivalenceRelation (Space.relation B S hS s t) :=
    { isEquivalenceRelation := by
        rw [htarget, hsource]
        exact Space.isEquivalenceRelation_of_isPullback B S hS f t s hR
      etale_source := by
        rw [hsource]
        exact hetale.property f (hrep.fst f) (hrep.snd f) (hrep.isPullback f)
      etale_target := by
        rw [htarget]
        exact hetale.property f (yoneda.map s) t hR.flip }
  have hQ := Space.isAlgebraicSpace_quotientSheaf_relation_of_diagDescent B S hS s t hdesc
  have hqrep := Space.relativelyRepresentable_quotientMap_of_isAlgebraicSpace B S hS s t hQ
  have hqR := Space.quotientMap_isPullback B S hS s t
  exact isAlgebraicSpace_of_surjective_etale_atlas_of_isAlgebraicSpace_quotient B S hS hF f hR
    hsurj hetale hQ (Space.quotientMap B S hS s t) hqR.w
    fun G hG k hk ↦ existsUnique_desc_of_surjective_etale_atlas B S hS hQ.isSheaf
      (Space.quotientMap B S hS s t) hqR
        (Space.quotientMap_surjective_of_relativelyRepresentable B S hS s t hqrep)
      (Space.quotientMap_etale_of_relativelyRepresentable B S hS s t hqrep) hG k hk

end AlgebraicGeometry

end
