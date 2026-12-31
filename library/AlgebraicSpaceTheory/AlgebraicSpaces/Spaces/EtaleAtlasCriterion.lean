/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleAtlasCriterion.lean and
StacksFrontier/AlgebraicGeometry/Spaces/EtaleAtlasCriterionUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Groupoids.GroupActionRelation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientSheafPresentation
public import AlgebraicSpaceTheory.Bootstrap.Groupoids.QuotientSheaf.OpenSaturation
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.GroupoidSchemes.Stabilizer.OverPullbackLeft
public import SchemeTheory.TopologiesOnSchemes.Fppf.Sheafification

/-!
# A sheaf with a surjective étale chart is an algebraic space

## Main results

* `AlgebraicGeometry.isAlgebraicSpace_of_surjective_etale_atlas`

## References

* [Stacks Project, Tag 0BGQ](https://stacks.math.columbia.edu/tag/0BGQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- If a sheaf `F` on the big fppf site of `S` has a representable, surjective and étale morphism
`h_U ⟶ F`, then `F` is an algebraic space over `S`: it is the quotient of `U` by `U ×[F] U`. -/
@[stacks 0BGQ]
theorem isAlgebraicSpace_of_surjective_etale_atlas
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    (U : BigFppfOver B S hS) (f : yoneda.obj U ⟶ F)
    (hsurj : MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)) f)
    (hetale : MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)) f) :
    IsAlgebraicSpace B S hS F := by
  let t := hsurj.rep.fst' f
  let s := hsurj.rep.snd f
  have hR : IsPullback (yoneda.map t) (yoneda.map s) f f := hsurj.rep.isPullback' f
  have := Space.isEtaleEquivalenceRelation_relation B S hS s t
    (Space.isEquivalenceRelation_of_isPullback B S hS f t s hR)
    (hetale.property f _ s hR) (hetale.property f _ t hR.flip)
  have hQ := Space.isAlgebraicSpace_quotient B S hS s t
  have hqR := Space.quotientMap_isPullback B S hS s t
  exact isAlgebraicSpace_of_surjective_etale_atlas_of_isAlgebraicSpace_quotient B S hS hF f hR
    hsurj hetale hQ (Space.quotientMap B S hS s t) hqR.w
    fun G hG k hk ↦ existsUnique_desc_of_surjective_etale_atlas B S hS hQ.isSheaf
      (Space.quotientMap B S hS s t) hqR (Space.quotientMap_surjective B S hS s t)
      (Space.quotientMap_etale B S hS s t) hG k hk

end AlgebraicGeometry
