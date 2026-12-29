/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Topologies/PhCoveringProperSurjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Induction
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleChartSmallerBase
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Extension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteAffineProper
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Morphisms.IsomorphismLocusOnBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Proper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyClosed
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperSmallerBase
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseEquivalence
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseRestriction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FibreProduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothLocalAtSource
public import SchemeTheory.Descent.SmoothFpqcLocalAtTarget
public import Preliminaries.SetTheory.Affine
public import SchemeTheory.MoreOnMorphisms.Smooth.LiftTorsor
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartLocality
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.CategoryTheory.MorphismProperty.Local
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import Preliminaries.Categories.Pullback
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RepresentableAtlasTest
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Pullbacks
public import SchemeTheory.TopologiesOnSchemes.Ph.ChowConsumption
public import SchemeTheory.MorphismsOfSchemes.ProperCoproduct
public import SchemeTheory.MorphismsOfSchemes.ProperComplementExtension
public import Preliminaries.SitesAndSheaves.Hypercover.ZeroOver

/-!
# A proper surjective morphism of algebraic spaces is a ph covering

Let `S` be a scheme of a big fppf site and let `f : Y ⟶ X` be a proper surjective morphism of
algebraic spaces over `S`. This file proves that the one-member family `{Y ⟶ X}` is a ph
covering in the sense of Stacks 0DFG.

## Implementation notes

The proof is the source's. The condition to check is the one of
`AlgebraicGeometry.Space.IsPHCovering.affine_refinement`: for an affine object `U` of the site
and a point `a : h_U ⟶ X` one has to produce a standard ph covering of `U` refining the family
pulled back along `a`. The pullback `Q = Y ×_X h_U` is proper and surjective over `h_U` by
Stacks 04WP and Stacks 03MH, so the first bullet above hands over a scheme `V` of the site,
proper and surjective over `Q`; the composite `V ⟶ U` is then a proper surjection of *schemes*,
and a finite affine open covering of `V` — which exists because `V` is proper over an affine,
hence quasi-compact — is a standard ph covering of `U` by
`AlgebraicGeometry.StandardPHCovering.of_presentation`. Each of its members maps to `Q` and
hence to `Y`, which is the refinement datum.

Chow's lemma is stated over an affine base `Spec A`, while `Q` is an algebraic space over `S`.
The change of base is the equivalence of **Stacks 04SG**,
`AlgebraicGeometry.spacesOverSmallerBaseEquivalence`, between algebraic spaces over the smaller
base and algebraic spaces over `S` equipped with a morphism to the representable algebraic space
of that base: `Q` with its structural morphism to `h_U` is such an object, so it comes from an
algebraic space `Q̃` over the smaller base, whose own structural morphism is proper by
`AlgebraicGeometry.Space.isProper_relocalize_iff` and
`AlgebraicGeometry.Space.relocalizeToYoneda_eq_map_toYonedaId`. Chow's lemma applies to `Q̃`, and
the cover it produces is carried back to `S` by the lower-shriek extension of Stacks 03I5
part (2), whose value on a representable presheaf is representable
(`AlgebraicGeometry.relocalizedYonedaIso`, Stacks 03I4 part (2)).

Since Chow's lemma names the base `Spec A` for a ring `A`, the given affine object `U` is first
replaced by the isomorphic object of the site whose underlying scheme is literally
`Spec Γ(U, 𝒪)`; the comparison is `AlgebraicGeometry.Scheme.isoSpec`, and the size cutoff of
the site is insensitive to it.

## References

* [Stacks Project, Tag 0DFI](https://stacks.math.columbia.edu/tag/0DFI)
* [Stacks Project, Tag 0DFG](https://stacks.math.columbia.edu/tag/0DFG)
* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
* [Stacks Project, Tag 04SG](https://stacks.math.columbia.edu/tag/04SG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Chow's lemma over an affine object of the site, with the H-quasi-projectivity of the
cover.** An algebraic space `Q` over `S` which is proper over an affine object `U` of the site
admits a proper surjective morphism from an object
of the site, that is from a scheme, and that scheme is H-quasi-projective over an affine scheme
(the spectrum of the ring of functions on `U`).

The object `U` is replaced by the isomorphic object of the site whose underlying scheme is a
`Spec`, the pair `(Q, q)` is read as an algebraic space over that `Spec` through the equivalence
of **Stacks 04SG**, Chow's lemma (**Stacks 089J**) is applied there, and the resulting cover is
carried back to `S` by the lower-shriek extension of **Stacks 03I5** part (2). -/
theorem exists_properSurjective_hQuasiProjective_schemeCover_of_isProper_toAffine
    (U : BigFppfOver B S hS)
    (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U))
    {Q : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hQ : IsAlgebraicSpace B S hS Q)
    (q : Q ⟶ yoneda.obj U) (hq : IsProper B S hS q) :
    ∃ (V : BigFppfOver B S hS) (ρ : yoneda.obj V ⟶ Q),
      IsProper B S hS ρ ∧ IsSurjective B S hS ρ ∧
        ∃ (T : Scheme.{u}) (t : (BigFppfOver.toScheme B S hS).obj V ⟶ T),
          IsAffine T ∧ IsHQuasiProjective t := by
  classical
  let : IsAffine ((BigFppfOver.toScheme B S hS).obj U) := hU
  -- An isomorphic object of the site whose underlying scheme is literally a `Spec`.
  let A : CommRingCat.{u} := Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
  let eT : Spec A ≅ (BigFppfOver.toScheme B S hS).obj U :=
    ((BigFppfOver.toScheme B S hS).obj U).isoSpec.symm
  have hA : B.Contains (Spec A) := (Scheme.size_congr eT).trans_lt U.left.property
  let εiso : B.obj hA ≅ U.left := B.inclusion.preimageIso eT
  let g₀ : B.obj hA ⟶ B.obj hS := εiso.hom ≫ U.hom
  let U' : BigFppfOver B S hS := Over.mk g₀
  let θ : U' ≅ U := Over.isoMk εiso rfl
  let yθ : yoneda.obj U ≅ yoneda.obj U' := yoneda.mapIso θ.symm
  let q' : Q ⟶ yoneda.obj U' := q ≫ yθ.hom
  have hq' : IsProper B S hS q' := (isProper_comp_isIso_iff B S hS q yθ.hom).mpr hq
  -- Read `(Q, q')` as an algebraic space over the smaller base `Spec A`.
  let P₀ : ObjectProperty
      (Over (yoneda.obj U' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)) :=
    fun Z => IsAlgebraicSpace B S hS Z.left
  let Qobj : SpacesOverSmallerBase B (Spec A) S hA hS g₀ := ⟨Over.mk q', hQ⟩
  let eqv := spacesOverSmallerBaseEquivalence B (Spec A) S hA hS g₀
  let Qt : AlgebraicSpaces B (Spec A) hA := eqv.inverse.obj Qobj
  let cIso : (spacesOverSmallerBaseFunctor B (Spec A) S hA hS g₀).obj Qt ≅ Qobj :=
    eqv.counitIso.app Qobj
  let cOver : ((spacesOverSmallerBaseFunctor B (Spec A) S hA hS g₀).obj Qt).1 ≅ (Over.mk q' :
      Over (yoneda.obj U' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)) :=
    (ObjectProperty.ι P₀).mapIso cIso
  let cLeft : ((spacesOverSmallerBaseFunctor B (Spec A) S hA hS g₀).obj Qt).1.left ≅ Q :=
    (Over.forget (yoneda.obj U' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)).mapIso cOver
  have hcw : cLeft.hom ≫ q' =
      ((spacesOverSmallerBaseFunctor B (Spec A) S hA hS g₀).obj Qt).1.hom := Over.w cOver.hom
  -- The lower-shriek extension along `g₀`, and the comparison of `Λ Q̃` with `Q`.
  let fIso : (OverShriek.relocalizePresheafFunctor g₀).obj Qt.1 ≅
      ((spacesOverSmallerBaseFunctor B (Spec A) S hA hS g₀).obj Qt).1.left :=
    ((spacesOverSmallerBaseFunctorForgetIso B (Spec A) S hA hS g₀).app Qt).symm
  let lam : (OverShriek.relocalizePresheafFunctor g₀).obj Qt.1 ⟶ Q := (fIso ≪≫ cLeft).hom
  have : IsIso lam := (fIso ≪≫ cLeft).isIso_hom
  have hlam : lam ≫ q' = OverShriek.relocalizeToYoneda g₀ Qt.1 :=
    (Category.assoc fIso.hom cLeft.hom q').trans
      ((congrArg (fun z ↦ fIso.hom ≫ z) hcw).trans
        (relocalizeToYoneda_eq B (Spec A) S hA hS g₀ Qt))
  -- Properness of the structural morphism of `Q̃` over the smaller base.
  have hstructS : IsProper B S hS (OverShriek.relocalizeToYoneda g₀ Qt.1) := by
    rw [← hlam]
    exact (isProper_isIso_comp_iff B S hS lam q').mpr hq'
  have : IsIso (OverShriek.relocalizeToYoneda g₀
      (yoneda.obj (Over.mk (𝟙 (B.obj hA))) : (BigFppfOver B (Spec A) hA)ᵒᵖ ⥤ Type u)) :=
    isIso_relocalizeToYoneda_yonedaId B (Spec A) S hA hS g₀
  have hstruct : IsProper B (Spec A) hA (toYonedaId B (Spec A) hA Qt.1) := by
    refine (isProper_relocalize_iff B (Spec A) hA S hS g₀ Qt.2
      (isAlgebraicSpace_yoneda B (Spec A) hA (Over.mk (𝟙 (B.obj hA))))
      (toYonedaId B (Spec A) hA Qt.1)).mp ?_
    refine (isProper_comp_isIso_iff B S hS
      ((OverShriek.relocalizePresheafFunctor g₀).map (toYonedaId B (Spec A) hA Qt.1))
      (OverShriek.relocalizeToYoneda g₀
        (yoneda.obj (Over.mk (𝟙 (B.obj hA))) : (BigFppfOver B (Spec A) hA)ᵒᵖ ⥤ Type u))).mp ?_
    rw [relocalizeToYoneda_eq_map_toYonedaId B (Spec A) S hA hS g₀ Qt.1]
    exact hstructS
  -- Chow's lemma over `Spec A`.
  obtain ⟨V', p, hpProper, hpSurj, hpHqp⟩ :=
    hasChowSchemeCover_of_isSeparated_isFiniteType B A hA Qt.1 Qt.2
      (toYonedaId B (Spec A) hA Qt.1) hstruct.1 hstruct.2.1
  -- Carry the cover back to the base `S`.
  let yIso := relocalizedYonedaIso B (B.obj hA) (B.obj hS) g₀ V'
  refine ⟨(Over.map g₀).obj V',
    yIso.inv ≫ (OverShriek.relocalizePresheafFunctor g₀).map p ≫ lam, ?_, ?_,
    ⟨Spec A, B.inclusion.map V'.hom, inferInstance, hpHqp⟩⟩
  · have h1 : IsProper B S hS ((OverShriek.relocalizePresheafFunctor g₀).map p) :=
      (isProper_relocalize_iff B (Spec A) hA S hS g₀
        (isAlgebraicSpace_yoneda B (Spec A) hA V') Qt.2 p).mpr hpProper
    have h2 : IsProper B S hS ((OverShriek.relocalizePresheafFunctor g₀).map p ≫ lam) :=
      (isProper_comp_isIso_iff B S hS
        ((OverShriek.relocalizePresheafFunctor g₀).map p) lam).mpr h1
    exact (isProper_isIso_comp_iff B S hS yIso.inv
      ((OverShriek.relocalizePresheafFunctor g₀).map p ≫ lam)).mpr h2
  · have h1 : IsSurjective B S hS ((OverShriek.relocalizePresheafFunctor g₀).map p) :=
      isSurjective_relocalize B (Spec A) hA S hS g₀ p hpSurj
    exact isSurjective_comp B S hS (isSurjective_of_isIso B S hS yIso.inv)
      (isSurjective_comp B S hS h1 (isSurjective_of_isIso B S hS lam))

end AlgebraicGeometry.Space

end
