/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionBaseChangeIdealQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicFunctions
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RegularSections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionIdealQuotient
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionProper
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedSubspaceIdeals
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GrothendieckExistence.HomBijection.AdicSectionsAffineDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismToAffineScheme
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingHomIdealSheaf
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.Divisors.Meromorphic.TotalQuotient
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# The ideal of the base change of a closed subscheme

Let $T' \to T$ be a morphism of affine schemes that is surjective on global functions, let $X \to T$
be an algebraic space over `T`, and let $Z = X \times_T T'$.  On the affine étale charts of `X`, the
ideal of `Z` is the extension of the ideal of $T'$.

## Main definitions

* `AlgebraicGeometry.Space.siteMapKer`: the kernel of the map on global functions.
* `AlgebraicGeometry.Space.chartToTarget`: the morphism from an étale chart of `X` to `T`.

## Main results

* `AlgebraicGeometry.Space.isClosedImmersion_of_isPullback_schemeSpaceMap`: the base change of a
  closed immersion of schemes is a closed immersion.
* `AlgebraicGeometry.Space.ker_structureSharp_obj_of_isAffine_of_isPullback`: the ideal of `Z` on an
  affine étale chart.

## References

* [Stacks Project, Tag 04CJ](https://stacks.math.columbia.edu/tag/04CJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite


universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Z : AlgebraicSpaces B S hS} {T T' : BigFppfOver B S hS}
  (π : X ⟶ schemeSpace T) (ι : T' ⟶ T) (i : Z ⟶ X) (p : Z ⟶ schemeSpace T')
  (hpb : IsPullback i p π (schemeSpaceMap ι))

/-- The kernel of the map on global functions $\Gamma(T) \to \Gamma(T')$ of a morphism of the site.
-/
abbrev siteMapKer : Ideal Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) :=
  RingHom.ker ((BigFppfOver.toScheme B S hS).map ι).appTop.hom

/-- The morphism from the scheme of an étale chart of `X` to `T`. -/
abbrev chartToTarget (V : SmallEtale B S hS X.1) : V.1.left ⟶ T :=
  yoneda.preimage (V.1.hom ≫ π.hom)

include hpb in
/-- The base change of a closed immersion of schemes along a morphism from an algebraic space is a
closed immersion. -/
theorem isClosedImmersion_of_isPullback_schemeSpaceMap
    (hι : AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map ι)) :
    IsClosedImmersion B S hS i.hom :=
  have := isClosedImmersion_isStableUnderBaseChange B S hS
  MorphismProperty.of_isPullback ((AlgebraicSpaces.isPullback_hom B S hS hpb).flip)
    ((AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ _).2 hι)

include hpb in
/-- The base change of `Z` to an étale chart of `X` is the base change of `ι` along the morphism
from the chart to `T`. -/
theorem isPullback_chart_of_isPullback (hf : yoneda.relativelyRepresentable i.hom)
    (V : SmallEtale B S hS X.1) :
    IsPullback (yoneda.preimage (hf.fst V.1.hom ≫ p.hom)) (hf.snd V.1.hom)
      ι (chartToTarget B S hS π V) := by
  have h2 : IsPullback (yoneda.map (yoneda.preimage (hf.fst V.1.hom ≫ p.hom)))
      (yoneda.map (hf.snd V.1.hom)) (yoneda.map ι) (yoneda.map (chartToTarget B S hS π V)) := by
    rw [yoneda.map_preimage, yoneda.map_preimage]
    exact (hf.isPullback V.1.hom).paste_horiz ((AlgebraicSpaces.isPullback_hom B S hS hpb).flip)
  exact IsPullback.of_map_of_faithful yoneda h2

/-- The base change of a morphism of schemes is representable. -/
private theorem relativelyRepresentable_of_isPullback
    (hpb : IsPullback i p π (schemeSpaceMap ι)) : yoneda.relativelyRepresentable i.hom :=
  MorphismProperty.of_isPullback ((AlgebraicSpaces.isPullback_hom B S hS hpb).flip)
    (Functor.relativelyRepresentable.map yoneda _)

variable [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
  [IsAffine ((BigFppfOver.toScheme B S hS).obj T')]

include hpb in
/-- On an affine étale chart `V` of `X`, the kernel of the structure map of `i` is the extension of
the kernel of $\Gamma(T) \to \Gamma(T')$ along $\Gamma(T) \to \Gamma(V)$. -/
theorem ker_structureSharp_obj_of_isAffine_of_isPullback
    (hsurj : Function.Surjective ((BigFppfOver.toScheme B S hS).map ι).appTop.hom)
    (V : SmallEtale B S hS X.1)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V.1.left)] :
    RingHom.ker ((structureSharp B S hS i).hom.app (op V)).hom =
      Ideal.map ((BigFppfOver.toScheme B S hS).map (chartToTarget B S hS π V)).appTop.hom
        (siteMapKer B S hS ι) := by
  have hf := relativelyRepresentable_of_isPullback B S hS π ι i p hpb
  rw [ker_structureSharp_eq B S hS _ hf V, chartPullbackRingHom_chartBaseChangeArrow,
    Scheme.Γ_map_op]
  exact GoodDiagramKer.ker_eq_map_of_isPushout_of_surjective
    ((BigFppfOver.toScheme B S hS).map ι).appTop.hom
    ((BigFppfOver.toScheme B S hS).map (chartToTarget B S hS π V)).appTop.hom
    ((BigFppfOver.toScheme B S hS).map
      (yoneda.preimage (hf.fst V.1.hom ≫ p.hom))).appTop.hom
    ((BigFppfOver.toScheme B S hS).map (hf.snd V.1.hom)).appTop.hom
    (isPushout_appTop_of_isPullback ((isPullback_chart_of_isPullback B S hS π ι i p hpb hf V).map
      (BigFppfOver.toScheme B S hS))) hsurj

end AlgebraicGeometry.Space

end
