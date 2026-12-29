/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionBaseChangeIdealQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionIdealQuotient
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedSubspaceIdeals
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionProper
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismToAffineScheme
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingHomIdealSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GrothendieckExistence.HomBijection.AdicSectionsAffineDescent
public import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit

/-!
# The base change of a closed subscheme of an affine scheme cuts out the extended ideal

Let `X` be an algebraic space over `S` with a morphism `π : X ⟶ T` to an affine object of the
big fppf site, let `ι : T' ⟶ T` be a closed immersion of affine schemes with ideal
`J = ker(Γ(T) ⟶ Γ(T'))`, and let `i : Z ⟶ X` be the base change of `ι` along `π`.  This file
proves that `i` is a closed immersion whose ideal is `J 𝒪_X`: over an affine étale chart `U` of
`X` the kernel of `Γ(U) ⟶ Γ(Z ×_X U)` is `J Γ(U)`, the base change `Z ×_X U ⟶ U` being the base
change of `ι` along `U ⟶ T`.  Consequently, for every `𝒪_X`-module `M`, the unit
`M ⟶ i_* i^* M` of Stacks 03LU identifies `M / J M` with `i_* i^* M` — Stacks 04CJ for this
closed immersion, with its ideal computed.

## Main results

* `AlgebraicGeometry.Space.ker_structureSharp_obj_of_isAffine_of_isPullback`: on an affine chart
  the ideal of `i` is the extension of `J`.

## References

* [Stacks Project, Tag 04CJ](https://stacks.math.columbia.edu/tag/04CJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Z : AlgebraicSpaces B S hS} {T T' : BigFppfOver B S hS}
  (π : X ⟶ schemeSpace T) (ι : T' ⟶ T) (i : Z ⟶ X) (p : Z ⟶ schemeSpace T')
  (hpb : IsPullback i p π (schemeSpaceMap ι))

/-- The ideal `J = ker(Γ(T) ⟶ Γ(T'))` of a morphism of the site, on global functions. -/
abbrev siteMapKer : Ideal Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) :=
  RingHom.ker ((BigFppfOver.toScheme B S hS).map ι).appTop.hom

/-- The morphism of the site from the object of an étale chart to `T` along which the chart maps
to `T`. -/
abbrev chartToTarget (V : SmallEtale B S hS X.1) : V.1.left ⟶ T :=
  yoneda.preimage (V.1.hom ≫ π.hom)

include hpb in
/-- **A base change of a closed immersion of schemes is a closed immersion.** -/
theorem isClosedImmersion_of_isPullback_schemeSpaceMap
    (hι : AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map ι)) :
    IsClosedImmersion B S hS i.hom :=
  have := isClosedImmersion_isStableUnderBaseChange B S hS
  MorphismProperty.of_isPullback ((AlgebraicSpaces.isPullback_hom B S hS hpb).flip)
    ((presheaf_yoneda_map_iff B S hS inferInstance _).2 hι)

include hpb in
/-- The square exhibiting the base change of `Z` to an étale chart of `X` as the base change of
`ι` along the chart. -/
theorem isPullback_chart_of_isPullback (hf : yoneda.relativelyRepresentable i.hom)
    (V : SmallEtale B S hS X.1) :
    IsPullback (yoneda.preimage (hf.fst V.1.hom ≫ p.hom)) (hf.snd V.1.hom)
      ι (chartToTarget B S hS π V) := by
  have h2 : IsPullback (yoneda.map (yoneda.preimage (hf.fst V.1.hom ≫ p.hom)))
      (yoneda.map (hf.snd V.1.hom)) (yoneda.map ι) (yoneda.map (chartToTarget B S hS π V)) := by
    rw [yoneda.map_preimage, yoneda.map_preimage]
    exact (hf.isPullback V.1.hom).paste_horiz ((AlgebraicSpaces.isPullback_hom B S hS hpb).flip)
  exact IsPullback.of_map_of_faithful yoneda h2

/-- The base change `i` of a morphism of the site is relatively representable. -/
private theorem relativelyRepresentable_of_isPullback
    (hpb : IsPullback i p π (schemeSpaceMap ι)) : yoneda.relativelyRepresentable i.hom :=
  MorphismProperty.of_isPullback ((AlgebraicSpaces.isPullback_hom B S hS hpb).flip)
    (Functor.relativelyRepresentable.map yoneda _)

variable [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
  [IsAffine ((BigFppfOver.toScheme B S hS).obj T')]

include hpb in
/-- **The ideal of the base change on an affine chart.** On an affine étale chart `V` of `X` the
kernel of the structure map of `i` is the extension of `J = ker(Γ(T) ⟶ Γ(T'))` along
`Γ(T) ⟶ Γ(V)`. -/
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
