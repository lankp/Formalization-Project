/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BlowupEtaleLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupFlatBaseChange
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransform
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformEtaleRestriction
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedReduced
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleLocalRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleGeometricPointCriterion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceDeterminedByPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleLocallyRinged
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StalkIndependenceOfGeometricPoint
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociatedFieldExtension
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Functoriality
public import Preliminaries.CommutativeAlgebra.TensorProduct.LocalAlgebra
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.FinitePresentationSections
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.LocalGeneration
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# Étale localization of a blowup

Let `b : 𝔅' ⟶ 𝔅` be the blowup of `𝔅` in `Z`, `f : X ⟶ 𝔅` a morphism, and

```
U ⟶ X
↓     ↓
𝒱 ⟶ 𝔅
```

a commutative square with étale horizontal arrows.  Let `v' : 𝒱' ⟶ 𝒱` be the blowup of `𝒱` in the
inverse image of `Z`.  Then `𝒱' = 𝒱 ×_𝔅 𝔅'`, and `U ×_𝒱 𝒱' ⟶ X ×_𝔅 𝔅'` is étale (Stacks 0863, part
(1)).

## Main results

* `AlgebraicGeometry.Space.isEtale_baseChange_blowup_of_isEtale`: blowing up commutes with étale
  base change ([Stacks, Tag 0863], part (1)).
* `AlgebraicGeometry.Space.range_pointsMap_preimage_exceptional`: the points of the exceptional
  divisor of `v'` are the inverse image of those of the exceptional divisor of `b`.

## References

* [Stacks Project, Tag 0863](https://stacks.math.columbia.edu/tag/0863)
* [Stacks Project, Tag 085S](https://stacks.math.columbia.edu/tag/085S)
* [Stacks Project, Tag 085U](https://stacks.math.columbia.edu/tag/085U)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Stacks 0863, part (1).**  Let `b : 𝔅' ⟶ 𝔅` be the blowup of `𝔅` in `Z`, `v : 𝒱 ⟶ 𝔅` étale, and
`v' : 𝒱' ⟶ 𝒱` the blowup of `𝒱` in the inverse image of `Z`.  Let `u : U ⟶ X` be étale and
`u ≫ f = w ≫ v`.  Then there is an étale morphism `m : 𝒱' ⟶ 𝔅'` that makes `𝒱'` the fibre product
`𝒱 ×_𝔅 𝔅'`, and the induced morphism `U ×_𝒱 𝒱' ⟶ X ×_𝔅 𝔅'` is étale. -/
@[stacks 0863 "part (1)"]
theorem isEtale_baseChange_blowup_of_isEtale
    {𝔅 X 𝒱 U B' V' W W' : AlgebraicSpaces B S hS}
    {Z : ClosedSubspaces B S hS 𝔅.1} {b : B' ⟶ 𝔅} (hb : IsBlowupAlong B S hS Z b)
    {f : X ⟶ 𝔅} {v : 𝒱 ⟶ 𝔅} (hv : IsEtale B S hS v.hom)
    {u : U ⟶ X} (hu : IsEtale B S hS u.hom) {w : U ⟶ 𝒱} (hcomm : u ≫ f = w ≫ v)
    {v' : V' ⟶ 𝒱} (hv' : IsBlowupAlong B S hS (preimageClosedSubspace v Z) v')
    {pX : W ⟶ X} {pB' : W ⟶ B'} (sq : IsPullback pX pB' f b)
    {qU : W' ⟶ U} {qV' : W' ⟶ V'} (sq' : IsPullback qU qV' w v') :
    ∃ m : V' ⟶ B', IsPullback v' m v b ∧ IsEtale B S hS m.hom ∧
      ∃ can : W' ⟶ W, can ≫ pX = qU ≫ u ∧ can ≫ pB' = qV' ≫ m ∧
        IsEtale B S hS can.hom := by
  obtain ⟨m, sqm⟩ := exists_isPullback_blowup_of_isFlat (isFlat_of_isEtale B S hS hv) hb hv'
  refine ⟨m, sqm, isEtale_of_isPullback B S hS v' m v b sqm hv, ?_⟩
  have sbig : IsPullback (qV' ≫ m) qU b (u ≫ f) := by
    rw [hcomm]
    exact sq'.flip.paste_horiz sqm.flip
  have hlift : (qV' ≫ m) ≫ b = (qU ≫ u) ≫ f := by rw [sbig.w, Category.assoc]
  have hcart : IsPullback (sq.flip.lift (qV' ≫ m) (qU ≫ u) hlift) qU pX u :=
    IsPullback.of_right' sbig sq.flip
  refine ⟨sq.flip.lift (qV' ≫ m) (qU ≫ u) hlift, sq.flip.lift_snd _ _ _,
    sq.flip.lift_fst _ _ _, ?_⟩
  exact isEtale_of_isPullback B S hS qU _ u pX hcart.flip hu

/-- Let `v' ≫ v = m ≫ b`.  Then the points of `v'⁻¹(v⁻¹(Z))` are the inverse image under `|m|` of
the points of `b⁻¹(Z)`. -/
theorem range_pointsMap_preimage_exceptional {𝔅 𝒱 B' V' : AlgebraicSpaces B S hS}
    {Z : ClosedSubspaces B S hS 𝔅.1} {b : B' ⟶ 𝔅} {v : 𝒱 ⟶ 𝔅} {v' : V' ⟶ 𝒱} {m : V' ⟶ B'}
    (sqm : IsPullback v' m v b) :
    Set.range (pointsMap B S hS ((Z.1.preimage v.hom).preimage v'.hom).toFunctor
        ((Z.1.preimage v.hom).preimage v'.hom).ι) =
      pointsMap B S hS V'.1 m.hom ⁻¹'
        Set.range (pointsMap B S hS (Z.1.preimage b.hom).toFunctor
          (Z.1.preimage b.hom).ι) := by
  rw [range_pointsMap_preimage_ι B S hS v'.hom (Z.1.preimage v.hom),
    range_pointsMap_preimage_ι B S hS v.hom Z.1,
    range_pointsMap_preimage_ι B S hS b.hom Z.1,
    ← Set.preimage_comp, ← Set.preimage_comp,
    ← pointsMap_comp B S hS V'.1 v'.hom v.hom,
    ← pointsMap_comp B S hS V'.1 m.hom b.hom]
  exact congrArg (fun g ↦ pointsMap B S hS V'.1 g ⁻¹'
      Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι))
    (congrArg (fun g : V' ⟶ 𝔅 ↦ g.hom) sqm.w)

end AlgebraicGeometry.Space

end
