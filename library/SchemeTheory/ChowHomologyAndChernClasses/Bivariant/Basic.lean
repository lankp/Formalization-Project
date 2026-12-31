/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/Bivariant/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Pullback
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.PullbackStalk
public import SchemeTheory.ChowHomologyAndChernClasses.OrderOfVanishing
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.Schemes.FibreResidueField
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Equidimensional
public import SchemeTheory.ChowHomologyAndChernClasses.ChernComponent.ClassRule
public import SchemeTheory.Divisors.Chow.MeromorphicSheafComparison.GenericStalk
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.ChowHomologyAndChernClasses.GenericFibre

/-!
# The base changes of a morphism along two test schemes

## Main definitions

* `DCAG.Chow.bivariantBaseChangeMap`: the map `T' ×_Y X ⟶ T ×_Y X` induced by `T' ⟶ T`.

## Main results

* `DCAG.Chow.isPullback_bivariantBaseChangeMap`: the square it forms with the two projections to the
  test schemes is cartesian.

## References

* [Stacks Project, Tag 0B76](https://stacks.math.columbia.edu/tag/0B76)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Chow

/-! ### Base change of the chosen pullback -/

/-- The map `T' ×_Y X ⟶ T ×_Y X` between two base changes of `f : X ⟶ Y` induced by a morphism
`h : T' ⟶ T` of their bases. -/
abbrev bivariantBaseChangeMap {X Y T T' : Scheme.{u}} (f : X ⟶ Y) (g : T ⟶ Y) (h : T' ⟶ T) :
    pullback f (h ≫ g) ⟶ pullback f g :=
  pullback.map f (h ≫ g) f g (𝟙 X) h (𝟙 Y) (by simp) (by simp)

/-! ### Bivariant classes -/

variable (C : ChowSituation.{u}) {X Y : Scheme.{u}} (sX : X ⟶ C.S)
  [LocallyOfFiniteType sX] (sY : Y ⟶ C.S) [LocallyOfFiniteType sY] (f : X ⟶ Y)
  [LocallyOfFiniteType f] (hf : f ≫ sY = sX) (p : ℤ)

/-- The canonical map between two base changes of `f : X ⟶ Y` is itself a base change: the square
it forms with the two projections to the test schemes is cartesian. -/
public theorem isPullback_bivariantBaseChangeMap {X Y T T' : Scheme.{u}} (f : X ⟶ Y) (g : T ⟶ Y)
    (h : T' ⟶ T) :
    IsPullback (pullback.snd f (h ≫ g)) (bivariantBaseChangeMap f g h) h (pullback.snd f g) := by
  refine (IsPullback.of_hasPullback (pullback.snd f g) h).flip.of_iso
    (pullbackLeftPullbackSndIso f g h) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · refine (pullback.hom_ext ?_ ?_).symm
    · simp [bivariantBaseChangeMap, pullback.map]
    · simp only [bivariantBaseChangeMap, pullback.map, Category.comp_id, Category.assoc,
        pullback.lift_snd, pullbackLeftPullbackSndIso_hom_snd_assoc, Iso.refl_hom]
      exact pullback.condition.symm
  · simp
  · simp

end DCAG.Chow

end
