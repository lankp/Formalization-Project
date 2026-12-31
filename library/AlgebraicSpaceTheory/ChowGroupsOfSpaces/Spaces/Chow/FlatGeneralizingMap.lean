/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Chow/FlatPreimageDominance.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.EtaleChartGeneralizations
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresFiniteDecent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreConditions
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericPointsFiniteComponents
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.TranscendenceDegreeChart
public import Preliminaries.Topology.Dimension.DimensionFunction
public import SchemeTheory.ConstructionsOfSchemes.RelativeDifferentialStalk.PullbackMono
public import SchemeTheory.Descent.Germ.TranscendenceDegreeFinite
public import SchemeTheory.MorphismsOfSchemes.FiniteType.UniversallyCatenary
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Generizations lift along flat morphisms

Let `f : X ⟶ Y` be a flat morphism of algebraic spaces, where `Y` is decent.  The map `|X| ⟶ |Y|` on
points lifts generizations.

## Main results

* `AlgebraicGeometry.Space.generalizingMap_pointsMap_of_isFlat`: the statement above.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03K2, 03MM
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] pointTopology

/-- A flat morphism of schemes in the site lifts generizations of the points of the presheaves that
the schemes represent. -/
private theorem generalizingMap_pointsMap_yoneda_map {U V : BigFppfOver B S hS} (h : U ⟶ V)
    (hh : _root_.AlgebraicGeometry.Flat ((BigFppfOver.toScheme B S hS).map h)) :
    GeneralizingMap (pointsMap B S hS (yoneda.obj U) (yoneda.map h)) := by
  let eU := schemePointsHomeomorph B S hS U
  let eV := schemePointsHomeomorph B S hS V
  intro u v huv
  obtain ⟨w, hw, hwv⟩ := _root_.AlgebraicGeometry.Flat.generalizingMap
    ((BigFppfOver.toScheme B S hS).map h)
    ((huv.map eV.continuous).trans
      (specializes_of_eq (pointsToScheme_pointsMap_yoneda B S hS h u)))
  refine ⟨eU.symm w, (hw.map eU.symm.continuous).trans
    (specializes_of_eq (eU.symm_apply_apply u)), eV.injective ?_⟩
  exact (pointsToScheme_pointsMap_yoneda B S hS h _).trans
    ((congrArg _ (eU.apply_symm_apply w)).trans hwv)

/-- Let `f : X ⟶ Y` be a flat morphism of algebraic spaces, where `Y` is decent.  A generization of
the image of a point of `X` is the image of a generization of the point. -/
theorem generalizingMap_pointsMap_of_isFlat
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hYdec : IsDecentSpace B S hS Y) {f : X ⟶ Y}
    (hflat : IsFlat B S hS f) :
    GeneralizingMap (pointsMap B S hS X f) := by
  obtain ⟨U, V, p, q, h, hpEt, hqEt, hpSurj, hsq, hhFlat⟩ :=
    ((isFlat_tfae B S hS hX hY f).out 1 8).mp hflat
  have hmulEtale := isMultiplicative_presheaf_etale B S hS
  have hflat' : _root_.AlgebraicGeometry.Flat ((BigFppfOver.toScheme B S hS).map h) :=
    hhFlat U V (𝟙 (yoneda.obj U)) (𝟙 (yoneda.obj V)) h (hmulEtale.id_mem _) (hmulEtale.id_mem _)
      (by simp)
  have hcomm (w : points B S hS (yoneda.obj U)) :
      pointsMap B S hS (yoneda.obj V) q (pointsMap B S hS (yoneda.obj U) (yoneda.map h) w) =
        pointsMap B S hS X f (pointsMap B S hS (yoneda.obj U) p w) := by
    rw [← pointsMap_comp_apply, ← pointsMap_comp_apply, hsq]
  intro x y hxy
  obtain ⟨u, rfl⟩ := hpSurj x
  rw [← hcomm] at hxy
  obtain ⟨v, hv, rfl⟩ := generalizingMap_pointsMap_of_isDecentSpace B S hS Y hYdec V q
    ((isEtale_iff_presheaf_of_yoneda B S hS q).1 hqEt) hxy
  obtain ⟨w, hw, rfl⟩ := generalizingMap_pointsMap_yoneda_map B S hS h hflat' hv
  exact ⟨pointsMap B S hS (yoneda.obj U) p w, hw.map (continuous_pointsMap B S hS p),
    (hcomm w).symm⟩

end AlgebraicGeometry.Space

end
