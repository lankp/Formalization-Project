/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/RegularMorphism/SmoothLocalSource.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.Descent.LocalProperties.Regular
public import SchemeTheory.Descent.SchemeProperty.Regular
public import SchemeTheory.MoreOnMorphisms.FppfLocalTarget
public import SchemeTheory.MoreOnMorphisms.RegularMorphism.FppfLocalTarget
public import SchemeTheory.Varieties.Geometrically.Regular
public import SchemeTheory.Varieties.Geometrically.RegularNoetherian
import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
import SchemeTheory.FundamentalGroupsOfSchemes.Descent.EtaleLocal.Normal
import SchemeTheory.MoreOnMorphisms.NormalMorphism

/-!
# Geometric regularity by base change of the field

## Main results

* `AlgebraicGeometry.isGeometricallyRegular_iff_isRegular_baseChange`: a locally Noetherian scheme
  over a field is geometrically regular if and only if its base changes to the finitely generated
  field extensions are regular.

## References

* [Stacks Project, Tag 038V](https://stacks.math.columbia.edu/tag/038V)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CommRingCat

universe u

namespace AlgebraicGeometry

/-- A locally Noetherian scheme over a field is geometrically regular if and only if its base
changes to the finitely generated field extensions are regular ([Stacks, Tag 038V], (1) and (2)). -/
public theorem isGeometricallyRegular_iff_isRegular_baseChange (k : Type u) [Field k]
    (X : Scheme.{u}) [IsLocallyNoetherian X] (f : X ⟶ Spec (.of k)) :
    IsGeometricallyRegular f ↔
      ∀ (K : Type u) [Field K] [Algebra k K] [Algebra.EssFiniteType k K],
        IsRegular (pullback f (Spec.map (ofHom (algebraMap k K)))) := by
  refine ⟨fun h K _ _ _ ↦ ?_, fun h x K _ _ _ x' _ ↦ ?_⟩
  · have _ : IsLocallyNoetherian (pullback f (Spec.map (ofHom (algebraMap k K)))) :=
      (isLocallyNoetherian_baseChange_iff k K X f).mp inferInstance
    exact (isRegular_iff_regular_stalks _).mpr ⟨inferInstance, fun z ↦
      h (pullback.fst f (Spec.map (ofHom (algebraMap k K))) z) K z rfl⟩
  · exact ((isRegular_iff_regular_stalks _).mp (h K)).2 x'

end AlgebraicGeometry
