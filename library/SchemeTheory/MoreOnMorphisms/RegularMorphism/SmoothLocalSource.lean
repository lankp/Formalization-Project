/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/RegularMorphism/SmoothLocalSource.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.LocalOnSource.Fpqc
public import SchemeTheory.Descent.SchemeProperty.Regular
public import SchemeTheory.MoreOnMorphisms.RegularMorphism.FppfLocalTarget
public import SchemeTheory.Descent.Morphisms.SyntomicScheme
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings
public import SchemeTheory.Varieties.Geometrically.RegularNoetherian
import SchemeTheory.FundamentalGroupsOfSchemes.Descent.EtaleLocal.Normal
import SchemeTheory.Descent.LocalProperties.Criterion
import SchemeTheory.Descent.FiniteLocallyFree.FpqcDescent
import SchemeTheory.MoreOnMorphisms.NormalMorphism
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Preliminaries.Fields.Flat.FaithfullyFlat.Basic
import Preliminaries.Tags.StacksAttribute
import SchemeTheory.Varieties.Geometrically.BaseChange
import SchemeTheory.Varieties.Geometrically.NormalTFAE
import Preliminaries.CommutativeAlgebra.IntegrallyClosed.FaithfullyFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.Data.List.TFAE
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import SchemeTheory.Varieties.Morphisms.CohenMacaulay.FieldExtensionStalk
import SchemeTheory.Varieties.Geometrically.Normal
import Preliminaries.CommutativeAlgebra.GeometricallyNormal.Defs
import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TFAE
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import SchemeTheory.Descent.LocalProperties.Noetherian
import SchemeTheory.MoreOnMorphisms.FppfLocalTarget
import SchemeTheory.Varieties.Defs.Dimension.NoetherianFibre
import Preliminaries.CommutativeAlgebra.Smooth.Normal

/-!
# Regular morphisms with locally Noetherian fibres are smooth local on the source

For a morphism of schemes, the property of having locally Noetherian fibres and being regular may
be tested after a smooth covering of the source.

## Main results

* `AlgebraicGeometry.isGeometricallyRegular_iff_isRegular_baseChange`: for a locally Noetherian
  scheme over a field, geometric regularity is regularity of every base change to a finitely
  generated field extension.

## Implementation notes

The property splits into three conjuncts: locally Noetherian fibres, flatness, and geometric
regularity of every fibre. The first is Tag 0392 and the second Tag 036K, each transferred from
the fppf, respectively fpqc, topology along the comparison of covering families; so only the
third needs an argument.

Regularity of schemes is a smooth local condition, which is
`AlgebraicGeometry.isRegular_isLocal_smooth`. Geometric regularity over a field is regularity of
all base changes to finitely generated extensions, and a smooth covering family of the scheme
base changes to a smooth covering family of each of those, so that locality applies to each
fibre separately.

## References

* [Stacks Project, Tag 07RA](https://stacks.math.columbia.edu/tag/07RA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CommRingCat

universe u

namespace AlgebraicGeometry

/-- **Stacks Project, Tag 038V**, the equivalence of conditions (1) and (2). For a locally
Noetherian scheme over a field, geometric regularity is regularity of every base change to a
finitely generated field extension. -/
public theorem isGeometricallyRegular_iff_isRegular_baseChange (k : Type u) [Field k]
    (X : Scheme.{u}) [IsLocallyNoetherian X] (f : X ⟶ Spec (.of k)) :
    IsGeometricallyRegular f ↔
      ∀ (K : Type u) [Field K] [Algebra k K] [Algebra.EssFiniteType k K],
        IsRegular (pullback f (Spec.map (ofHom (algebraMap k K)))) := by
  refine ⟨fun h K _ _ _ => ?_, fun h x K _ _ _ x' _ => ?_⟩
  · have _ : IsLocallyNoetherian (pullback f (Spec.map (ofHom (algebraMap k K)))) :=
      (isLocallyNoetherian_baseChange_iff k K X f).mp inferInstance
    exact (isRegular_iff_regular_stalks _).mpr ⟨inferInstance, fun z =>
      h (pullback.fst f (Spec.map (ofHom (algebraMap k K))) z) K z rfl⟩
  · exact ((isRegular_iff_regular_stalks _).mp (h K)).2 x'

end AlgebraicGeometry
