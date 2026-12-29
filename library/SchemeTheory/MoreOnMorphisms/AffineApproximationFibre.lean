/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/EtaleNeighbourhood/AffineApproximationFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import SchemeTheory.MorphismsOfSchemes.Closure.SchemeTheoreticallyDense
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Localization.BaseChange
public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.GenericFlatness.Noetherian
public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.GenericFlatness.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.GenericFlatness.GenericFinitePresentation
public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.GenericFlatness.Locus
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import Preliminaries.CommutativeAlgebra.Smooth.SmoothLocusAffine
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.NoetherianSpace
public import SchemeTheory.Varieties.Geometrically.Reduced
public import SchemeTheory.Varieties.Geometrically.ReducedGenericPoints
public import Preliminaries.CommutativeAlgebra.Separable.TFAE
public import Preliminaries.CommutativeAlgebra.FormallySmooth.Field
public import SchemeTheory.MoreOnMorphisms.SpreadOut
public import SchemeTheory.MoreOnFlatness.GeometricallyIntegral.OpenLocus
public import SchemeTheory.MoreOnFlatness.GeometricallyIntegral.SmoothGenericFibre
public import Preliminaries.CommutativeAlgebra.Smooth.LocusBaseChange
public import Preliminaries.CommutativeAlgebra.Smooth.Reduced
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import SchemeTheory.MoreOnMorphisms.Reduced
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.Constructible
public import Mathlib.RingTheory.Smooth.NoetherianDescent
public import Mathlib.RingTheory.TensorProduct.Maps
public import SchemeTheory.MoreOnMorphisms.AffineModel
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Defs
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.FaithfullyFlatModel
public import Preliminaries.CommutativeAlgebra.Sequence.RegularLocus
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.FiniteTypeModel
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.DirectedModel
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.UniverseTransport
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
public import Preliminaries.CommutativeAlgebra.FinitePresentation.FiniteTypeSystem
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Specialization
public import Preliminaries.CommutativeAlgebra.RelativeDimension.Semicontinuity
public import Preliminaries.CommutativeAlgebra.RelativeDimension.BaseChange
public import Preliminaries.CommutativeAlgebra.RelativeDimension.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Relative
public import Preliminaries.CommutativeAlgebra.Syntomic.Morphisms
public import Preliminaries.CommutativeAlgebra.MvPolynomial.MaximalIdeal
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.OpenLocus
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroTor
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroCriterion
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.FibreCriteria
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.TorAndNilpotentDescent
public import Preliminaries.CommutativeAlgebra.Flat.OpenFlatLocus
public import Preliminaries.CommutativeAlgebra.QuasiFinite.Locus
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.DimensionCriterion
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.Depth
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.ReesExchange
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.LocalRingMap
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.QuasiFiniteFactorization
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ModuleDescent.ModuleColimit
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ModuleDescent.LinearMapDescent
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ModuleDescent.SubringDescent
public import SchemeTheory.MoreOnMorphisms.GenericFibre.GenericResidueField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import SchemeTheory.MoreOnMorphisms.NowhereDenseFibres.ComponentCount
public import SchemeTheory.MorphismsOfSchemes.Dominant.GenericPoints
public import Preliminaries.Topology.Noetherian.LocallyConnected
public import SchemeTheory.MoreOnMorphisms.GenericFibre.ShrinkingConsequences
public import SchemeTheory.Varieties.Defs.Fibre
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.Topology.Irreducible
public import SchemeTheory.Varieties.Geometrically.ConnectedCriterion
public import SchemeTheory.MoreOnMorphisms.GenericFibre.GeometricComponentCountConstructible

public import SchemeTheory.Varieties.Geometrically.IrreducibleSeparableClosure

/-!
# Noetherian approximation of an affine morphism with geometrically good fibres

A morphism of affine schemes of finite presentation all of whose fibres are geometrically
irreducible, respectively geometrically connected, respectively geometrically reduced, is the base
change of such a morphism between affine schemes over a base of finite type over `Spec ℤ`.

## Implementation notes

The approximation diagram is `AlgebraicGeometry.FiniteTypeAffineModel` and the limit argument is
`AlgebraicGeometry.exists_finiteTypeAffineModel_fiberwise`: what has to be supplied for a
fibrewise condition is its compatibility with base change and the local constructibility of its
locus. In the irreducible case these are Tag 0555 and Tag 055B, the latter through the
identification of the locus of geometrically irreducible fibres with the level set at `1` of the
number of geometrically irreducible components of the fibres; in the connected case they are
Tag 055F and Tag 055I, through the analogous identification for the number of geometric
connected components.

Tag 055B is used in the form carrying the conclusions of Tags 0554 and 0559 as hypotheses, with
those two supplied here, rather than in its assembled form, so that this file does not depend on
the whole chain of consequences drawn from them.

In the reduced case the two ingredients are Tag 0576 and Tag 0579; the latter is available in its
affine Noetherian case, which is exactly the case the limit argument asks for, as
`AlgebraicGeometry.isLocallyConstructible_geometricallyReduced_fiber_of_isAffine`.

## References

* [Stacks Project, Tag 05FG](https://stacks.math.columbia.edu/tag/05FG)
* [Stacks Project, Tag 05FH](https://stacks.math.columbia.edu/tag/05FH)
* [Stacks Project, Tag 05FI](https://stacks.math.columbia.edu/tag/05FI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Topology

universe u

namespace AlgebraicGeometry

/-- A fibre is geometrically irreducible exactly when its number of geometrically irreducible
components is one: both say that the base change of the fibre to a separable closure of the
residue field is irreducible. -/
@[ega "IV 4.5.2" "more general"]
private theorem geometricallyIrreducible_fiber_iff_componentCount_eq_one
    {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y) :
    GeometricallyIrreducible (f.fiberToSpecResidueField y) ↔
      geometricIrreducibleComponentCount f y = 1 := by
  let k := Y.residueField y
  let ksep := SeparableClosure k
  let g := f.fiberToSpecResidueField y
  let Z := pullback g (Spec.map (CommRingCat.ofHom (algebraMap k ksep)))
  have hgeom : GeometricallyIrreducible g ↔ IrreducibleSpace ↥Z := by
    simpa [Z] using
      (geometricallyIrreducible_tfae_of_isSepClosure k (f.fiber y) g ksep).out 1 3
  have hcount : geometricIrreducibleComponentCount f y = 1 ↔ IrreducibleSpace ↥Z := by
    rw [← encard_irreducibleComponents_geometricFiber f y ksep]
    change (irreducibleComponents Z).encard = 1 ↔ IrreducibleSpace ↥Z
    rw [Set.encard_eq_one]
    constructor
    · rintro ⟨C, hC⟩
      have hCmem : C ∈ irreducibleComponents Z := by simp [hC]
      obtain rfl : C = Set.univ := by simpa [hC] using sUnion_irreducibleComponents (X := Z)
      exact (irreducibleSpace_def Z).2 hCmem.1
    · exact fun _ => ⟨_, irreducibleComponents_eq_singleton⟩
  exact hgeom.trans hcount.symm

/-- The locus of geometrically irreducible fibres is the level set at `1` of the number of
geometrically irreducible components of the fibres, hence locally constructible by Tag 055B. -/
@[ega "IV 9.7.7"]
theorem isLocallyConstructible_geometricallyIrreducible_fiber {X Y : Scheme.{u}}
    (f : X ⟶ Y) (hf : FinitePresentation f) :
    IsLocallyConstructible
      {y : Y | GeometricallyIrreducible (f.fiberToSpecResidueField y)} := by
  simp_rw [geometricallyIrreducible_fiber_iff_componentCount_eq_one]
  exact isLocallyConstructible_geometricIrreducibleComponentCount_fiber
    irreducibleComponentsLowerBoundAfterShrinking geometricallyIrreducibleAfterShrinking f hf 1

end AlgebraicGeometry
