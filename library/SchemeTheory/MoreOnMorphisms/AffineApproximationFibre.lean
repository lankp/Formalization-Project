/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/EtaleNeighbourhood/AffineApproximationFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.IrreducibleFibres
public import Preliminaries.Topology.Noetherian.Defs
public import Preliminaries.Topology.Noetherian.LocallyConnected
public import SchemeTheory.LimitsOfSchemes.Descending.ConstructibleImage
public import SchemeTheory.LimitsOfSchemes.Perfect.Limits
public import SchemeTheory.MoreOnFlatness.GeometricallyIntegral.SmoothGenericFibre
public import SchemeTheory.MoreOnMorphisms.ConnectedComponentSection.FibreComparison
public import SchemeTheory.MoreOnMorphisms.GenericFibre.GenericResidueField
public import SchemeTheory.MoreOnMorphisms.GenericFibre.GeometricComponentCountConstructible
public import SchemeTheory.MoreOnMorphisms.NowhereDenseFibres.ComponentCount
public import SchemeTheory.MoreOnMorphisms.Reduced
public import SchemeTheory.MoreOnMorphisms.SpreadOut
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.MorphismsOfSchemes.Dominant.GenericPoints
public import SchemeTheory.MorphismsOfSchemes.GeometricComponents
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Defs
public import SchemeTheory.Schemes.IdealSheafEqToHom
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact
public import SchemeTheory.Varieties.Geometrically.ConnectedCriterion
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The locus of geometrically irreducible fibres

## Main results

* `AlgebraicGeometry.isLocallyConstructible_geometricallyIrreducible_fiber`: for a morphism of
  finite presentation, the set of points with geometrically irreducible fibre is locally
  constructible.

## References

* [Stacks Project, Tag 055B](https://stacks.math.columbia.edu/tag/055B)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Topology

universe u

namespace AlgebraicGeometry

/-- A fibre is geometrically irreducible if and only if it has one geometric irreducible component.
See also [EGA IV, 4.5.2]. -/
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
    · exact fun _ ↦ ⟨_, irreducibleComponents_eq_singleton⟩
  exact hgeom.trans hcount.symm

/-- Let `f` be of finite presentation.  Then the set of points with geometrically irreducible fibre
is locally constructible ([Stacks, Tag 055B] for one component). -/
@[ega "IV 9.7.7"]
theorem isLocallyConstructible_geometricallyIrreducible_fiber {X Y : Scheme.{u}}
    (f : X ⟶ Y) (hf : FinitePresentation f) :
    IsLocallyConstructible
      {y : Y | GeometricallyIrreducible (f.fiberToSpecResidueField y)} := by
  simp_rw [geometricallyIrreducible_fiber_iff_componentCount_eq_one]
  exact isLocallyConstructible_geometricIrreducibleComponentCount_fiber f hf 1

end AlgebraicGeometry
