/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ZariskiLocallyQuasiSeparatedSchematicLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineEtaleDescent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Different.Support.EtaleDiscreteFibres
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.CodimensionZeroCriterion
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReasonableImpliesFiniteFibres
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonableImpliesReasonable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ZariskiLocallyQuasiSeparatedVeryReasonable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiLocallyQuasiSeparatedTfae

/-!
# Zariski locally quasi-separated algebraic spaces are decent

## Main results

* `AlgebraicGeometry.Space.isDecentSpace_of_isZariskiLocallyQuasiSeparatedOver`: a Zariski locally
  quasi-separated algebraic space is decent.
* `AlgebraicGeometry.Space.denseRange_schematicLocus_of_isZariskiLocallyQuasiSeparatedOver`: its
  schematic locus is dense.
* `AlgebraicGeometry.Space.localRingDimension_eq_zero_iff_mem_genericPoints_of_quasiSeparated`: a
  point of a quasi-separated algebraic space has a local ring of dimension zero if and only if it is
  a generic point of an irreducible component.

## Implementation notes

The hypothesis `hZ` says that the site contains the terminal scheme.

## References

* [Stacks Project, Tag 06NH](https://stacks.math.columbia.edu/tag/06NH)
* [Stacks Project, Tag 0ADC](https://stacks.math.columbia.edu/tag/0ADC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)


/-- A Zariski locally quasi-separated algebraic space over `S` is decent. -/
theorem isDecentSpace_of_isZariskiLocallyQuasiSeparatedOver
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    (hqs : IsZariskiLocallyQuasiSeparatedOver B S hS F) :
    IsDecentSpace B S hS F :=
  (isDecentSpace_iff_hasFiniteChartAndRelationFibersAtEveryPoint B S hS F hF).2
    (hasFiniteChartAndRelationFibersAtEveryPoint_of_isReasonableSpace B S hS F
      (isReasonableSpace_of_isVeryReasonableSpace B S hS F hF
        (isVeryReasonableSpace_of_isAbsolutelyZariskiLocallyQuasiSeparated B S hS F hF
          (((isZariskiLocallyQuasiSeparatedOver_tfae B S hS F hF).out 1 2).mp hqs))))

/-- The schematic locus of a Zariski locally quasi-separated algebraic space over `S` is dense. -/
@[stacks 06NH "density"]
theorem denseRange_schematicLocus_of_isZariskiLocallyQuasiSeparatedOver
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    (hqs : IsZariskiLocallyQuasiSeparatedOver B S hS F) :
    DenseRange (pointsMap B S hS (schematicLocus B S hS F).toFunctor
      (schematicLocus B S hS F).ι) := by
  obtain ⟨G, hGopen, hGrep, hGdense⟩ :=
    exists_denseRange_isRepresentable_isOpenSubspace_of_isDecentSpace B S hS hF
      (isDecentSpace_of_isZariskiLocallyQuasiSeparatedOver B S hS F hF hqs)
  exact hGdense.mono (range_pointsMap_ι_le_schematicLocus B S hS G hGopen hGrep)

/-- A quasi-separated algebraic space over `S` is Zariski locally quasi-separated over `S`. -/
theorem isZariskiLocallyQuasiSeparatedOver_of_quasiSeparated
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    (hqs : IsAbsolutelyQuasiSeparated B S hS F) :
    IsZariskiLocallyQuasiSeparatedOver B S hS F :=
  ((isZariskiLocallyQuasiSeparatedOver_tfae B S hS F hF).out 2 1).mp
    (isAbsolutelyZariskiLocallyQuasiSeparated_of_isAbsolutelyQuasiSeparated B S hS F hF hqs)

/-- A point of a quasi-separated algebraic space has a local ring of dimension zero if and only if
it is a generic point of an irreducible component of the space of points. -/
@[stacks 0ADC "the equivalence of conditions (1), (2) and (3)"]
theorem localRingDimension_eq_zero_iff_mem_genericPoints_of_quasiSeparated
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    (hqs : IsAbsolutelyQuasiSeparated B S hS F) (x : points B S hS F) :
    localRingDimension B S hS x = 0 ↔ x ∈ genericPoints (points B S hS F) :=
  (mem_genericPoints_iff_localRingDimension_eq_zero B S hS hF
    (isDecentSpace_of_isZariskiLocallyQuasiSeparatedOver B S hS F hF
      (isZariskiLocallyQuasiSeparatedOver_of_quasiSeparated B S hS F hF hqs)) x).symm

end AlgebraicGeometry.Space
