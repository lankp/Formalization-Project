/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjFlat/Twists.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.RelativeProjFlat.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStructureSheaf
public import Preliminaries.CommutativeAlgebra.Flat.DirectLimit
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjFlat.GradedPieces
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.Statement

/-!
# Relative flatness of the twists on a relative projective spectrum

Let `S` be a scheme and `A` a quasi-coherent graded `𝒪_S`-algebra. If the homogeneous piece `A_n`
is a flat `𝒪_S`-module for all sufficiently large `n`, then every twist `𝒪_X(t)` on the relative
projective spectrum `X = Proj_S(A)` is flat over `S`.

Flatness of a quasi-coherent module over the target is a condition on affine opens upstairs and
downstairs (`AlgebraicGeometry.isFlatOver_tfae`). The affine opens used here are the standard
opens `D₊(f)` of the charts: the chart over an affine open `U` of the base is the absolute
`Proj (A(U))`, the twists restrict on it to the absolute twists, and the sections of the absolute
twist over `D₊(f)` are flat over `Γ(S, U)` by
`DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra.flat_twistSections`.

## Implementation notes

The twists are taken as a parameter: `DCAG.AlgebraicGeometry.RelativeProjTwists.TwistData` is
the structure Tag 01NR produces, and the statement is made for an arbitrary term of it. That is
this development's convention for every other result about the twists, and it is the general
form — the assertion about a particular glued family of twists is the instantiation of this one
at that family.

The quantification is not vacuous. Tag 01NR's existence assertion is discharged, for every
quasi-coherent graded `𝒪_S`-algebra and with no hypothesis beyond the algebra itself, by
`DCAG.AlgebraicGeometry.GluedTwistAlgebra.twistDataOfGradedAlgebra`
(`GluedTwistAlgebra/Assemble.lean`, `@[stacks 01NR]`), so the twists of Tag 0D4C's statement do
exist and this result applies to them.

## References

* [Stacks Project, Tag 0D4C](https://stacks.math.columbia.edu/tag/0D4C)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01U4](https://stacks.math.columbia.edu/tag/01U4)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjTwists
open DCAG.AlgebraicGeometry.RelativeProjTwistGlue

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjFlat

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S)

include A in
/-- **The structure morphism of a relative `Proj`, read on sections over a standard affine open of
a chart.** It is the composite of the structure map `Γ(S, U) → A(U)_0 → A(U)_(f)` with the
identification of `A(U)_(f)` with the functions on `D₊(f)`. -/
public theorem chart_appLE (U : S.Opens) (hU : IsAffineOpen U) {d : ℕ}
    {f : A.sectionRing U} (hf : f ∈ A.grading U d) (hd : 0 < d)
    (h : Proj.basicOpen (A.grading U) f ≤
      ((relativeProj A).chart U hU ≫ (relativeProj A).toBase) ⁻¹ᵁ U) :
    letI := A.sectionRingAlgebra U
    ((relativeProj A).chart U hU ≫ (relativeProj A).toBase).appLE U
        (Proj.basicOpen (A.grading U) f) h =
      CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom (A.grading U) (Submonoid.powers f)).comp
          (GradedRing.toGradeZero (A.grading U) (A.strHom_mem U))) ≫
        Proj.awayToSection (A.grading U) f := by
  let _ := A.sectionRingAlgebra U
  rw [A.toGradeZero_eq U]
  have hdef : projInclusionToOpen A U hU =
      Proj.toSpecZero (A.grading U) ≫
        Spec.map (CommRingCat.ofHom
          ((GradedRing.projZeroRingHom' (A.grading U)).comp (A.strHom U))) ≫
        hU.isoSpec.inv := rfl
  have hV := Proj.isAffineOpen_basicOpen (A.grading U) f hf hd
  have ht : (Proj.basicOpen (A.grading U) f).ι ≫ Proj.toSpecZero (A.grading U) =
      Proj.basicOpenToSpec (A.grading U) f ≫
        Spec.map (CommRingCat.ofHom
          (HomogeneousLocalization.fromZeroRingHom (A.grading U) (Submonoid.powers f))) := by
    rw [← Proj.awayι_toSpecZero (A.grading U) f hf hd]
    simp [Proj.awayι, ← Proj.basicOpenIsoSpec_hom (A.grading U) f hf hd]
  apply Spec.map_injective
  apply (cancel_mono hU.fromSpec).mp
  apply (cancel_epi hV.isoSpec.hom).mp
  rw [← Category.assoc, hV.isoSpec_hom, Scheme.Opens.toSpecΓ_SpecMap_appLE, Category.assoc,
    ← hU.isoSpec_hom, hU.isoSpec_hom_fromSpec, Scheme.Hom.resLE_comp_ι,
    ((relativeProj A).chart_isPullback U hU).w, hdef]
  simp only [Spec.map_comp, CommRingCat.ofHom_comp, Category.assoc,
    IsAffineOpen.isoSpec_inv_ι]
  rw [reassoc_of% ht]
  simp only [Proj.basicOpenToSpec, Category.assoc]

end DCAG.AlgebraicGeometry.RelativeProjFlat

end
