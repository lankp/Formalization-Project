/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjInclusionDegreeSection/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjInclusionDegreeSection.Unit
public import SchemeTheory.ConstructionsOfSchemes.ProjInclusionTwist.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistTheta.DegreeSection

/-!
# The comparison of twists for nested affine opens on homogeneous sections

Let `A` be a graded algebra of sections over a scheme `S` and `U ⊆ V` affine opens. The comparison
map from the pullback of `𝒪(k)` on `Proj A(V)` to `𝒪(k)` on `Proj A(U)` carries the pullback of the
global section of a homogeneous element `c` of degree `k` to the global section of the restriction
of `c`.

## Main results

* `projInclusionTwistMap_degreeSection`: the comparison map carries the pulled back global section
  of `c` to the global section of its restriction.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.ProjTwistCompare DCAG.AlgebraicGeometry.ProjTwistSections
open DCAG.AlgebraicGeometry.ProjTwistTheta
open DCAG.AlgebraicGeometry.RelativeProj DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.PullbackUnit

namespace DCAG.AlgebraicGeometry.ProjInclusionDegreeSection

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj

universe u

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (U V : S.Opens) (h : U ≤ V)
  (hU : IsAffineOpen U) (hV : IsAffineOpen V) (k : ℕ)

/-- The comparison map carries the pulled back global section of `c` to the global section of its
restriction. -/
theorem projInclusionTwistMap_degreeSection (c : (A.grading V) k) :
    (ProjInclusionTwist.projInclusionTwistMap A U V h hU hV (k : ℤ)).val.app (op ⊤)
        (pullbackSection (projInclusionMap A U V h hU hV)
          (twistingSheaf (A.grading V) (k : ℤ)) (degreeSection (A.grading V) k c)) =
      degreeSection (A.grading U) k ⟨A.res h c, (A.res h).map_mem c.2⟩ := by
  rw [ProjInclusionTwist.projInclusionTwistMap_eq_split]
  exact pullback_map_comp_pullbackSection (projInclusionTopSection A U V h hU hV) _ _
    (projInclusionMap_eq_comp A U V h hU hV) (projInclusionTopSection_ι A U V h hU hV) _
    (twistMap_degreeSection (A.grading V) (A.grading U) (A.res h) k c)

end DCAG.AlgebraicGeometry.ProjInclusionDegreeSection

end
