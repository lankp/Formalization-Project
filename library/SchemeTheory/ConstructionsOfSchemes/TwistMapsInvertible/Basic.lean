/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistMapsInvertible/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Absolute

/-!
# The twists on a relative `Proj` are invertible

Let `S` be a scheme and `A` a quasi-coherent, commutative graded `𝒪_S`-algebra in nonnegative
degrees. If over every affine open `U` of `S` the graded ring `Γ(U, A)` is generated in degree one
over its part of degree zero, then every twist `𝒪(n)` on the relative homogeneous spectrum of `A` is
invertible ([Stacks, Tag 01O4]).

## Main results

* `DCAG.AlgebraicGeometry.TwistMapsInvertible.isInvertibleModule_piece`: Let the graded section ring
  of `A` over every affine open of the base be generated in degree one over its part of degree zero.
* `DCAG.AlgebraicGeometry.TwistMapsInvertible.twistData_isInvertible`: The twists on the relative
  homogeneous spectrum of a quasi-coherent graded algebra that is generated in degree one over its
  part of degree zero are invertible sheaves of modules ([Stacks, Tag 01O4]).
* `DCAG.AlgebraicGeometry.TwistMapsInvertible.relativeProjTwists_isInvertible`: Every twist on the
  relative homogeneous spectrum of a quasi-coherent graded algebra is invertible if the algebra is
  generated in degree one over its part of degree zero ([Stacks, Tag 01O4]).

## References

* [Stacks Project, Lemma 27.15.6 (Tag 01O4)](https://stacks.math.columbia.edu/tag/01O4)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01MW](https://stacks.math.columbia.edu/tag/01MW)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj

namespace DCAG.AlgebraicGeometry.TwistMapsInvertible

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

variable {S : Scheme.{u}} {A : SheafGradedAlgebra S}

/-- Let the graded section ring of `A` over every affine open of the base be generated in degree one
over its part of degree zero. Every homogeneous part of a graded algebra on the relative homogeneous
spectrum of `A` whose restrictions to the affine charts are identified with the twists there
(`ChartData`) is an invertible module. -/
theorem isInvertibleModule_piece
    {algebra : RelativeProjTwists.SchemeGradedAlgebra (relativeProj A).scheme}
    (D : RelativeProjTwists.ChartData A algebra)
    (hgen : ∀ U : S.Opens, IsAffineOpen U →
      Algebra.adjoin (A.grading U 0) ((A.grading U 1 : Set (A.sectionRing U))) = ⊤)
    (n : ℤ) :
    DCAG.Ample.IsInvertibleModule (relativeProj A).scheme (algebra.piece n) := by
  refine isInvertibleModule_of_forall_exists_isoUnit_openImmersion (algebra.piece n) fun x ↦ ?_
  obtain ⟨U, hxU⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((RelativeProjTwistGlue.iSup_toBase_preimage_eq_top (relativeProj A)).ge
      (TopologicalSpace.Opens.mem_top x))
  have := D.chart_isOpenImmersion U.1 U.2
  have hrange : x ∈ ((relativeProj A).chart U.1 U.2).opensRange := by
    rw [← Scheme.Hom.image_top_eq_opensRange, D.chart_range U.1 U.2]
    exact hxU
  obtain ⟨y, hy⟩ := hrange
  obtain ⟨V, hyV, ⟨eV⟩⟩ := exists_mem_restrict_isoUnit_twistingSheaf_of_adjoin
    (A.grading U.1) (hgen U.1 U.2) n y
  refine ⟨V.toScheme, V.ι ≫ (relativeProj A).chart U.1 U.2, inferInstance,
    ⟨⟨y, hyV⟩, hy⟩, ⟨?_⟩⟩
  exact (Scheme.Modules.restrictFunctorComp V.ι ((relativeProj A).chart U.1 U.2)).app
      (algebra.piece n) ≪≫
    (Scheme.Modules.restrictFunctor V.ι).mapIso (D.chartIso U.1 U.2 n) ≪≫ eV

/-- The twists on the relative homogeneous spectrum of a quasi-coherent graded algebra that is
generated in degree one over its part of degree zero are invertible sheaves of modules ([Stacks, Tag
01O4]). -/
theorem twistData_isInvertible (D : RelativeProjTwists.TwistData A)
    (hgen : ∀ U : S.Opens, IsAffineOpen U →
      Algebra.adjoin (A.grading U 0) ((A.grading U 1 : Set (A.sectionRing U))) = ⊤)
    (n : ℤ) :
    DCAG.SheafOfModules.IsInvertible (relativeProj A).scheme.presheaf
      (relativeProj A).scheme.ringCatSheaf.2 (D.algebra.piece n) :=
  isInvertibleModule_piece D.chartData hgen n

/-- Every twist on the relative homogeneous spectrum of a quasi-coherent graded algebra is
invertible if the algebra is generated in degree one over its part of degree zero ([Stacks, Tag
01O4]). -/
instance relativeProjTwists_isInvertible (D : RelativeProjTwists.TwistData A)
    [hgen : Fact (∀ U : S.Opens, IsAffineOpen U →
      Algebra.adjoin (A.grading U 0) ((A.grading U 1 : Set (A.sectionRing U))) = ⊤)]
    (n : ℤ) :
    DCAG.SheafOfModules.IsInvertible (relativeProj A).scheme.presheaf
      (relativeProj A).scheme.ringCatSheaf.2 (D.algebra.piece n) :=
  twistData_isInvertible D hgen.out n

end DCAG.AlgebraicGeometry.TwistMapsInvertible
