/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjKoszulOverBase/Acyclic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveSpace.ExampleGenerator.Koszul
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Pushforward
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.ModulesOnSites.Sheaf.FlatRetract
public import Preliminaries.SheavesOfModules.Blowup.TwistFlatness
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
public import Preliminaries.SheavesOfModules.TensorExactness
public import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Ideals
public import SchemeTheory.CohomologyOfSchemes.ProjKoszulComplex.LocallyFree
public import SchemeTheory.ConstructionsOfSchemes.ProjInvertibleLocus.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjInvertibleLocus.Locality
public import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Inverse images of the Koszul complex on projective space

The Koszul complex of the coordinates on `ℙⁿ_A` is a bounded exact complex of flat modules.  So its
inverse image along every morphism `X ⟶ ℙⁿ_A` is exact.

## Main results

* `kFlat_koszulComplex`: the Koszul complex is K-flat.
* `acyclic_pullback_koszulComplex`: the exactness of the inverse image.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 06YQ, 06YW, 0BQS
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj

universe u

namespace DCAG.AlgebraicGeometry.ProjKoszulOverBase

open DCAG.AlgebraicGeometry.ProjKoszulComplex
open DCAG.AlgebraicGeometry.ProjPolyChart
open DCAG.AlgebraicGeometry.ProjInvertibleLocus
  (isInvertible_twistingSheaf_of_adjoin_degree_one)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

variable (A : Type u) [CommRing A] (n : ℕ)

/-- The module `𝒪(d)` on `ℙⁿ_A` is flat. -/
theorem isFlat_twistingSheaf (d : ℤ) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u}
      (O := ProjectiveSpectrum.Proj.structureSheaf (polyGrading A n))
      (twistingSheaf (polyGrading A n) d) := by
  refine DCAG.SheafOfModules.isFlat_of_isInvertible
    (X := DCAG.SchemeCohomology.ringedSpace (AlgebraicGeometry.Proj (polyGrading A n))) _ ?_
  refine isInvertible_twistingSheaf_of_adjoin_degree_one (polyGrading A n) ?_ d
  refine Eq.trans (congrArg (Algebra.adjoin (polyGrading A n 0)) ?_)
    (adjoin_degree_one_polyGrading A n)
  ext p
  simp

/-- The terms of the Koszul complex on `ℙⁿ_A` are flat. -/
theorem isFlat_koszulTerm (a j : ℤ) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u}
      (O := ProjectiveSpectrum.Proj.structureSheaf (polyGrading A n))
      (koszulTerm A n a j) :=
  DCAG.SheafOfModules.FlatRetract.isFlat_of_iso
    (ProjectiveSpectrum.Proj.structureSheaf (polyGrading A n))
    (Sigma.whiskerEquiv (Equiv.ulift (α := koszulIndex (n + 1) j))
        (fun _ ↦ Iso.refl (twistingSheaf (polyGrading A n) (a + j))) ≪≫
      (biproduct.isoCoproduct (koszulFamily A n a j)).symm)
    (DCAG.SheafOfModules.FlatColimits.isFlat_coproduct_finite
      (ProjectiveSpectrum.Proj.structureSheaf (polyGrading A n))
      (fun _ : ULift.{u} (koszulIndex (n + 1) j) ↦ twistingSheaf (polyGrading A n) (a + j))
      fun _ ↦ isFlat_twistingSheaf A n (a + j))

/-- The Koszul complex on `ℙⁿ_A` is K-flat. -/
theorem kFlat_koszulComplex (a : ℤ) :
    DCAG.SheafOfModules.IsKFlat (ProjectiveSpectrum.Proj.structureSheaf (polyGrading A n))
      (koszulComplex A n a) :=
  DCAG.SheafOfModules.kFlat_of_boundedAbove_of_flat
    (R := ProjectiveSpectrum.Proj.structureSheaf (polyGrading A n)) (koszulComplex A n a)
    ⟨(n : ℤ) + 1, DCAG.AlgebraicGeometry.ExampleGenerator.isStrictlyLE_koszulComplex A n a⟩
    fun j ↦ isFlat_koszulTerm A n a j

/-- The inverse image of the Koszul complex along a morphism `X ⟶ ℙⁿ_A` is exact. -/
theorem acyclic_pullback_koszulComplex {X : Scheme.{u}}
    (g : X ⟶ AlgebraicGeometry.Proj (polyGrading A n)) (a : ℤ) :
    (((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (koszulComplex A n a)).Acyclic :=
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.acyclic_pullback_of_kFlat_of_acyclic
    (DCAG.SchemeCohomology.hom g) (koszulComplex A n a) (kFlat_koszulComplex A n a)
    (acyclic_koszulComplex A n a)

end DCAG.AlgebraicGeometry.ProjKoszulOverBase
