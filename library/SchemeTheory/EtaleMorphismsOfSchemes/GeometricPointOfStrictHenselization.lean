/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/FShriekGeometricStalkPBCSets.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselizationConeBase
import all Mathlib.AlgebraicGeometry.Sites.Etale
import all Mathlib.AlgebraicGeometry.Sites.Small
import all Mathlib.CategoryTheory.Limits.HasLimits
import all Mathlib.CategoryTheory.Limits.MorphismProperty
import all Mathlib.CategoryTheory.MorphismProperty.Basic
import all Mathlib.CategoryTheory.MorphismProperty.Comma
import all Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
import all Mathlib.CategoryTheory.Sites.ConcreteSheafification

/-!
# The geometric point of the strict henselization

## Main results

* `AlgebraicGeometry.geometricPointToStrictHenselization_comp_strictHenselizationAffineCone_π_app`:
  the canonical geometric point of the strict henselization maps to the given lift in each affine
  étale neighbourhood.

## References

* [Stacks Project, Tag 095T](https://stacks.math.columbia.edu/tag/095T)
* [Stacks Project, Tag 0F76](https://stacks.math.columbia.edu/tag/0F76)
* [Stacks Project, Tag 03Q9](https://stacks.math.columbia.edu/tag/03Q9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u v

namespace AlgebraicGeometry

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (s : GeometricPoint S)

/-- The canonical geometric point of the strict henselization maps to the given lift in each affine
étale neighbourhood. -/
theorem geometricPointToStrictHenselization_comp_strictHenselizationAffineCone_π_app
    (a : EtaleNeighborhoodAffineIndex B S hS s) :
    geometricPointToStrictHenselization B S hS s ≫
        (strictHenselizationAffineCone B S hS s).π.app a =
      ((etaleNeighborhoodAffineInclusion B S hS s).obj a).2.1 := by
  refine ext_of_isAffine ((Scheme.Hom.comp_appTop _ _).trans ?_)
  rw [← cancel_mono (Scheme.ΓSpecIso (CommRingCat.of s.residueField)).hom,
    Category.assoc, geometricPointToStrictHenselization, Scheme.ΓSpecIso_naturality]
  ext b
  have h1 := strictHenselizationCone_π_appTop_affine B S hS s a b
  have h2 := congrArg (fun φ ↦ φ b) (structureSheafStalkToGeometricField_ι B S hS s
    (op ((etaleNeighborhoodAffineInclusion B S hS s).obj a)))
  exact (congrArg (structureSheafStalkToGeometricField B S hS s) h1).trans h2

end AlgebraicGeometry
