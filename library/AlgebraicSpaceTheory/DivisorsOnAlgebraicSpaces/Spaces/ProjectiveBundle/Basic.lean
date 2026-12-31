/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProjectiveBundle/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjPoint.ShrinkComparison
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjPoint.Space
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjQuadruplesBaseChangeProj
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AlgebraSheafRingSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ProjectiveBundle.SymmetricAlgebraQuasicoherent
public import Preliminaries.ModulesOnSites.Sheaf.SheafifiedDirectSum
public import SchemeTheory.EtaleMorphismsOfSchemes.RelativeProjSeparated
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison
public import SchemeTheory.TopologiesOnSchemes.SmallEtaleAbelian

/-!
# The projective bundle of a module on an algebraic space

The projective bundle of a quasi-coherent module `ℰ` on `X` is the relative Proj of the symmetric
algebra of `ℰ`.  The pieces of the symmetric algebra must have fewer sections than the cutoff of the
site, so that the relative Proj lies in the site.

## Main definitions

* `AlgebraicGeometry.Space.SymmetricAlgebraBounded`: the condition on the size of the symmetric
  algebra.
* `AlgebraicGeometry.Space.projectiveBundleSituation`: the relative Proj situation of the symmetric
  algebra.
* `AlgebraicGeometry.Space.relativeProjSymmetricAlgebra`: the projective bundle.
* `AlgebraicGeometry.Space.projectiveBundleπ`: its structure morphism.

## References

* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
* [Stacks Project, Tag 084C](https://stacks.math.columbia.edu/tag/084C)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The pieces of the symmetric algebra of `ℰ` have fewer sections than the cutoff of the site. -/
def SymmetricAlgebraBounded (X : AlgebraicSpaces B S hS)
    (E : SheafOfModules.{u} (structureRingSheaf B S hS X)) : Prop :=
  ∀ (n : ℤ) (U : (SmallEtale B S hS X.1)ᵒᵖ),
    HasCardinalLT ↥(((symmetricAlgebra B S hS X E).piece n).val.obj U) B.cutoff

/-- The relative Proj situation of the symmetric algebra of `ℰ`. -/
def projectiveBundleSituation (X : AlgebraicSpaces B S hS)
    (E : SheafOfModules.{u} (structureRingSheaf B S hS X)) (hE : E.IsQuasicoherentOnSite)
    (hb : SymmetricAlgebraBounded X E) : RelativeProjSituation.{u, u} where
  site := B
  base := S
  containsBase := hS
  space := X
  algebra := symmetricAlgebra B S hS X E
  mul_comm := symmetricAlgebra_mul_comm B S hS X E
  negative_isZero := isZero_symmetricAlgebra_piece_of_neg B S hS X E
  isQuasicoherent :=
    isQuasicoherentOnSite_symmetricAlgebra_piece_of_isQuasicoherentOnSite B S hS X E hE
  sections_hasCardinalLT := hb

/-- The projective bundle of a quasi-coherent module `ℰ` on `X`: the relative Proj of its symmetric
algebra. -/
abbrev relativeProjSymmetricAlgebra (X : AlgebraicSpaces B S hS)
    (E : SheafOfModules.{u} (structureRingSheaf B S hS X)) (hE : E.IsQuasicoherentOnSite)
    (hb : SymmetricAlgebraBounded X E) : AlgebraicSpaces B S hS :=
  (projectiveBundleSituation X E hE hb).Proj

/-- The structure morphism of the projective bundle. -/
abbrev projectiveBundleπ (X : AlgebraicSpaces B S hS)
    (E : SheafOfModules.{u} (structureRingSheaf B S hS X)) (hE : E.IsQuasicoherentOnSite)
    (hb : SymmetricAlgebraBounded X E) : relativeProjSymmetricAlgebra X E hE hb ⟶ X :=
  (projectiveBundleSituation X E hE hb).π

end AlgebraicGeometry.Space

end
