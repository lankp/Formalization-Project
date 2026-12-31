/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjDegreeOne/Tautological.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.SheavesOfModules.ProjTwistMono.Trivialized
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import SchemeTheory.ConstructionsOfSchemes.SymmetricSituation.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleSplitting.TautologicalMap
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjDegreeOne.Epi
public import Preliminaries.SheavesOfModules.SymmetricSituation.DegreeOnePiece
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.GeneratedInDegreeOne

/-!
# The tautological quotient on a projective bundle is an epimorphism

Let `ℰ` be a quasi-coherent sheaf on a scheme `X` and `π : ℙ(ℰ) ⟶ X` its projective bundle. The
symmetric algebra is generated in degree one, hence `π^*ℰ ⟶ 𝒪(1)` is an epimorphism.

## Main results

* `DCAG.ProjectiveBundleSplitting.epi_tautologicalMap`: the map `π^*ℰ ⟶ 𝒪(1)` is an epimorphism.

## References

* [Stacks Project, Tag 0AYP](https://stacks.math.columbia.edu/tag/0AYP)
* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjTwists
open DCAG.SymGraded

namespace DCAG.ProjectiveBundleSplitting

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

variable {X : Scheme.{u}} (E : X.Modules) (hqc : IsQuasicoherentPieces E)

/-- The map `π^* Sym¹ ℰ ⟶ 𝒪(1)` on `ℙ(ℰ)` is an epimorphism. -/
theorem epi_tautologicalTwistMap_one [E.IsQuasicoherent] :
    Epi (tautologicalTwistMap E hqc 1) :=
  DCAG.AlgebraicGeometry.RelativeProjDegreeOne.epi_psiTranspose
    (projectiveBundleTwistData E hqc)
    (isGeneratedInDegreeOne_schemeSheafGradedAlgebra E)

/-- The map `π^*ℰ ⟶ 𝒪(1)` on `ℙ(ℰ)` is an epimorphism. -/
theorem epi_tautologicalMap [E.IsQuasicoherent] :
    Epi (tautologicalMap E hqc) := by
  have : IsIso ((Scheme.Modules.pullback
      (relativeProj (schemeSheafGradedAlgebra E hqc)).toBase).map
        (Scheme.Modules.symmetricAlgebraGen X E)) :=
    ((Scheme.Modules.pullback (relativeProj (schemeSheafGradedAlgebra E hqc)).toBase).mapIso
      (Scheme.Modules.symmetricAlgebraGenIso X E)).isIso_hom
  have hepi : @Epi _ _ _ (tautologicalTwist E hqc) (tautologicalTwistMap E hqc 1) :=
    epi_tautologicalTwistMap_one E hqc
  exact @epi_comp _ _ _ _ _ _ inferInstance _ hepi

end DCAG.ProjectiveBundleSplitting

end
