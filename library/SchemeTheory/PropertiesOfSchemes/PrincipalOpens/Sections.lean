/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/PrincipalOpens/Sections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization

/-!
# Sections over a principal open

Let `U` be a quasi-compact and quasi-separated open of a scheme and `f ∈ Γ(X, U)`.  The sections of
a quasi-coherent module over `X.basicOpen f` are the localization at `f` of those over `U`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.restrictionLinearMap`: restriction of sections as a linear map

## Main results

* `AlgebraicGeometry.isLocalizedModule_restriction_basicOpen_of_qcqs`; Mathlib has the structure
  sheaf, `AlgebraicGeometry.isLocalization_basicOpen_of_qcqs`.

## References

* [Stacks Project, Tag 01P7](https://stacks.math.columbia.edu/tag/01P7)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

namespace Scheme.Modules

/-- Restriction of the sections of a module from `V` to `U`, as a `Γ(X, V)`-linear map. -/
noncomputable def restrictionLinearMap {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens}
    (i : U ⟶ V) :
    letI : Module Γ(X, V) Γ(M, U) := Module.compHom Γ(M, U) (X.presheaf.map i.op).hom
    Γ(M, V) →ₗ[Γ(X, V)] Γ(M, U) := by
  letI : Module Γ(X, V) Γ(M, U) := Module.compHom Γ(M, U) (X.presheaf.map i.op).hom
  exact
    { toFun := (M.presheaf.map i.op).hom
      map_add' := map_add _
      map_smul' := M.map_smul i }

end Scheme.Modules

/-- Over a quasi-compact and quasi-separated open, restriction of the sections of a quasi-coherent
module to the principal open of `f` is localization at `f`. -/
@[stacks 01P7 "quasi-coherent modules", ega "III 1.4.5" "H⁰, L = 𝒪_X, qcqs"]
theorem isLocalizedModule_restriction_basicOpen_of_qcqs {X : Scheme.{u}} (M : X.Modules)
    [M.IsQuasicoherent] {U : X.Opens} (hU : IsCompact U.1) (hU' : IsQuasiSeparated U.1)
    (f : Γ(X, U)) :
    letI : Module Γ(X, U) Γ(M, X.basicOpen f) :=
      Module.compHom Γ(M, X.basicOpen f)
        (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
    IsLocalizedModule.Away f
      (Scheme.Modules.restrictionLinearMap M (homOfLE (X.basicOpen_le f))) := by
  let : Module Γ(X, U) Γ(M, X.basicOpen f) :=
    Module.compHom Γ(M, X.basicOpen f)
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
  have : IsScalarTower Γ(X, U) Γ(X, X.basicOpen f) Γ(M, X.basicOpen f) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
  change IsLocalizedModule (Submonoid.powers f) (Scheme.Modules.restrictBasicOpenₗ M f)
  exact Scheme.Modules.isLocalizedModule_basicOpen_of_isCompact M hU hU' f

add_to_stacks 01P7 "the structure sheaf, for a quasi-compact quasi-separated open"
  AlgebraicGeometry.isLocalization_basicOpen_of_qcqs
add_to_ega "I 1.4.1" "special case" AlgebraicGeometry.isLocalization_basicOpen_of_qcqs
add_to_ega "I 9.3.2" "Case L = O" AlgebraicGeometry.isLocalization_basicOpen_of_qcqs
add_to_ega "I 9.3.3" "special case" AlgebraicGeometry.isLocalization_basicOpen_of_qcqs
add_to_ega "III 1.2.2" "special case" AlgebraicGeometry.isLocalization_basicOpen_of_qcqs
add_to_ega "III 1.4.13" "q = 0 and F = O_X" AlgebraicGeometry.isLocalization_basicOpen_of_qcqs
add_to_ega "III 1.4.6" "degree zero, F = O_X" AlgebraicGeometry.isLocalization_basicOpen_of_qcqs
add_to_ega "III 2.1.2" "special case" AlgebraicGeometry.isLocalization_basicOpen_of_qcqs

end AlgebraicGeometry
