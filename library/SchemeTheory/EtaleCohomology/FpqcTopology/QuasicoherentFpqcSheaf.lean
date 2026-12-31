/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/FpqcTopology/QuasicoherentFpqcSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.Descent.Topologies.AssociatedModuleOnSite
public import SchemeTheory.TopologiesOnSchemes.SiteStructureSheaf

/-!
# The fpqc sheaf of a quasi-coherent module

For a quasi-coherent `𝒪_S`-module `F`, the rule `(f : T ⟶ S) ↦ Γ(T, f^*F)` is a sheaf of modules
`Fᵃ` on the category of `S`-schemes with the fpqc topology.

## Main definitions

* `DCAG.EtaleCohomology.fpqcStructurePresheaf`: the presheaf of rings `T ↦ Γ(T, 𝒪_T)`.
* `DCAG.EtaleCohomology.fpqcAssociatedPresheafOfModules`: the presheaf of modules `Fᵃ`.

## Main results

* `DCAG.EtaleCohomology.isSheaf_fpqcAssociatedPresheafOfModules`: `Fᵃ` is an fpqc sheaf.

## References

* [Stacks Project, Tag 03OG](https://stacks.math.columbia.edu/tag/03OG)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace DCAG.EtaleCohomology

variable (S : Scheme.{u}) (F : S.Modules)

/-- The presheaf of rings `T ↦ Γ(T, 𝒪_T)` on the category of `S`-schemes. -/
abbrev fpqcStructurePresheaf : (Over S)ᵒᵖ ⥤ RingCat.{u} :=
  DCAG.Sites.structurePresheaf S (𝟭 (Over S))

variable [F.IsQuasicoherent]

/-- The presheaf of modules `Fᵃ : (f : T ⟶ S) ↦ Γ(T, f^*F)` of a quasi-coherent `𝒪_S`-module `F`. -/
@[stacks 03OG "F^a is an O-module"]
noncomputable def fpqcAssociatedPresheafOfModules :
    PresheafOfModules.{u} (fpqcStructurePresheaf S) :=
  DCAG.Sites.associatedModulePresheaf S F (𝟭 (Over S))

omit [F.IsQuasicoherent] in
/-- The presheaf of abelian groups of `Fᵃ` is `quasiCoherentPresheafFunctor S F`. -/
@[simp]
theorem fpqcAssociatedPresheafOfModules_presheaf :
    (fpqcAssociatedPresheafOfModules S F).presheaf = quasiCoherentPresheafFunctor S F := rfl

/-- For a quasi-coherent `𝒪_S`-module `F`, the presheaf `Fᵃ : (f : T ⟶ S) ↦ Γ(T, f^*F)` is an fpqc
sheaf. -/
@[stacks 03OG "the sheaf condition for the fpqc topology"]
theorem isSheaf_fpqcAssociatedPresheafOfModules :
    Presheaf.IsSheaf (Scheme.fpqcTopology.{u}.over S)
      (fpqcAssociatedPresheafOfModules S F).presheaf :=
  quasiCoherentPresheaf_isSheaf_fpqc S F

end DCAG.EtaleCohomology
