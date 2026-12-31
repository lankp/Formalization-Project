/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/ModuleGlueing/Invertible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.ConstructionsOfSchemes.Descent
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Local
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# A sheaf of modules glued from invertible sheaves is invertible

Invertibility is local along a cover by open immersions. Hence a sheaf of modules glued along a
cover of a scheme from invertible sheaves on the charts is invertible.

## Main results

* `DCAG.SheafOfModules.isInvertibleModule_of_restrict_openImmersions`: invertibility is local along
  a cover by open immersions.
* `DCAG.SheafOfModules.ModulesGlueData.isInvertibleModule_glued`: a sheaf glued from invertible
  charts is invertible.

## References

* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 01NV](https://stacks.math.columbia.edu/tag/01NV)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.TwistMapsInvertible (
  isInvertibleModule_of_forall_exists_isoUnit_openImmersion restrictIsoUnitOfOverIsoUnit)

universe w u

namespace DCAG.SheafOfModules

/-- Let `f i : Y i ⟶ S` be open immersions whose images cover `S`. A sheaf of modules on `S` whose
restriction along each `f i` is invertible is invertible. -/
theorem isInvertibleModule_of_restrict_openImmersions {S : Scheme.{u}} {ι : Type w}
    {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ S) [∀ i, IsOpenImmersion (f i)] (M : S.Modules)
    (hf : ⨆ i, (f i).opensRange = ⊤)
    (h : ∀ i, DCAG.Ample.IsInvertibleModule (Y i) (M.restrict (f i))) :
    DCAG.Ample.IsInvertibleModule S M := by
  refine isInvertibleModule_of_forall_exists_isoUnit_openImmersion M fun x ↦ ?_
  have hx : x ∈ ⨆ i, (f i).opensRange := hf ▸ Opens.mem_top x
  obtain ⟨i, y, hy⟩ := Opens.mem_iSup.mp hx
  have := h i
  obtain ⟨U, hU, ⟨eo⟩⟩ := DCAG.InvertibleRankOneScheme.exists_mem_isoUnit_over (Y i)
    (M.restrict (f i)) y
  refine ⟨U.toScheme, U.ι ≫ f i, inferInstance, ⟨⟨y, hU⟩, hy⟩, ⟨?_⟩⟩
  exact (Scheme.Modules.restrictFunctorComp U.ι (f i)).app M ≪≫
    restrictIsoUnitOfOverIsoUnit (M.restrict (f i)) U eo

section Scheme

variable {S : Scheme.{u}} {ι : Type u} {Y : ι → Scheme.{u}} {f : ∀ i, Y i ⟶ S}
  [∀ i, IsOpenImmersion (f i)]

/-- If the charts of glueing data cover the scheme and the sheaf on each chart is invertible, the
glued sheaf is invertible. -/
theorem ModulesGlueData.isInvertibleModule_glued (D : ModulesGlueData S f)
    (hf : ⨆ i, (f i).opensRange = ⊤)
    (h : ∀ i, DCAG.Ample.IsInvertibleModule (Y i) (D.mod i)) :
    DCAG.Ample.IsInvertibleModule S D.glued :=
  isInvertibleModule_of_restrict_openImmersions f D.glued hf fun i ↦ by
    have := h i
    exact _root_.DCAG.SheafOfModules.isInvertible_of_iso (Y i).presheaf
      (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf (Y i)) (D.chartIso i).symm

end Scheme

end DCAG.SheafOfModules

end
