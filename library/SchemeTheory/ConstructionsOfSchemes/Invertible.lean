/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/ModuleGlueing/Invertible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Descent
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Local
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence

/-!
# A sheaf of modules glued from invertible charts is invertible

Stacks 00AM glues a family of sheaves of modules on the charts `f i : Y i ⟶ S` of a cover of a
scheme by open immersions into a single sheaf of modules on `S`, and records the comparison with
the charts as the isomorphisms `DCAG.SheafOfModules.ModulesGlueData.chartIso`. Invertibility of
the result is not part of that statement, and this file supplies it: a glued sheaf of modules is
invertible as soon as each chart's sheaf is, provided the charts cover. It is the companion of
`DCAG.SheafOfModules.ModulesGlueData.isQuasicoherent_glued`.

Invertibility is local by `isInvertibleModule_of_forall_exists_isoUnit_openImmersion` (in
`DCAG.AlgebraicGeometry.TwistMapsInvertible`), which asks for a trivialization of the module
along an open immersion through a neighbourhood of each point. A trivialization of the restriction
to the `i`-th chart is one over an open `U` of `Y i`
(`DCAG.InvertibleRankOneScheme.exists_mem_isoUnit_over`), and `U.ι ≫ f i` is again an open
immersion, so no cover has to be refined and no open of `S` has to be named.

## Main results

* `DCAG.SheafOfModules.isInvertibleModule_of_restrict_openImmersions`: **invertibility is local
  along a cover by open immersions.**
* `DCAG.SheafOfModules.ModulesGlueData.isInvertibleModule_glued`: **a sheaf of modules glued
  from invertible charts is invertible.**
* `DCAG.SheafOfModules.ModulesDirectedGlueData.isInvertibleModule_glued`: the same for a locally
  directed glueing datum.

## Implementation notes

The transport of invertibility across the chart comparison is
`DCAG.SheafOfModules.isInvertible_of_iso`; `DCAG.Ample.IsInvertibleModule` is an `abbrev` for
`DCAG.SheafOfModules.IsInvertible` with the sheaf condition supplied, so that transport applies
with no bridge.

The covering hypothesis cannot be dropped: a glueing datum records nothing about the sections of
the glued sheaf over an open meeting no chart.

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

/-- **Invertibility is local along a cover by open immersions.** If the open ranges of a family of
open immersions `f i : Y i ⟶ S` cover `S` and the restriction of a sheaf of modules `M` on `S`
along each `f i` is invertible, then `M` is invertible.

A trivializing neighbourhood of a point of `S` is produced on the chart containing it and pushed
to `S` as the open immersion `U.ι ≫ f i`. -/
public theorem isInvertibleModule_of_restrict_openImmersions {S : Scheme.{u}} {ι : Type w}
    {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ S) [∀ i, IsOpenImmersion (f i)] (M : S.Modules)
    (hf : ⨆ i, (f i).opensRange = ⊤)
    (h : ∀ i, DCAG.Ample.IsInvertibleModule (Y i) (M.restrict (f i))) :
    DCAG.Ample.IsInvertibleModule S M := by
  refine isInvertibleModule_of_forall_exists_isoUnit_openImmersion M fun x => ?_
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

/-- **A sheaf of modules glued from invertible charts is invertible.** If the charts of a glueing
datum cover the scheme and the sheaf of modules on each chart is invertible, then so is the sheaf
of modules glued from the datum. -/
public theorem ModulesGlueData.isInvertibleModule_glued (D : ModulesGlueData S f)
    (hf : ⨆ i, (f i).opensRange = ⊤)
    (h : ∀ i, DCAG.Ample.IsInvertibleModule (Y i) (D.mod i)) :
    DCAG.Ample.IsInvertibleModule S D.glued :=
  isInvertibleModule_of_restrict_openImmersions f D.glued hf fun i => by
    have := h i
    exact _root_.DCAG.SheafOfModules.isInvertible_of_iso (Y i).presheaf
      (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf (Y i)) (D.chartIso i).symm

end Scheme

end DCAG.SheafOfModules

end
