/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/ModuleGlueing/Quasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Descent
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentLocal

/-!
# A sheaf of modules glued from quasi-coherent sheaves is quasi-coherent

Quasi-coherence is local along a cover by open immersions. Hence a sheaf of modules glued along a
cover of a scheme from quasi-coherent sheaves on the charts is quasi-coherent.

## Main results

* `DCAG.SheafOfModules.isQuasicoherent_of_restrict_openImmersions`: quasi-coherence is local along a
  cover by open immersions.
* `DCAG.SheafOfModules.ModulesGlueData.isQuasicoherent_glued`,
  `DCAG.SheafOfModules.ModulesDirectedGlueData.isQuasicoherent_glued`: the sheaves glued from
  quasi-coherent charts are quasi-coherent.

## References

* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)
* [Stacks Project, Tag 01BE](https://stacks.math.columbia.edu/tag/01BE)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

universe w u

namespace DCAG.SheafOfModules

/-- Let `f i : Y i ⟶ S` be open immersions whose images cover `S`. A sheaf of modules on `S` whose
restriction along each `f i` is quasi-coherent is quasi-coherent. -/
theorem isQuasicoherent_of_restrict_openImmersions {S : Scheme.{u}} {ι : Type w}
    {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ S) [∀ i, IsOpenImmersion (f i)] (M : S.Modules)
    (hf : ⨆ i, (f i).opensRange = ⊤)
    (h : ∀ i, (M.restrict (f i)).IsQuasicoherent) : M.IsQuasicoherent := by
  refine DCAG.Modules.isQuasicoherent_of_restrict M (fun i ↦ (f i).opensRange) hf fun i ↦ ?_
  have := h i
  have e : (M.restrict (f i)).restrict (f i).isoOpensRange.inv ≅
      M.restrict ((f i).opensRange).ι :=
    ((Scheme.Modules.restrictFunctorComp (f i).isoOpensRange.inv (f i)).app M).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr (Scheme.Hom.isoOpensRange_inv_comp (f i))).app M
  exact (_root_.SheafOfModules.isQuasicoherent
    ((f i).opensRange : Scheme.{u}).ringCatSheaf).prop_of_iso e inferInstance

section Scheme

variable {S : Scheme.{u}} {ι : Type u} {Y : ι → Scheme.{u}} {f : ∀ i, Y i ⟶ S}
  [∀ i, IsOpenImmersion (f i)]

/-- If the charts of glueing data cover the scheme and the sheaf on each chart is quasi-coherent,
the glued sheaf is quasi-coherent. -/
theorem ModulesGlueData.isQuasicoherent_glued (D : ModulesGlueData S f)
    (hf : ⨆ i, (f i).opensRange = ⊤) (h : ∀ i, (D.mod i).IsQuasicoherent) :
    D.glued.IsQuasicoherent :=
  isQuasicoherent_of_restrict_openImmersions f D.glued hf fun i ↦
    (_root_.SheafOfModules.isQuasicoherent (Y i).ringCatSheaf).prop_of_iso
      (D.chartIso i).symm (h i)

/-- If the charts of locally directed glueing data cover the scheme and the sheaf on each chart is
quasi-coherent, the glued sheaf is quasi-coherent. -/
theorem ModulesDirectedGlueData.isQuasicoherent_glued [Preorder ι]
    (D : ModulesDirectedGlueData S f) (hf : ⨆ i, (f i).opensRange = ⊤)
    (h : ∀ i, (D.mod i).IsQuasicoherent) : D.glued.IsQuasicoherent :=
  D.toModulesGlueData.isQuasicoherent_glued hf h

end Scheme

end DCAG.SheafOfModules

end
