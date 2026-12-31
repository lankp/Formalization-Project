/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/ModuleGlueChartHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.ModuleGlueChartAdjunct
public import SchemeTheory.Descent.ModuleGlueChartIso

/-!
# The transitions of a glued module as morphisms of sheaves

Let a module on `S` be glued from modules on the members of a family of open immersions along
isomorphisms `β i j` over the pairwise overlaps.  The morphisms from the glued module to the
pushforwards of the given modules are related by `β i j` over every open contained in the overlap of
two images.

## Main results

* `…ModulesGlueData.ofChartIso_restrictFunctor_map_chartAdjunct`: the relation as an equality of
  morphisms of sheaves of modules.

## References

* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

open AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

variable {S : Scheme.{u}} {ι : Type u} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ S)
  [∀ i, IsOpenImmersion (f i)] (mod : ∀ i, (Y i).Modules)

namespace ModulesGlueData

variable (β : ∀ i j : ι,
    chartModule f mod i (inf_le_left : chartOverlap f i j ≤ (f i).opensRange) ≅
      chartModule f mod j (inf_le_right : chartOverlap f i j ≤ (f j).opensRange))
  (hcoc : ∀ i j k : ι,
    chartModuleRestrict f mod (chartTripleOverlap_le_fst f i j k) (β i j).hom ≫
        chartModuleRestrict f mod (chartTripleOverlap_le_snd f i j k) (β j k).hom =
      chartModuleRestrict f mod (chartTripleOverlap_le_out f i j k) (β i k).hom)

/-- Over an open `V' ≤ V` of the overlap of two images, the isomorphism given by `β i j` carries
the image of a section of the glued module under the `i`-th `chartAdjunct` to its image under the
`j`-th. -/
theorem ofChartIso_restrictLocal_chartAdjunct_apply (i j : ι) {V V' : S.Opens}
    (hV : V ≤ chartOverlap f i j) (hV' : V' ≤ V)
    (s : ToType ((ofChartIso f mod β hcoc).glued.val.obj (op V'))) :
    localAppFun (restrictLocal (ofChartIsoHom f mod i j (β i j)).hom hV) V' hV'
        (((ofChartIso f mod β hcoc).chartAdjunct i).app V' s) =
      ((ofChartIso f mod β hcoc).chartAdjunct j).app V' s :=
  (localAppFun_restrictLocal_le (ofChartIsoHom f mod i j (β i j)).hom hV hV' _).symm.trans
    ((ofChartIso f mod β hcoc).trans_chartAdjunct i j
      ((hV'.trans hV).trans inf_le_left) ((hV'.trans hV).trans inf_le_right) s)

/-- Over an open `V` of the overlap of two images, the restriction of the `i`-th `chartAdjunct`
followed by the isomorphism given by `β i j` is the restriction of the `j`-th `chartAdjunct`. -/
theorem ofChartIso_restrictFunctor_map_chartAdjunct (i j : ι) {V : S.Opens}
    (hV : V ≤ chartOverlap f i j) :
    (Scheme.Modules.restrictFunctor V.ι).map ((ofChartIso f mod β hcoc).chartAdjunct i) ≫
        restrictLocal (ofChartIsoHom f mod i j (β i j)).hom hV =
      (Scheme.Modules.restrictFunctor V.ι).map ((ofChartIso f mod β hcoc).chartAdjunct j) :=
  restrictFunctor_map_comp_eq _ _ _ fun _V' hV' ↦
    app_comp_localApp hV' _ _ _
      (ofChartIso_restrictLocal_chartAdjunct_apply f mod β hcoc i j hV hV')

end ModulesGlueData

end DCAG.SheafOfModules

end
