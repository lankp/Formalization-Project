/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/LocalSectionRestrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.LocalSectionCanonical
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceSections.GradedNaturality

/-!
# The restriction of a local section of a projective bundle

Let `ℱ` be a quasi-coherent sheaf on a scheme `X`, `q : ℱ ⟶ ℒ` a morphism and `W ⊆ V` affine opens
over which `ℒ` is trivial. If the homomorphisms `Γ(V, Sym ℱ) ⟶ Γ(V, 𝒪)` and `Γ(W, Sym ℱ) ⟶ Γ(W, 𝒪)`
commute with restriction, then the section of `ℙ(ℱ)` over `V` restricts to the one over `W`.

## Main results

* `DCAG.RelativeProj.localChartMap_comp_projInclusionMap`: the compatibility of the morphisms to the
  charts.
* `DCAG.RelativeProj.homOfLE_comp_localSection`: the compatibility of the sections.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open DCAG.AlgebraicGeometry.ProjF1Dehomogenization
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.SymGraded

universe u

namespace DCAG.RelativeProj

variable {X : Scheme.{u}} {F L : X.Modules} [F.IsQuasicoherent] (W V : X.Opens) (q : F ⟶ L)
  (e : L.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V))
  (e' : L.over W ≅ SheafOfModules.unit (X.ringCatSheaf.over W))

/-- If the homomorphisms to the functions over `W ⊆ V` commute with restriction, then the morphisms
from `W` and `V` to the charts of `ℙ(ℱ)` are compatible with the inclusions. -/
theorem localChartMap_comp_projInclusionMap (hWV : W ≤ V)
    (hW : IsAffineOpen W) (hV : IsAffineOpen V)
    (hq : Function.Surjective (q.val.app (op V)))
    (hq' : Function.Surjective (q.val.app (op W)))
    (hres : (X.homOfLE hWV).appTop.hom.comp (localDehomogenize V q e) =
      (localDehomogenize W q e').comp
        ((schemeSheafGradedAlgebra F
          (isQuasicoherentPieces_of_isQuasicoherent F)).resRingHom hWV)) :
    X.homOfLE hWV ≫ localChartMap V q e hq =
      localChartMap W q e' hq' ≫ projInclusionMap
        (schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F))
        W V hWV hW hV := by
  let A := schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)
  have hirr : HomogeneousIdeal.irrelevant (A.grading W) ≤
      (HomogeneousIdeal.irrelevant (A.grading V)).map (A.res hWV) :=
    DCAG.AlgebraicGeometry.RelativeProjGeneral.irrelevant_le_map_res_of_le_opens
      A.toGradedAlgebra (U := ⟨W, hW⟩) (V := ⟨V, hV⟩) hWV
  have hmap : projInclusionMap A W V hWV hW hV =
      AlgebraicGeometry.Proj.map (A.res hWV) hirr :=
    DCAG.AlgebraicGeometry.RelativeProjGeneral.transition_eq_map_of_le_opens
      A.toGradedAlgebra (U := ⟨W, hW⟩) (V := ⟨V, hV⟩) hWV _
  have hcomp : (HomogeneousIdeal.irrelevant (A.grading V)).toIdeal.map
      ((X.homOfLE hWV).appTop.hom.comp (localDehomogenize V q e)) = ⊤ := by
    rw [← Ideal.map_map, map_irrelevant_localDehomogenize_eq_top V q e hq, Ideal.map_top]
  have hcomp' : (HomogeneousIdeal.irrelevant (A.grading V)).toIdeal.map
      ((localDehomogenize W q e').comp (A.resRingHom hWV)) = ⊤ := by
    rw [← hres]
    exact hcomp
  rw [localChartMap, localChartMap, hmap,
    AlgebraicGeometry.Proj.comp_fromOfGlobalSections _ (X.homOfLE hWV)
      (localDehomogenize V q e) (map_irrelevant_localDehomogenize_eq_top V q e hq) hcomp,
    AlgebraicGeometry.Proj.fromOfGlobalSections_comp_map (A.res hWV) hirr
      (localDehomogenize W q e') (map_irrelevant_localDehomogenize_eq_top W q e' hq') hcomp']
  exact AlgebraicGeometry.Proj.fromOfGlobalSections_congr hres _ _

/-- If the homomorphisms to the functions over `W ⊆ V` commute with restriction, then the section of
`ℙ(ℱ)` over `V` restricts to the section over `W`, for any isomorphism of `ℒ|_W` with the structure
sheaf. -/
theorem homOfLE_comp_localSection (hWV : W ≤ V)
    (hW : IsAffineOpen W) (hV : IsAffineOpen V)
    (hq : Function.Surjective (q.val.app (op V)))
    (hq' : Function.Surjective (q.val.app (op W)))
    (e'' : L.over W ≅ SheafOfModules.unit (X.ringCatSheaf.over W))
    (hres : (X.homOfLE hWV).appTop.hom.comp (localDehomogenize V q e) =
      (localDehomogenize W q e'').comp
        ((schemeSheafGradedAlgebra F
          (isQuasicoherentPieces_of_isQuasicoherent F)).resRingHom hWV)) :
    X.homOfLE hWV ≫ localSection V q e hV hq = localSection W q e' hW hq' :=
  calc X.homOfLE hWV ≫ localSection V q e hV hq
      = (X.homOfLE hWV ≫ localChartMap V q e hq) ≫
          (symGradedBundle F).chart V hV ≫ (bundlePresentationIso F).hom := by
        rw [localSection]; simp only [Category.assoc]
    _ = (localChartMap W q e'' hq' ≫ projInclusionMap (schemeSheafGradedAlgebra F
            (isQuasicoherentPieces_of_isQuasicoherent F)) W V hWV hW hV) ≫
          (symGradedBundle F).chart V hV ≫ (bundlePresentationIso F).hom := by
        rw [localChartMap_comp_projInclusionMap W V q e e'' hWV hW hV hq hq' hres]
    _ = localChartMap W q e'' hq' ≫ (projInclusionMap (schemeSheafGradedAlgebra F
            (isQuasicoherentPieces_of_isQuasicoherent F)) W V hWV hW hV ≫
          (symGradedBundle F).chart V hV) ≫ (bundlePresentationIso F).hom := by
        simp only [Category.assoc]
    _ = localSection W q e'' hW hq' := by
        rw [(symGradedBundle F).chart_transition W V hWV hW hV, localSection]
    _ = localSection W q e' hW hq' := localSection_congr W q hW e'' e' hq' hq'

end DCAG.RelativeProj

end
