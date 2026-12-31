/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedAssociatedModuleSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportGeometricStalkCriterion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedQuasicoherentSelfChart

/-!
# The support of the module associated to a module on a scheme

## Main results

* `AlgebraicGeometry.Space.mem_supportOfSheaf_representedAssociatedModule_iff`: for a quasi-coherent
  module $G_0$ on a scheme $U$, a point of $h_U$ lies in the support of the associated module if and
  only if the stalk of $G_0$ at the corresponding point of $U$ is nonzero.

## References

* [Stacks Project, Tag 04KA](https://stacks.math.columbia.edu/tag/04KA)
* [Stacks Project, Tag 07TY](https://stacks.math.columbia.edu/tag/07TY)
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)

/-- For a quasi-coherent module $G_0$ on a scheme $U$, a point $p$ of $h_U$ lies in the support of
the associated module if and only if the stalk of $G_0$ at the point of $U$ which corresponds to $p$
is nonzero. -/
theorem mem_supportOfSheaf_representedAssociatedModule_iff
    (G₀ : ((BigFppfOver.toScheme B S hS).obj U).Modules) (hG₀ : G₀.IsQuasicoherent)
    (p : points B S hS (yoneda.obj U)) :
    p ∈ supportOfSheaf B S hS (yoneda.obj U)
        ((SheafOfModules.toSheaf
            (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS (yoneda.obj U)
              (isAlgebraicSpace_yoneda B S hS U)).O)).obj
          ((representedAssociatedModule B S hS U (isAlgebraicSpace_yoneda B S hS U)).obj G₀)) ↔
      ¬ IsZero (TopCat.Presheaf.stalk (X := (BigFppfOver.toScheme B S hS).obj U)
          G₀.val.presheaf (schemePointsHomeomorph B S hS U p)) := by
  let X : AlgebraicSpaces B S hS := ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩
  let F : Modules.{u, u} B S hS X.1 X.2 :=
    ((representedQuasicoherentSchemeEquivalence B S hS U).functor.obj ⟨G₀, hG₀⟩).obj
  have hF : F.IsQuasicoherentOnSite :=
    ((representedQuasicoherentSchemeEquivalence B S hS U).functor.obj ⟨G₀, hG₀⟩).property
  have hsupp := supp_restrictToChart_eq_preimage_supportOfSheaf_of_isQuasicoherent B S hS X
    (selfChart B S hS U) F
  rw [SheafOfModules.supp_eq_of_iso
    (restrictToChartSelfChartRepresentedQuasicoherentIso B S hS U G₀ hG₀)] at hsupp
  have hp : pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj (selfChart B S hS U)))
      (selfChart B S hS U).obj.hom
      ((pointsEquivScheme B S hS ((SmallEtale.toOver B S hS X.1).obj (selfChart B S hS U))).symm
        (schemePointsHomeomorph B S hS U p)) = p := by
    change pointsMap B S hS (yoneda.obj U) (𝟙 _)
      ((pointsEquivScheme B S hS U).symm (pointsEquivScheme B S hS U p)) = p
    rw [Equiv.symm_apply_apply, pointsMap_id, id_eq]
  have hpt := Set.ext_iff.1 hsupp (schemePointsHomeomorph B S hS U p)
  refine (hpt.trans (iff_of_eq (congrArg
    (· ∈ supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj F)) hp))).symm.trans ?_
  refine (SheafOfModules.mem_supp_iff_nontrivial_stalk G₀ _).trans ?_
  rw [AddCommGrpCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial]

end AlgebraicGeometry.Space
