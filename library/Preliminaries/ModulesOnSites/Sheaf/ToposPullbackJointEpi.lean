/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackJointEpi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.EpiMono
public import Preliminaries.ModulesOnSites.Sheaf.FactorizationToRelation

/-!
# Factorizations, relations and inverse images

Let `Φ` be a left exact functor between categories of sheaves of sets that preserves coproducts and
epimorphisms, such as the inverse image of a morphism of topoi, and `M` a sheaf of modules.

## Main results

* `DCAG.Sheaves.ToposPullback.epi_sigmaDesc_factorizationToRelation_map`: if the sheaves of
  factorizations of `M` cover the sheaf of relations, then the same holds for the image of `M` under
  `Φ`.

## References

* [Stacks Project, Tag 05VD](https://stacks.math.columbia.edu/tag/05VD)
* [Stacks Project, Tag 08FC](https://stacks.math.columbia.edu/tag/08FC)
* [Stacks Project, Tag 03D2](https://stacks.math.columbia.edu/tag/03D2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Sheaf
open DCAG.Sheaves.RelationSheaf

universe ww ww' vv uu vv' uu'

namespace DCAG.Sheaves.ToposPullback

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
  [K.HasSheafCompose (forget AddCommGrpCat.{ww'})]
  (Φ : Sheaf K (Type ww') ⥤ Sheaf J (Type ww)) [PreservesFiniteLimits Φ]
  (R : Sheaf K RingCat.{ww'}) (M : SheafOfModules.{ww'} R) (n : ℕ)
  (hc : ∀ (Y : Dᵒᵖ) (x y : (sectionsFunctor K Y).obj (ringSheaf R)), x * y = y * x)

section

variable [HasCoproduct (fun l : ℕ => factorizationSheaf R M n l)]
  [HasCoproduct (fun l : ℕ => Φ.obj (factorizationSheaf R M n l))]
  [HasCoproduct (fun l : ℕ => factorizationSheaf (pullbackRingSheaf J Φ R)
    (pullbackModuleObj J Φ R M) n l)]

omit [HasCoproduct (fun l : ℕ => factorizationSheaf (pullbackRingSheaf J Φ R)
  (pullbackModuleObj J Φ R M) n l)] in
include hc in
/-- The image under `Φ` of the morphism from factorizations to relations is the morphism for the
image of `M`, under the comparison of coproducts. -/
theorem sigmaComparison_comp_map_sigmaDesc :
    Limits.sigmaComparison Φ (fun l : ℕ => factorizationSheaf R M n l) ≫
        (Φ.map (Limits.Sigma.desc (fun l : ℕ => factorizationToRelation R M n l hc)) ≫
          (relationSheafIsoPullback J Φ R M n).inv) =
      Limits.Sigma.desc (fun l : ℕ => factorizationSheafComparison J Φ R M n l ≫
        factorizationToRelation (pullbackRingSheaf J Φ R) (pullbackModuleObj J Φ R M) n l
          (pullback_sections_mul_comm J Φ hc)) := by
  refine Limits.Sigma.hom_ext (f := fun l : ℕ => Φ.obj (factorizationSheaf R M n l))
    _ _ (fun l => ?_)
  rw [← Category.assoc, Limits.ι_comp_sigmaComparison, ← Category.assoc, ← Φ.map_comp,
    Limits.Sigma.ι_comp_desc, Limits.Sigma.ι_comp_desc,
    factorizationSheafComparison_comp_factorizationToRelation J Φ R M n l hc]

omit [HasCoproduct (fun l : ℕ => factorizationSheaf R M n l)] in
include hc in
/-- Descending along the coproduct one rank at a time factors through the coproduct of the
rank-by-rank comparisons. -/
theorem sigmaDesc_comp_eq :
    Limits.Sigma.desc (fun l : ℕ => factorizationSheafComparison J Φ R M n l ≫
        factorizationToRelation (pullbackRingSheaf J Φ R) (pullbackModuleObj J Φ R M) n l
          (pullback_sections_mul_comm J Φ hc)) =
      Limits.Sigma.desc (fun l : ℕ => factorizationSheafComparison J Φ R M n l ≫
          Limits.Sigma.ι (fun l : ℕ => factorizationSheaf (pullbackRingSheaf J Φ R)
            (pullbackModuleObj J Φ R M) n l) l) ≫
        Limits.Sigma.desc (fun l : ℕ =>
          factorizationToRelation (pullbackRingSheaf J Φ R) (pullbackModuleObj J Φ R M) n l
            (pullback_sections_mul_comm J Φ hc)) := by
  refine Limits.Sigma.hom_ext (f := fun l : ℕ => Φ.obj (factorizationSheaf R M n l))
    _ _ (fun l => ?_)
  rw [Limits.Sigma.ι_comp_desc, ← Category.assoc, Limits.Sigma.ι_comp_desc, Category.assoc,
    Limits.Sigma.ι_comp_desc]

include hc in
/-- The inverse image of the factorization-to-relation epimorphism is an epimorphism. -/
theorem epi_sigmaDesc_factorizationToRelation_map
    [Limits.PreservesColimit
      (Discrete.functor (fun l : ℕ => factorizationSheaf R M n l)) Φ]
    [Φ.PreservesEpimorphisms]
    (h : Epi (Limits.Sigma.desc (fun l : ℕ => factorizationToRelation R M n l hc))) :
    Epi (Limits.Sigma.desc (fun l : ℕ =>
      factorizationToRelation (pullbackRingSheaf J Φ R) (pullbackModuleObj J Φ R M) n l
        (pullback_sections_mul_comm J Φ hc))) := by
  have hmap : Epi (Φ.map (Limits.Sigma.desc
      (fun l : ℕ => factorizationToRelation R M n l hc))) := Φ.map_epi _
  have hcomp : Epi (Limits.sigmaComparison Φ (fun l : ℕ => factorizationSheaf R M n l) ≫
      (Φ.map (Limits.Sigma.desc (fun l : ℕ => factorizationToRelation R M n l hc)) ≫
        (relationSheafIsoPullback J Φ R M n).inv)) := by
    have : Epi (Limits.sigmaComparison Φ (fun l : ℕ => factorizationSheaf R M n l)) :=
      IsIso.epi_of_iso _
    infer_instance
  rw [sigmaComparison_comp_map_sigmaDesc J Φ R M n hc,
    sigmaDesc_comp_eq J Φ R M n hc] at hcomp
  exact epi_of_epi (Limits.Sigma.desc (fun l : ℕ => factorizationSheafComparison J Φ R M n l ≫
      Limits.Sigma.ι (fun l : ℕ => factorizationSheaf (pullbackRingSheaf J Φ R)
        (pullbackModuleObj J Φ R M) n l) l))
    (Limits.Sigma.desc (fun l : ℕ =>
      factorizationToRelation (pullbackRingSheaf J Φ R) (pullbackModuleObj J Φ R M) n l
        (pullback_sections_mul_comm J Φ hc)))

end

end DCAG.Sheaves.ToposPullback

end
