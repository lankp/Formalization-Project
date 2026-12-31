/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Topos/LocalizedSpecialCocontinuous.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.DenseSubsiteModules
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentDenseSubsite

/-!
# Localization of a dense subsite at an object

## Main results

* `DCAG.LocalizedDenseSubsite.ofArrows_mem_of_coversTop_over`: a family of objects of `C/U` that
  covers the final object generates a covering sieve of `U`.
* `DCAG.LocalizedDenseSubsite.instIsDenseSubsiteOverPost`: if `C` is a dense subsite of `D` along
  `G`, then `C/U` is a dense subsite of `D/G(U)`.

## References

* [Stacks Project, Tag 03CG](https://stacks.math.columbia.edu/tag/03CG)
* [Stacks Project, Tag 03CH](https://stacks.math.columbia.edu/tag/03CH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Functor Opposite

universe w m u v

namespace DCAG.LocalizedDenseSubsite

/-- A family of objects of `C/U` that covers the final object generates a covering sieve of `U`. -/
theorem ofArrows_mem_of_coversTop_over {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) {I : Type*} (U : C) (V : I → Over U)
    (h : (J.over U).CoversTop V) :
    Sieve.ofArrows (fun i ↦ (V i).left) (fun i ↦ (V i).hom) ∈ J U := by
  have h' := h (Over.mk (𝟙 U))
  rw [GrothendieckTopology.mem_over_iff] at h'
  refine J.superset_covering ?_ h'
  rintro Z g ⟨A, α, β, ⟨i, ⟨γ⟩⟩, rfl⟩
  refine (Sieve.mem_ofArrows_iff _ _ _).2 ⟨i, β ≫ γ.left, ?_⟩
  have hα : α.left = A.hom := by simpa using Over.w α
  have hγ : γ.left ≫ (V i).hom = A.hom := Over.w γ
  simp only [Over.forget_map, Category.assoc, hγ, hα]

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  (G : C ⥤ D) [G.IsDenseSubsite J K] (R : Sheaf K RingCat.{w})

/-- If `C` is a dense subsite of `D` along `G`, then `C/U` is a dense subsite of `D/G(U)`. -/
instance instIsDenseSubsiteOverPost (U : C) :
    (Over.post (X := U) G).IsDenseSubsite (J.over U) (K.over (G.obj U)) :=
  DCAG.Sites.overPost_isDenseSubsite G U

end DCAG.LocalizedDenseSubsite
