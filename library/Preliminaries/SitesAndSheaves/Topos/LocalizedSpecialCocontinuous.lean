/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Topos/LocalizedSpecialCocontinuous.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.DenseSubsiteModules
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentDenseSubsite

/-!
# Localizing a special cocontinuous functor at an object

Let `G : C ⥤ D` be a functor of sites exhibiting `(C, J)` as a dense subsite of `(D, K)` — the
hypotheses of a *special cocontinuous functor* in the sense of Stacks 03CG — and let `R` be a
sheaf of rings on `(D, K)`.  Restriction of sections along `G` carries `R` to a sheaf of rings
on `(C, J)` and sheaves of `R`-modules to sheaves of modules over it, and this restriction is an
equivalence by the Comparison Lemma for modules,
`DCAG.DenseSubsiteModules.moduleRestrictionEquivalence`.

This file localizes that picture at an object `U` of `C`, which is what Section 03DG of the
source prescribes and what the local conditions of Stacks 03DL consume.  The localization
`Over.post G : Over U ⥤ Over (G.obj U)` is again a dense subsite inclusion
(`DCAG.Sites.overPost_isDenseSubsite`), the two localized structure sheaves agree on the nose,
and the resulting equivalence of categories of sheaves of modules commutes with
`SheafOfModules.over` on the nose as well.  Together with the transport of a covering between
the two sites, that is the whole of the geometric input of Stacks 03DM.

The last section carries the sectionwise finite-type condition
`PresheafOfModules.IsFiniteType` across the restriction of sections along `G`, in both
directions.  That is the one local condition of Stacks 03DL which is not stated as a property of
the restrictions of a module to the members of a covering family, so it is not reached by the
covering transport below; it is the condition the coherence clause of Stacks 03DL is built from,
both for a module and for its sheaves of relations.

## Main results

* `DCAG.LocalizedDenseSubsite.ofArrows_mem_of_coversTop_over`: a family of objects of the
  slice site over `U` covering its terminal object generates a covering sieve of `U`.  This is
  the converse of `DCAG.SheafOfModules.coversTop_over_of_ofArrows_mem`, and the two translate
  between the ways the clauses of Stacks 03DL record a covering.

## Implementation notes

The two sites are taken in a common pair of universes.  This is forced by the statement being
transported, not by the method: the covering families of Stacks 03DL are indexed in
`Type (max u v)` for the universes `u`, `v` of the site, so an index type for a covering of one
site is an index type for a covering of the other only when those universes agree.

`sliceEquivalenceObjIso` and the identity `ringRestriction_over` are definitional: restriction
along `Over.post G` and restriction along `Over.forget` are both computed by reindexing
sections, and `Over.post G ⋙ Over.forget (G.obj U)` is `Over.forget U ⋙ G` on the nose.

## References

* [Stacks Project, Tag 03DG](https://stacks.math.columbia.edu/tag/03DG)
* [Stacks Project, Tag 03CG](https://stacks.math.columbia.edu/tag/03CG)
* [Stacks Project, Tag 03CH](https://stacks.math.columbia.edu/tag/03CH)
* [Stacks Project, Tag 00XU](https://stacks.math.columbia.edu/tag/00XU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Functor Opposite

universe w m u v

namespace DCAG.LocalizedDenseSubsite

/-- A family of objects of the slice site over `U` covering its terminal object generates a
covering sieve of `U`.  This is the converse of
`DCAG.SheafOfModules.coversTop_over_of_ofArrows_mem`. -/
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

/-- The localization of the dense subsite inclusion at an object, as an instance. -/
instance instIsDenseSubsiteOverPost (U : C) :
    (Over.post (X := U) G).IsDenseSubsite (J.over U) (K.over (G.obj U)) :=
  DCAG.Sites.overPost_isDenseSubsite G U

end DCAG.LocalizedDenseSubsite

end
