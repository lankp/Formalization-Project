/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCompactColimit/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Colimits of sheaves on a basis

## Main definitions

* `DCAG.QuasiCompactColimit.sectionsFunctor`: the functor of sections over an open
* `DCAG.QuasiCompactColimit.isColimitOfBasis`: a cocone of sheaves is a colimit if its sections over
  the members of a basis are.

## Implementation notes

`sectionsRestrict` keeps the presheaf of a sheaf out of the terms that are rewritten.

## References

* [Stacks Project, Tag 05JT](https://stacks.math.columbia.edu/tag/05JT)
* [Stacks Project, Tag 0817](https://stacks.math.columbia.edu/tag/0817)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe w v u v' u'

namespace DCAG.QuasiCompactColimit

variable {C : Type u} [Category.{v} C] {X : TopCat.{w}}

/-- The functor of sections over an open `U` on sheaves. -/
def sectionsFunctor (U : Opens X) : TopCat.Sheaf C X ⥤ C :=
  TopCat.Sheaf.forget C X ⋙ (evaluation (Opens X)ᵒᵖ C).obj (op U)

/-- The value of `sectionsFunctor U` at a sheaf `F` is `F(U)`. -/
@[simp]
theorem sectionsFunctor_obj (U : Opens X) (F : TopCat.Sheaf C X) :
    (sectionsFunctor U).obj F = F.1.obj (op U) := rfl

/-- The functor `sectionsFunctor U` maps a morphism to its component at `U`. -/
@[simp]
theorem sectionsFunctor_map (U : Opens X) {F G : TopCat.Sheaf C X} (f : F ⟶ G) :
    (sectionsFunctor U).map f = f.1.app (op U) := rfl

/-- Restriction along `V ⟶ U` as a natural transformation of functors on sheaves. -/
def sectionsRestrict {U V : Opens X} (f : V ⟶ U) :
    (sectionsFunctor (C := C) U) ⟶ sectionsFunctor V where
  app F := F.1.map f.op
  naturality _ _ g := (g.1.naturality f.op).symm

/-- The component of `sectionsRestrict f` at a sheaf is its restriction map. -/
@[simp]
theorem sectionsRestrict_app {U V : Opens X} (f : V ⟶ U) (F : TopCat.Sheaf C X) :
    (sectionsRestrict f).app F = F.1.map f.op := rfl

variable {K : Type u'} [Category.{v'} K] {F : K ⥤ TopCat.Sheaf C X}

/-- If the sections of `c` over `U` are a colimit, the map from the sections of its point to those
of the point of another cocone `s`. -/
def descSections (c : Cocone F) {U : Opens X}
    (hU : IsColimit ((sectionsFunctor U).mapCocone c)) (s : Cocone F) :
    (sectionsFunctor U).obj c.pt ⟶ (sectionsFunctor U).obj s.pt :=
  hU.desc ((sectionsFunctor (C := C) U).mapCocone s)

/-- The map `descSections c hU s` commutes with the maps of the cocones. -/
@[simp]
theorem map_descSections (c : Cocone F) {U : Opens X}
    (hU : IsColimit ((sectionsFunctor U).mapCocone c)) (s : Cocone F) (k : K) :
    (sectionsFunctor U).map (c.ι.app k) ≫ descSections c hU s =
      (sectionsFunctor U).map (s.ι.app k) :=
  hU.fac _ k

/-- The maps `descSections` commute with restriction. -/
theorem descSections_naturality (c s : Cocone F) {U V : Opens X} (f : V ⟶ U)
    (hU : IsColimit ((sectionsFunctor U).mapCocone c))
    (hV : IsColimit ((sectionsFunctor V).mapCocone c)) :
    (sectionsRestrict f).app c.pt ≫ descSections c hV s =
      descSections c hU s ≫ (sectionsRestrict f).app s.pt := by
  refine hU.hom_ext fun k ↦ ?_
  rw [Functor.mapCocone_ι_app, ← Category.assoc, (sectionsRestrict f).naturality,
    Category.assoc, map_descSections, ← Category.assoc, map_descSections]
  exact ((sectionsRestrict f).naturality (s.ι.app k)).symm

/-- If the sections of `c` over the members of a basis are colimits, the maps `descSections` over
the basis as a natural transformation. -/
def descOnBasis (c s : Cocone F) {ι : Type*} (B : ι → Opens X)
    (h : ∀ i, IsColimit ((sectionsFunctor (B i)).mapCocone c)) :
    (inducedFunctor B).op ⋙ c.pt.1 ⟶ (inducedFunctor B).op ⋙ s.pt.1 where
  app i := descSections c (h i.unop) s
  naturality _ _ f := descSections_naturality c s ((inducedFunctor B).map f.unop) _ _

/-- The components of `descOnBasis` are the maps `descSections`. -/
@[simp]
theorem descOnBasis_app (c s : Cocone F) {ι : Type*} (B : ι → Opens X)
    (h : ∀ i, IsColimit ((sectionsFunctor (B i)).mapCocone c)) (i : ι) :
    (descOnBasis c s B h).app (op i) = descSections c (h i) s := rfl

/-- The morphism of sheaves given by `descOnBasis`. -/
def descOfBasis (c s : Cocone F) {ι : Type*} {B : ι → Opens X}
    (hB : Opens.IsBasis (Set.range B))
    (h : ∀ i, IsColimit ((sectionsFunctor (B i)).mapCocone c)) : c.pt ⟶ s.pt :=
  ⟨TopCat.Sheaf.restrictHomEquivHom c.pt.1 s.pt hB (descOnBasis c s B h)⟩

/-- The morphism `descOfBasis` is `descSections` over the members of the basis. -/
theorem descOfBasis_app (c s : Cocone F) {ι : Type*} {B : ι → Opens X}
    (hB : Opens.IsBasis (Set.range B))
    (h : ∀ i, IsColimit ((sectionsFunctor (B i)).mapCocone c)) (i : ι) :
    (sectionsFunctor (B i)).map (descOfBasis c s hB h) = descSections c (h i) s :=
  TopCat.Sheaf.extend_hom_app c.pt.1 s.pt hB (descOnBasis c s B h) i

/-- A cocone of sheaves is a colimit if its sections over the members of a basis are. -/
def isColimitOfBasis (c : Cocone F) {ι : Type*} {B : ι → Opens X}
    (hB : Opens.IsBasis (Set.range B))
    (h : ∀ i, IsColimit ((sectionsFunctor (B i)).mapCocone c)) : IsColimit c where
  desc s := descOfBasis c s hB h
  fac s k := by
    refine Sheaf.hom_ext (TopCat.Sheaf.hom_ext (F.obj k).1 s.pt hB fun i ↦ ?_)
    have : (sectionsFunctor (B i)).map (c.ι.app k ≫ descOfBasis c s hB h) =
        (sectionsFunctor (B i)).map (s.ι.app k) := by
      rw [Functor.map_comp, descOfBasis_app, map_descSections]
    exact this
  uniq s m hm := by
    refine Sheaf.hom_ext (TopCat.Sheaf.hom_ext c.pt.1 s.pt hB fun i ↦ ?_)
    have : (sectionsFunctor (B i)).map m = (sectionsFunctor (B i)).map (descOfBasis c s hB h) := by
      refine (h i).hom_ext fun k ↦ ?_
      rw [Functor.mapCocone_ι_app, ← Functor.map_comp, hm k, descOfBasis_app, map_descSections]
    exact this

/-- A cocone of sheaves is a colimit if its sections over the members of a basis are, for the
existence of colimits. -/
theorem nonempty_isColimit_of_basis (c : Cocone F) {ι : Type*} {B : ι → Opens X}
    (hB : Opens.IsBasis (Set.range B))
    (h : ∀ i, Nonempty (IsColimit ((sectionsFunctor (B i)).mapCocone c))) :
    Nonempty (IsColimit c) :=
  ⟨isColimitOfBasis c hB fun i ↦ (h i).some⟩

end DCAG.QuasiCompactColimit
