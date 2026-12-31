/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/QuasiCompact/CoveringSetTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.Equivalence

/-!
# Covering families along an equivalence of sites

Coverings are carried along an equivalence of sites `e : C' ≌ C`. The universes of the two
categories are independent.

## Main results

* `CategoryTheory.GrothendieckTopology.coversTop_inverse_obj`: the image of a family of objects
  that covers the final object covers the final object.
* `CategoryTheory.Sieve.ofArrows_inverse_mem`: the image of a covering of `e.functor.obj U` is a
  covering of `U`.
* `CategoryTheory.Sieve.ofArrows_inverse_le`: the image refines a sieve if the covering refines
  its direct image.

## References

* [Stacks Project, Tag 03CH](https://stacks.math.columbia.edu/tag/03CH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

universe v₁ u₁ v₂ u₂

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
  {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
  (e : C' ≌ C)

/-- A morphism of `C'` is obtained from its image under `e.functor` by means of the unit. -/
theorem Equivalence.unitHom_comp_inverse_map_functor_map {Z U : C'} (g : Z ⟶ U) :
    e.unitIso.hom.app Z ≫ e.inverse.map (e.functor.map g) ≫ e.unitIso.inv.app U = g := by
  have h := e.unitIso.hom.naturality g
  simp only [Functor.id_map, Functor.comp_map] at h
  rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

/-- The unit is natural: the image of `g` under `e.functor ⋙ e.inverse` followed by the inverse of
the unit is the inverse of the unit followed by `g`. -/
theorem Equivalence.inverse_map_functor_map_comp_unitInv {Z U : C'} (g : Z ⟶ U) :
    e.inverse.map (e.functor.map g) ≫ e.unitIso.inv.app U = e.unitIso.inv.app Z ≫ g := by
  calc e.inverse.map (e.functor.map g) ≫ e.unitIso.inv.app U
      = (e.unitIso.inv.app Z ≫ e.unitIso.hom.app Z) ≫
          e.inverse.map (e.functor.map g) ≫ e.unitIso.inv.app U := by
        rw [Iso.inv_hom_id_app, Category.id_comp]
    _ = e.unitIso.inv.app Z ≫ g := by
        rw [Category.assoc, e.unitHom_comp_inverse_map_functor_map g]

variable [e.inverse.IsDenseSubsite J J']

/-- If the family `U` covers the final object of `C`, then its image under `e.inverse` covers the
final object of `C'`. -/
theorem GrothendieckTopology.coversTop_inverse_obj {ι : Type*} {U : ι → C}
    (hU : J.CoversTop U) : J'.CoversTop fun i ↦ e.inverse.obj (U i) := by
  intro X
  refine J'.superset_covering ?_ (e.functor.cover_lift J' J (hU (e.functor.obj X)))
  rintro V g hg
  obtain ⟨i, ⟨b⟩⟩ := (Sieve.mem_ofObjects_iff U (e.functor.map g)).1 hg
  exact (Sieve.mem_ofObjects_iff _ g).2 ⟨i, ⟨e.unitIso.hom.app V ≫ e.inverse.map b⟩⟩

/-- The image under `e.inverse` of a covering of `e.functor.obj U`, composed with the inverse of the
unit, is a covering of `U`. -/
theorem Sieve.ofArrows_inverse_mem {ι : Type*} {U : C'} {V : ι → C}
    (f : ∀ i, V i ⟶ e.functor.obj U) (hf : Sieve.ofArrows V f ∈ J (e.functor.obj U)) :
    Sieve.ofArrows (fun i ↦ e.inverse.obj (V i))
      (fun i ↦ e.inverse.map (f i) ≫ e.unitIso.inv.app U) ∈ J' U := by
  refine J'.superset_covering ?_ (e.functor.cover_lift J' J hf)
  rintro W g hg
  obtain ⟨Y, a, q, ⟨i⟩, hfac⟩ := hg
  refine ⟨e.inverse.obj (V i), e.unitIso.hom.app W ≫ e.inverse.map a,
    e.inverse.map (f i) ≫ e.unitIso.inv.app U, ⟨i⟩, ?_⟩
  rw [Category.assoc, ← Category.assoc (e.inverse.map a), ← Functor.map_comp, hfac]
  exact e.unitHom_comp_inverse_map_functor_map g

/-- If a family of morphisms to `e.functor.obj U` refines the direct image of a sieve `R` on `U`,
then its image under `e.inverse` refines `R`. -/
theorem Sieve.ofArrows_inverse_le {ι : Type*} {U : C'} {V : ι → C}
    (f : ∀ i, V i ⟶ e.functor.obj U) {R : Sieve U}
    (hle : Sieve.ofArrows V f ≤ R.functorPushforward e.functor) :
    Sieve.ofArrows (fun i ↦ e.inverse.obj (V i))
      (fun i ↦ e.inverse.map (f i) ≫ e.unitIso.inv.app U) ≤ R := by
  rintro W g ⟨Y, a, q, ⟨i⟩, hfac⟩
  obtain ⟨Z, p, b, hp, hb⟩ := hle _ (Sieve.ofArrows_mk V f i)
  have hf' : e.inverse.map (f i) ≫ e.unitIso.inv.app U
      = (e.inverse.map b ≫ e.unitIso.inv.app Z) ≫ p := by
    rw [hb, Functor.map_comp, Category.assoc,
      e.inverse_map_functor_map_comp_unitInv p, Category.assoc]
  rw [← hfac, hf', ← Category.assoc]
  exact R.downward_closed hp _

end CategoryTheory
