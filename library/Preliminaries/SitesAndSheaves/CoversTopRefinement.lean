/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/CoversTopRefinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Families that cover the final object

A family of objects covers the final object of a site if each object has a covering by objects
that map to a member of the family.

## Main results

* `CategoryTheory.GrothendieckTopology.CoversTop.of_exists_hom`: a family covers the final object
  if the members of a covering family map to members of it.
* `CategoryTheory.GrothendieckTopology.coversTop_obj_subtype`: if the values of a continuous
  functor cover the final object, then so do its values at the objects with a property that holds
  locally.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u v' u'

namespace CategoryTheory.GrothendieckTopology

/-- If the family `Y` covers the final object and each `Y i` has a morphism to some `Y' i'`, then
`Y'` covers the final object. -/
@[sga "3 IV 4.2.1" "special case", sga "3 IV 4.2.3" "special case"]
theorem CoversTop.of_exists_hom {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {I I' : Type*} {Y : I → C} {Y' : I' → C} (hY : J.CoversTop Y)
    (h : ∀ i, ∃ i', Nonempty (Y i ⟶ Y' i')) : J.CoversTop Y' := by
  intro X
  refine J.superset_covering ?_ (hY X)
  rintro T g ⟨i, ⟨b⟩⟩
  obtain ⟨i', ⟨c⟩⟩ := h i
  exact ⟨i', ⟨b ≫ c⟩⟩

/-- Let `u : C ⥤ D` be a continuous functor whose values cover the final object, and `p` a
property such that each object of `C` has a covering by objects with `p`. Then the values of `u`
at the objects with `p` cover the final object. -/
theorem coversTop_obj_subtype {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (u : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [u.IsContinuous J K] (hTop : K.CoversTop u.obj) (p : C → Prop)
    (hp : ∀ U : C, ∃ S : Presieve U, Sieve.generate S ∈ J U ∧
      ∀ ⦃V : C⦄ (g : V ⟶ U), S g → p V) :
    K.CoversTop (fun V : {V : C // p V} ↦ u.obj V.val) := by
  intro U
  apply K.transitive (hTop U)
  rintro V g ⟨W, ⟨k⟩⟩
  obtain ⟨S, hS, hpS⟩ := hp W
  have hc := CoverPreserving.of_isContinuous u J K
  apply K.superset_covering _ (K.pullback_stable k (hc.cover_preserve hS))
  intro Z q hq
  obtain ⟨A, a, b, ha, hb⟩ := hq
  obtain ⟨A', l, a', ha', heq⟩ := ha
  exact ⟨⟨A', hpS a' ha'⟩, ⟨b ≫ u.map l⟩⟩

end CategoryTheory.GrothendieckTopology
