/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ReflexiveHull/Adjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.Reflexive.DualMap
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent

/-!
# Reflexive modules and retracts

Let `X` be a scheme. A retract of a reflexive `𝒪_X`-module is reflexive, and so is a module
isomorphic to a reflexive one. The dual, the canonical map `toDoubleDual` and the dual of a morphism
are those of `library/SchemeTheory/Divisors/Reflexive/`.

## Main results

* `isReflexive_of_split`: a retract of a reflexive module is reflexive.
* `isReflexive_of_iso`: reflexivity is invariant under isomorphism.

## References

* [Stacks Project, Tag 0AVU](https://stacks.math.columbia.edu/tag/0AVU)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.ReflexiveModules

variable {X : Scheme.{u}}

/-! ### Reflexivity and retracts -/

/-- **A retract of a reflexive module is reflexive.**  If `i : G ⟶ F` has a retraction and `F`
is reflexive, then `G` is reflexive.  This is the sheaf-level form of Mathlib's
`Module.IsReflexive.of_split`, and it is proved the same way: naturality makes `j_G` a
monomorphism because `i ≫ j_F` is one, and `(F^∨∨ ⟶ G^∨∨` applied to `i`, followed by the
inverse of `j_F` and the retraction) is a left inverse of `j_G`, which a monomorphism upgrades
to a two-sided inverse. -/
public theorem isReflexive_of_split {F G : X.Modules} (i : G ⟶ F) (r : F ⟶ G)
    (h : i ≫ r = 𝟙 G) (hF : IsReflexive F) : IsReflexive G := by
  have hiso : IsIso (toDoubleDual F) := hF
  have : IsSplitMono i := .mk' ⟨r, h⟩
  have : Mono (toDoubleDual G ≫ doubleDualMap i) := by
    rw [← toDoubleDual_naturality i]
    infer_instance
  have : Mono (toDoubleDual G) := mono_of_mono _ (doubleDualMap i)
  have key : doubleDualMap i ≫ inv (toDoubleDual F) ≫ r ≫ toDoubleDual G = 𝟙 _ := by
    rw [toDoubleDual_naturality r, ← Category.assoc (inv (toDoubleDual F)), IsIso.inv_hom_id,
      Category.id_comp, ← doubleDualMap_comp, h, doubleDualMap_id]
  refine ⟨⟨doubleDualMap i ≫ inv (toDoubleDual F) ≫ r, ?_, key⟩⟩
  refine (cancel_mono (toDoubleDual G)).mp ?_
  simp only [Category.assoc, Category.id_comp] at key ⊢
  rw [key, Category.comp_id]

/-- Reflexivity is invariant under isomorphism: an isomorphism is a retract in both
directions. -/
public theorem isReflexive_of_iso {F G : X.Modules} (e : F ≅ G) (hF : IsReflexive F) :
    IsReflexive G :=
  isReflexive_of_split e.inv e.hom e.inv_hom_id hF

end DCAG.AlgebraicGeometry.ReflexiveModules

end
