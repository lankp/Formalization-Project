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
# The reflexive-hull adjunction

Let `X` be a scheme.  The dual `F^∨ = SheafHom(F, 𝒪_X)` of an `𝒪_X`-module is contravariantly
functorial and the reflexive hull `F^∨∨` is a covariant endofunctor satisfying the triangle
identity `j_{F^∨} ≫ (j_F)^∨ = 𝟙` of a (lax) idempotent unit; that is
`library/SchemeTheory/Divisors/Reflexive/DualMap.lean`.

Granted that the hull of a coherent module is again coherent *and reflexive* — the first half
of [Stacks, Tag 0EBH](https://stacks.math.columbia.edu/tag/0EBH) — these identities make the hull
a left adjoint to the inclusion of coherent reflexive modules into coherent modules, with
`toDoubleDual` as its unit.  That is the second half of Tag 0EBH and is
`reflexiveHullAdjunctionOfHull`.

## Main definitions

* `reflexiveHullHomEquiv F G`: the bijection `(F^∨∨ ⟶ G) ≃ (F ⟶ G)` available when the hull of
  `F` and the module `G` are reflexive.
* `CoherentReflexiveModules X`: the full subcategory of coherent `𝒪_X`-modules that are
  reflexive, and `CoherentReflexiveModules.ι X` its inclusion into coherent modules.

## Main results

* `isReflexive_of_split`: a retract of a reflexive module is reflexive, and
  `isReflexive_of_iso`: reflexivity is invariant under isomorphism.

## Implementation notes

The dual, the canonical map `toDoubleDual`, the dual of a morphism and the triangle identity
are those of `library/SchemeTheory/Divisors/Reflexive/`, built on the internal Hom of Tag 03EM.

The hull is spelled out as `dualSheaf (dualSheaf F)` rather than abbreviated: an
`abbrev reflexiveHull F := dualSheaf (dualSheaf F)` makes the kernel time out on
`doubleDualMap_toDoubleDual`, because the extra reducible layer is unfolded repeatedly inside the
internal-Hom terms.

`reflexiveHullAdjunctionOfHull` takes the two assertions of Tag 0EBH's hull — that `F^∨∨` is
coherent, and that it is reflexive — as explicit hypotheses, and therefore does **not** carry
the `0EBH` tag.  They are not removable: the conclusion asserts that the left adjoint lands in
coherent reflexive modules at the object `F^∨∨`, so it *implies* both of them, which is
`isCoherent_and_isReflexive_dualSheaf_dualSheaf_of_adjunction`.

`reflexiveHullAdjunctionOfDual` reduces those two compound hypotheses to the two one-step
statements about a single dual, which is the granularity at which the Stacks Project proves
them: that `SheafHom(ℱ, 𝒢)` is coherent for coherent `ℱ, 𝒢` (Tag 01Y2, by way of Tag 01CQ), and
that it is reflexive when `𝒢` is (Tag 0AY4).  Both are applied at `𝒢 = 𝒪_X`.

## References

* [Stacks Project, Tag 0EBH](https://stacks.math.columbia.edu/tag/0EBH)
* [Stacks Project, Tag 0AVU](https://stacks.math.columbia.edu/tag/0AVU)
* [Stacks Project, Tag 0AY4](https://stacks.math.columbia.edu/tag/0AY4)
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
