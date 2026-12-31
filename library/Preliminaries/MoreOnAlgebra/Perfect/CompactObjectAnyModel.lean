/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/CompactObjectAnyModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules and docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparison
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelEquivalence
public import Preliminaries.MoreOnAlgebra.Perfect.LargeUniverse

/-!
# Perfect objects are the compact objects, for every choice of the derived category

An instance of `HasDerivedCategory` is a choice of the category `D(R)`.  An object of `D(R)` is
perfect if and only if it is compact, for every choice and for modules in a universe that contains
the ring.  The choice also fixes the universe of the morphisms of `D(R)`.

## Main results

* `DCAG.Perfect.AnyModel.isPerfect_iff_isPerfect_modelEquiv`: the equivalence between two choices
  preserves and reflects perfect objects.
* `DCAG.Perfect.AnyModel.isPerfect_iff_isCompactObject_max`: perfect is compact.

## References

* [Stacks Project, Tag 07LT](https://stacks.math.columbia.edu/tag/07LT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.DerivedModel

universe u v w z

namespace DCAG.Perfect.AnyModel

/-- The equivalence between two choices of `D(R)` preserves and reflects perfect objects. -/
theorem isPerfect_iff_isPerfect_modelEquiv {R : Type u} [Ring R]
    (h₁ : HasDerivedCategory.{w} (ModuleCat.{v} R))
    (h₂ : HasDerivedCategory.{z} (ModuleCat.{v} R))
    (K : @DerivedCategory (ModuleCat.{v} R) _ _ h₁) :
    @IsPerfect R _ h₁ K ↔ @IsPerfect R _ h₂ ((Perfect.derivedEquivalence h₁ h₂).functor.obj K) :=
  ⟨fun ⟨P, a, b, ha, hb, hf, hp, ⟨ei⟩⟩ ↦ ⟨P, a, b, ha, hb, hf, hp,
      ⟨(Perfect.derivedEquivalence h₁ h₂).functor.mapIso ei ≪≫ (modelCompQIso h₁ h₂).app P⟩⟩,
    fun ⟨P, a, b, ha, hb, hf, hp, ⟨ei⟩⟩ ↦ ⟨P, a, b, ha, hb, hf, hp,
      ⟨(Perfect.derivedEquivalence h₁ h₂).functor.preimageIso
        (ei ≪≫ ((modelCompQIso h₁ h₂).app P).symm)⟩⟩⟩

/-- **Stacks 07LT**, for every choice of `D(R)` and modules in a universe that contains `R`.  An
object of `D(R)` is perfect if and only if it is compact; compactness is tested on direct sums
indexed by types of the universe of the modules. -/
theorem isPerfect_iff_isCompactObject_max {R : Type u} [CommRing R]
    [h : HasDerivedCategory.{w} (ModuleCat.{max u v} R)]
    (K : DerivedCategory (ModuleCat.{max u v} R)) :
    IsPerfect K ↔ IsCompactObject.{max u v} K := by
  let hstd := HasDerivedCategory.standard (ModuleCat.{max u v} R)
  let := modelEquiv_functor_additive h hstd
  rw [isPerfect_iff_isPerfect_modelEquiv h hstd K,
    isCompactObject_iff_isCompactObject_obj (Perfect.derivedEquivalence h hstd).functor K]
  exact DCAG.Perfect.isPerfect_iff_isCompactObject_max.{u, v} _

end DCAG.Perfect.AnyModel
