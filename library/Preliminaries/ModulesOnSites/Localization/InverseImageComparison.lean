/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/Localization/InverseImageComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.LocallyCartesianClosed.Over
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.AdjunctionForget
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.RingedToposComp

/-!
# Comparisons of cartesian structures, inverse images and composite structure maps

* Two cartesian monoidal structures on one category give the same functor `toOver F` up to a
  canonical isomorphism, the product comparison of the identity functor read between the two
  structures.
* An isomorphism of the set-level inverse images of two morphisms of topoi lifts uniquely to an
  isomorphism of their inverse images of sheaves of commutative rings.
* On underlying sheaves of sets, the inverse-image form of the structure map of a composite of
  morphisms of ringed topoi is the composite of the two inverse-image forms.

## Main results

* `CategoryTheory.Adjunction.comp_homEquiv_symm_apply` and `.comp_homEquiv_symm_comp`: the
  adjunct of a morphism under a composite adjunction.

## References

* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
* [Stacks Project, Tag 00YV](https://stacks.math.columbia.edu/tag/00YV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

universe v₁ u₁

variable {C : Type u₁} [Category.{v₁} C]

namespace Adjunction

universe v₂ v₃ u₂ u₃

variable {D : Type u₂} [Category.{v₂} D] {E : Type u₃} [Category.{v₃} E]
  {F : C ⥤ D} {G : D ⥤ C} {H : D ⥤ E} {I : E ⥤ D}

/-- The adjunct of a morphism under a composite adjunction is its adjunct under the second
factor, then under the first. -/
theorem comp_homEquiv_symm_apply (adj₁ : F ⊣ G) (adj₂ : H ⊣ I) (A : C) (B : E)
    (a : A ⟶ (I ⋙ G).obj B) :
    ((adj₁.comp adj₂).homEquiv A B).symm a =
      (adj₂.homEquiv (F.obj A) B).symm ((adj₁.homEquiv A (I.obj B)).symm a) := by
  rw [congrFun (congrFun (Adjunction.comp_homEquiv adj₁ adj₂) A) B, Equiv.symm_trans_apply]

end Adjunction

end CategoryTheory

end
