/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProetaleComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Sites.GlobalSections
import Preliminaries.Injectives.EtaleCohomology.SmallEtaleModuleDerivedFunctors
import SchemeTheory.EtaleCohomology.BaseChangeContinuous
import SchemeTheory.EtaleCohomology.ExtensionByZero.Basic

/-!
# Sheaves of modules on the small étale and the small pro-étale site

## Main results

* `AlgebraicGeometry.hasSheafify_moduleCat`: presheaves of modules on a site have a sheafification
  if the universe of the modules is large enough.
* `AlgebraicGeometry.Scheme.etaleSheaves_enoughInjectives`,
  `AlgebraicGeometry.Scheme.proetaleSheaves_enoughInjectives`: sheaves of modules on the small étale
  and on the small pro-étale site of a scheme have enough injectives.

## References

* [Stacks Project, Tag 099S](https://stacks.math.columbia.edu/tag/099S)
* [Stacks Project, Tag 01DU](https://stacks.math.columbia.edu/tag/01DU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MorphismProperty

universe u₁ v₁ u w r

namespace CategoryTheory

/-- If `J ≤ K` are topologies on a category, then `J.over X ≤ K.over X` for every object `X`. -/
theorem GrothendieckTopology.over_mono {C : Type u₁} [Category.{v₁} C]
    {J K : GrothendieckTopology C} (h : J ≤ K) (X : C) : J.over X ≤ K.over X :=
  fun _ _ hS ↦ h _ hS

end CategoryTheory

namespace AlgebraicGeometry

/-- The functor from étale `X`-schemes to all `X`-schemes is locally cover dense for the étale
topology. -/
instance Scheme.Etale.forget_locallyCoverDense (X : Scheme.{u}) :
    (Scheme.Etale.forget X).LocallyCoverDense (Scheme.etaleTopology.over X) := by
  have : MorphismProperty.RespectsIso (@Etale : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : MorphismProperty.IsStableUnderComposition (@Etale : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  exact Scheme.locallyCoverDense_of_le X (le_refl (@Etale : MorphismProperty Scheme.{u}))

/-- Presheaves of modules on a site have a sheafification, for modules in a universe that contains
those of the site and of the ring. -/
instance hasSheafify_moduleCat {C : Type u₁} [Category.{v₁} C]
    (J : GrothendieckTopology C) (R : Type r) [Ring R] :
    HasSheafify J (ModuleCat.{max u₁ v₁ w r} R) := by
  have : PreservesColimitsOfSize.{max u₁ v₁ w r, max u₁ v₁ w r}
      (forget₂ (ModuleCat.{max u₁ v₁ w r} R) AddCommGrpCat.{max u₁ v₁ w r}) :=
    ModuleCat.forget₂PreservesColimitsOfSize.{max u₁ v₁ w r, r, max u₁ v₁ w r,
      max u₁ v₁ w r} R
  have : PreservesFilteredColimits (forget (ModuleCat.{max u₁ v₁ w r} R)) :=
    comp_preservesFilteredColimits.{max u₁ v₁ w r, max u₁ v₁ w r}
      (forget₂ (ModuleCat.{max u₁ v₁ w r} R) AddCommGrpCat.{max u₁ v₁ w r})
      (forget AddCommGrpCat.{max u₁ v₁ w r})
  have : PreservesFilteredColimitsOfSize.{max u₁ v₁, max u₁ v₁}
      (forget (ModuleCat.{max u₁ v₁ w r} R)) :=
    preservesFilteredColimitsOfSize_shrink.{max u₁ v₁, max u₁ v₁ w r, max u₁ v₁,
      max u₁ v₁ w r} _
  infer_instance

/-- Sheaves of modules on a site have enough injectives, for modules in a universe that contains
those of the site and of the ring. -/
private theorem enoughInjectives_sheaf_moduleCat {C : Type u₁} [Category.{v₁} C]
    (J : GrothendieckTopology C) (Λ : Type r) [Ring Λ]
    [HasSheafify J (ModuleCat.{max u₁ v₁ w r} Λ)] :
    EnoughInjectives (Sheaf J (ModuleCat.{max u₁ v₁ w r} Λ)) := by
  have : Small.{max u₁ v₁ w r} Λ := small_max.{max u₁ v₁ w, r} Λ
  have := DCAG.EtaleCohomology.moduleCat_isGrothendieckAbelian.{r, max u₁ v₁ w r} Λ
  let e := equivSmallModel.{max u₁ v₁ w r} C
  have : e.symm.inverse.IsDenseSubsite J (e.inverse.inducedTopology J) :=
    inferInstanceAs (e.functor.IsDenseSubsite J (e.inverse.inducedTopology J))
  have := e.symm.hasSheafify (e.inverse.inducedTopology J) J (ModuleCat.{max u₁ v₁ w r} Λ)
  have := Sheaf.isGrothendieckAbelian_of_essentiallySmall.{max u₁ v₁ w r} J
    (ModuleCat.{max u₁ v₁ w r} Λ)
  exact IsGrothendieckAbelian.enoughInjectives

/-- Sheaves of modules on the small étale site of a scheme have enough injectives. -/
instance Scheme.etaleSheaves_enoughInjectives (X : Scheme.{u}) (Λ : Type r) [Ring Λ]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{max (u + 1) w r} Λ)] :
    EnoughInjectives (Sheaf X.smallEtaleTopology (ModuleCat.{max (u + 1) w r} Λ)) :=
  enoughInjectives_sheaf_moduleCat.{u + 1, u, w, r} _ Λ

/-- Sheaves of modules on the small pro-étale site of a scheme have enough injectives. -/
instance Scheme.proetaleSheaves_enoughInjectives (X : Scheme.{u}) (Λ : Type r) [Ring Λ]
    [HasSheafify (Scheme.ProEt.topology X) (ModuleCat.{max (u + 1) w r} Λ)] :
    EnoughInjectives (Sheaf (Scheme.ProEt.topology X) (ModuleCat.{max (u + 1) w r} Λ)) :=
  enoughInjectives_sheaf_moduleCat.{u + 1, u, w, r} _ Λ

end AlgebraicGeometry
