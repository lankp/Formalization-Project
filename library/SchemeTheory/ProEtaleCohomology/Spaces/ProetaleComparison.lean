/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProetaleComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Preliminaries.Tags.StacksAttribute

/-!
# The small étale and small pro-étale sites of a scheme, and the functors between them

The small étale site of a scheme sits inside its small pro-étale site: an étale morphism is
weakly étale, so an étale `X`-scheme is a pro-étale object of `X`.  The small pro-étale site
also moves along a morphism of schemes, by base change.  This file constructs those two
functors, shows that both are continuous, and provides the sheafification and
homological-algebra instances in which the comparison of étale and pro-étale sheaf categories
is phrased.

Both sites are Mathlib's: `AlgebraicGeometry.Scheme.Etale` with
`AlgebraicGeometry.Scheme.smallEtaleTopology`, and `AlgebraicGeometry.Scheme.ProEt` with
`AlgebraicGeometry.Scheme.ProEt.topology`.

## Main results

* `AlgebraicGeometry.hasSheafify_moduleCat`: module-valued presheaves on any site have a
  sheafification once the module universe dominates the universes of the site and of the
  coefficient ring.
* `AlgebraicGeometry.Scheme.etaleSheaves_enoughInjectives` and
  `AlgebraicGeometry.Scheme.proetaleSheaves_enoughInjectives`: both sheaf categories have
  enough injectives, so the two derived categories and the derived functors between them
  exist.

## Implementation notes

Both continuous functors are instances of one argument, isolated as
`CategoryTheory.isContinuous_of_restrictedTopology`: a functor `u : C ⥤ D` between sites
carrying topologies restricted along `gC : C ⥤ E` and `gD : D ⥤ F` is continuous as soon as it
is representably flat and `u ⋙ gD = gC ⋙ v` for a cover-preserving `v : E ⥤ F`.  In both
applications `gC` and `gD` are the forgetful functors of the small sites, the identity
`u ⋙ gD = gC ⋙ v` holds by `rfl`, and `v` is the identity of `Over X` (for the inclusion,
where the content is that the big étale topology is coarser than the big pro-étale one) or
`CategoryTheory.Over.pullback` (for pro-étale base change, where cover preservation is
Mathlib's `CategoryTheory.GrothendieckTopology.coverPreserving_overPullback`).  So no cover of
a small site is ever manipulated directly.

The coefficient ring of the module categories has a universe `r` of its own, independent of
the universe `u` of the scheme, and the module sections live in `max (u + 1) w r` for an
arbitrary `w`: the small étale and small pro-étale categories have their objects in
`Type (u + 1)` and their morphisms in `Type u`, so `max (u + 1) w r` is the general module
universe in which both sites are essentially small.  That is exactly the hypothesis under
which `AlgebraicGeometry.hasSheafify_moduleCat` and the Grothendieck-category argument for
enough injectives apply.

## References

* [Stacks Project, Tag 099S](https://stacks.math.columbia.edu/tag/099S)
* [Stacks Project, Tag 09B1](https://stacks.math.columbia.edu/tag/09B1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MorphismProperty

universe u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ u w r

namespace CategoryTheory

/-! ### Continuity of a functor between restricted topologies -/

/-- Localizing a topology at an object is monotone. -/
public theorem GrothendieckTopology.over_mono {C : Type u₁} [Category.{v₁} C]
    {J K : GrothendieckTopology C} (h : J ≤ K) (X : C) : J.over X ≤ K.over X :=
  fun _ _ hS => h _ hS

end CategoryTheory

namespace AlgebraicGeometry

/-! ### The two small topologies as restricted topologies -/

/-- The forgetful functor from the small étale category to `X`-schemes is locally cover dense
for the big étale topology localized at `X`. -/
public instance Scheme.Etale.forget_locallyCoverDense (X : Scheme.{u}) :
    (Scheme.Etale.forget X).LocallyCoverDense (Scheme.etaleTopology.over X) := by
  have : MorphismProperty.RespectsIso (@Etale : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : MorphismProperty.IsStableUnderComposition (@Etale : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  exact Scheme.locallyCoverDense_of_le X (le_refl (@Etale : MorphismProperty Scheme.{u}))

/-! ### Sheafification of module-valued presheaves -/

/-- Sheafification of presheaves of modules exists on any site, with the coefficient ring and
the module sections in universes independent of the site. -/
public instance hasSheafify_moduleCat {C : Type u₁} [Category.{v₁} C]
    (J : GrothendieckTopology C) (R : Type r) [Ring R] :
    HasSheafify J (ModuleCat.{max u₁ v₁ w r} R) := by
  let : PreservesColimitsOfSize.{max u₁ v₁ w r, max u₁ v₁ w r}
      (forget₂ (ModuleCat.{max u₁ v₁ w r} R) AddCommGrpCat.{max u₁ v₁ w r}) :=
    ModuleCat.forget₂PreservesColimitsOfSize.{max u₁ v₁ w r, r, max u₁ v₁ w r,
      max u₁ v₁ w r} R
  let : PreservesFilteredColimits (forget (ModuleCat.{max u₁ v₁ w r} R)) :=
    comp_preservesFilteredColimits.{max u₁ v₁ w r, max u₁ v₁ w r}
      (forget₂ (ModuleCat.{max u₁ v₁ w r} R) AddCommGrpCat.{max u₁ v₁ w r})
      (forget AddCommGrpCat.{max u₁ v₁ w r})
  let : PreservesFilteredColimitsOfSize.{max u₁ v₁, max u₁ v₁}
      (forget (ModuleCat.{max u₁ v₁ w r} R)) :=
    preservesFilteredColimitsOfSize_shrink.{max u₁ v₁, max u₁ v₁ w r, max u₁ v₁,
      max u₁ v₁ w r} _
  infer_instance

/-! ### Inverse and direct image of sheaves of modules -/

variable (X : Scheme.{u}) (Λ : Type r) [Ring Λ]
  [HasSheafify X.smallEtaleTopology (ModuleCat.{max (u + 1) w r} Λ)]
  [HasSheafify (Scheme.ProEt.topology X) (ModuleCat.{max (u + 1) w r} Λ)]

/-! ### Enough injectives and additivity -/

/-- The module category remains Grothendieck when its carrier universe is larger than the
coefficient-ring universe. -/
private theorem moduleCat_isGrothendieckAbelian (Λ : Type r) [Ring Λ] :
    IsGrothendieckAbelian.{max w r} (ModuleCat.{max w r} Λ) := by
  let : AB5 (ModuleCat.{max w r} Λ) :=
    { ofShape J _ _ :=
        HasExactColimitsOfShape.domain_of_functor J
          (forget₂ (ModuleCat.{max w r} Λ) AddCommGrpCat) }
  exact {}

/-- Module sheaves on the small étale site have enough injectives. -/
public instance Scheme.etaleSheaves_enoughInjectives (X : Scheme.{u})
    (Λ : Type r) [Ring Λ]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{max (u + 1) w r} Λ)] :
    EnoughInjectives
      (Sheaf X.smallEtaleTopology (ModuleCat.{max (u + 1) w r} Λ)) := by
  let : IsGrothendieckAbelian.{max (u + 1) w r}
      (ModuleCat.{max (u + 1) w r} Λ) :=
    moduleCat_isGrothendieckAbelian.{max (u + 1) w, r} Λ
  let : EssentiallySmall.{max (u + 1) w r} X.Etale := inferInstance
  let e := equivSmallModel.{max (u + 1) w r} X.Etale
  let : HasSheafify (e.inverse.inducedTopology X.smallEtaleTopology)
      (ModuleCat.{max (u + 1) w r} Λ) := by
    let : e.symm.inverse.IsDenseSubsite X.smallEtaleTopology
        (e.inverse.inducedTopology X.smallEtaleTopology) :=
      inferInstanceAs (e.functor.IsDenseSubsite X.smallEtaleTopology
        (e.inverse.inducedTopology X.smallEtaleTopology))
    exact e.symm.hasSheafify _ X.smallEtaleTopology _
  let : IsGrothendieckAbelian.{max (u + 1) w r}
      (Sheaf X.smallEtaleTopology (ModuleCat.{max (u + 1) w r} Λ)) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
  exact IsGrothendieckAbelian.enoughInjectives

/-- Module sheaves on the small pro-étale site have enough injectives. -/
public instance Scheme.proetaleSheaves_enoughInjectives (X : Scheme.{u})
    (Λ : Type r) [Ring Λ]
    [HasSheafify (Scheme.ProEt.topology X) (ModuleCat.{max (u + 1) w r} Λ)] :
    EnoughInjectives
      (Sheaf (Scheme.ProEt.topology X) (ModuleCat.{max (u + 1) w r} Λ)) := by
  let : IsGrothendieckAbelian.{max (u + 1) w r}
      (ModuleCat.{max (u + 1) w r} Λ) :=
    moduleCat_isGrothendieckAbelian.{max (u + 1) w, r} Λ
  let : EssentiallySmall.{max (u + 1) w r} X.ProEt := inferInstance
  let e := equivSmallModel.{max (u + 1) w r} X.ProEt
  let : HasSheafify (e.inverse.inducedTopology (Scheme.ProEt.topology X))
      (ModuleCat.{max (u + 1) w r} Λ) := by
    let : e.symm.inverse.IsDenseSubsite (Scheme.ProEt.topology X)
        (e.inverse.inducedTopology (Scheme.ProEt.topology X)) :=
      inferInstanceAs (e.functor.IsDenseSubsite (Scheme.ProEt.topology X)
        (e.inverse.inducedTopology (Scheme.ProEt.topology X)))
    exact e.symm.hasSheafify _ (Scheme.ProEt.topology X) _
  let : IsGrothendieckAbelian.{max (u + 1) w r}
      (Sheaf (Scheme.ProEt.topology X) (ModuleCat.{max (u + 1) w r} Λ)) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
  exact IsGrothendieckAbelian.enoughInjectives

end AlgebraicGeometry

end
