/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/LongExactSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Continuous
public import Preliminaries.Categories.Abelian.DeltaFunctor.Transport
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardRightExact
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import SchemeTheory.LimitsOfSchemes.DerivedFunctorAdditive

/-!
# The long exact sequence of higher direct images

Let `u : D ⥤ C` be a continuous functor of sites, which defines a direct image `f_*` of sheaves with
values in an abelian category. The higher direct images `R^q f_*` form a universal `δ`-functor. So a
short exact sequence of sheaves on `C` has a long exact sequence of higher direct images, natural in
the sequence.

A choice of derived categories is an argument of the statements.

## Main definitions

* `DCAG.Cohomology.HigherDirectImageDelta.higherDirectImage`: the functor `R^q f_*`.
* `DCAG.Cohomology.HigherDirectImageDelta.higherDirectImageDeltaFunctor`: the `δ`-functor of higher
  direct images.

## Main results

* `DCAG.Cohomology.HigherDirectImageDelta.isUniversal_higherDirectImageDeltaFunctor`: this
  `δ`-functor is universal.

## References

* [Stacks Project, Tag 071F](https://stacks.math.columbia.edu/tag/071F)
* [Stacks Project, Tag 010T](https://stacks.math.columbia.edu/tag/010T)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Cohomology.HigherDirectImageDelta

universe v₁ u₁ v₂ u₂ w₁ w₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (J : GrothendieckTopology D) (K : GrothendieckTopology C)
  (A : Type*) [Category* A] [Abelian A] [HasSheafify J A] [HasSheafify K A]
  (u : D ⥤ C) [u.IsContinuous J K]

/-- The `q`-th higher direct image `R^q f_*` along a continuous functor. -/
@[ega "0 12.2.1", sga "4 V 5.0" "special case"]
def higherDirectImage [EnoughInjectives (Sheaf K A)] (q : ℕ) : Sheaf K A ⥤ Sheaf J A :=
  (u.sheafPushforwardContinuous A J K).rightDerived q

variable [EnoughInjectives (Sheaf K A)]

/-- The higher direct images are additive. -/
instance additive_higherDirectImage (q : ℕ) : (higherDirectImage J K A u q).Additive :=
  inferInstanceAs ((u.sheafPushforwardContinuous A J K).rightDerived q).Additive

/-- The higher direct images of an injective sheaf vanish in positive degrees. -/
theorem isZero_higherDirectImage_succ_injective (q : ℕ) (I : Sheaf K A) [Injective I] :
    IsZero ((higherDirectImage J K A u (q + 1)).obj I) :=
  Functor.isZero_rightDerived_obj_injective_succ (u.sheafPushforwardContinuous A J K) q I

section Delta

variable [HasDerivedCategory.{w₁} (Sheaf K A)] [HasDerivedCategory.{w₂} (Sheaf J A)]

/-- The higher direct images, as a `δ`-functor. -/
@[ega "0 12.2.1" "partial"]
def higherDirectImageDeltaFunctor : DeltaFunctor (Sheaf K A) (Sheaf J A) :=
  DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives
    (u.sheafPushforwardContinuous A J K)

/-- The `δ`-functor of higher direct images is `R^q f_*` in degree `q`. -/
@[simp]
theorem higherDirectImageDeltaFunctor_functor (q : ℕ) :
    (higherDirectImageDeltaFunctor J K A u).functor q = higherDirectImage J K A u q :=
  rfl

/-- The `δ`-functor of higher direct images is universal. -/
@[ega "0 12.2.1" "more general"]
instance isUniversal_higherDirectImageDeltaFunctor :
    (higherDirectImageDeltaFunctor J K A u).IsUniversal :=
  DeltaFunctor.isUniversal_of_isZero_injective _ fun q I _ ↦
    isZero_higherDirectImage_succ_injective J K A u q I

end Delta

end DCAG.Cohomology.HigherDirectImageDelta

end
