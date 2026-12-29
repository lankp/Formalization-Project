/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/SmallEtaleModuleDerivedFunctors.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import SchemeTheory.EtaleCohomology.BaseChangeContinuous
public import SchemeTheory.EtaleCohomology.ExtensionByZero.Basic

/-!
# Sheaves of modules on the small étale site and their derived functors

Fix a ring `Λ`.  Sheaves of `Λ`-modules on the small étale site of a scheme `X` form a
Grothendieck abelian category, hence one with enough injectives and a derived category.  This
file records that category together with the four functors between such categories that
cohomology with compact support is built from — direct image `f_*` along an arbitrary morphism
of schemes, restriction `j^{-1}` and extension by zero `j_!` along an étale morphism, and
global sections `Γ` — and the bounded below right derived functor of each.

## Implementation notes

Coefficients are `ModuleCat.{max (u + 1) r} Λ` for a scheme universe `u` and a ring universe
`r`.  The cutoff `u + 1` is forced twice: the objects of the small étale site of a scheme in
`Scheme.{u}` live in `Type (u + 1)`, so the coefficient category has to receive the colimits
computing the left Kan extension that defines `j_!`, and it has to be large enough for the site
to be essentially small in it.  The instances on the coefficient category itself are stated for
an arbitrary coefficient universe `s` in which `Λ` is small, so that they apply at the chosen
cutoff with no further hypothesis.

Extension by zero is the sheafified left Kan extension along composition with the étale
morphism, i.e. Mathlib's `CategoryTheory.Functor.sheafPullbackConstruction.sheafPullback`, and
restriction is literally precomposition with that functor of sites; the two are adjoint.  Both
site functors are continuous, which is
`DCAG.EtaleCohomology.smallEtaleBaseChange_isContinuous` for base change and
`AlgebraicGeometry.Scheme.Etale.smallEtaleCompose_isContinuous` for composition with an étale
morphism.

Global sections are Mathlib's `CategoryTheory.Sheaf.Γ`, the right adjoint of the constant sheaf
functor; it exists because the small étale site of `X` has a terminal object, namely `X` itself,
and on that site it is the functor of sections over `X`.

The derived functors are the bounded below ones, obtained from injective resolutions by
`CategoryTheory.Functor.rightDerivedFunctorPlus`.  The derived category used throughout is the
one of `CategoryTheory.HasDerivedCategory.standard`, made a local instance as elsewhere in this
development.

## References

* [Stacks Project, Tag 03S3](https://stacks.math.columbia.edu/tag/03S3)
* [Stacks Project, Tag 079B](https://stacks.math.columbia.edu/tag/079B)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

attribute [local instance] HasDerivedCategory.standard

universe t u r s

namespace DCAG.EtaleCohomology

section Coefficients

variable (Λ : Type r) [Ring Λ]

/-- Modules in a universe in which the ring is small have limits of every size that universe
accommodates.  This is Mathlib's `ModuleCat.hasLimitsOfSize`, which is not an instance. -/
theorem moduleCat_hasLimitsOfSize [UnivLE.{u, s}] :
    HasLimitsOfSize.{t, u} (ModuleCat.{s} Λ) :=
  ModuleCat.hasLimitsOfSize

attribute [local instance] moduleCat_hasLimitsOfSize

/-- Modules over a ring satisfy Grothendieck's axiom AB5 in any universe: filtered colimits are
computed on underlying abelian groups, where they are exact. -/
instance moduleCat_ab5 : AB5 (ModuleCat.{s} Λ) where
  ofShape J _ _ := by
    let : PreservesColimits (forget₂ (ModuleCat.{s} Λ) AddCommGrpCat.{s}) :=
      ModuleCat.forget₂PreservesColimitsOfSize.{s, r, s, s} Λ
    exact HasExactColimitsOfShape.domain_of_functor J
      (forget₂ (ModuleCat.{s} Λ) AddCommGrpCat.{s})

/-- Modules over a ring form a Grothendieck abelian category in any universe in which the ring
is small: the category satisfies AB5 and a shrunk copy of the ring is a separator. -/
instance moduleCat_isGrothendieckAbelian [Small.{s} Λ] :
    IsGrothendieckAbelian.{s} (ModuleCat.{s} Λ) where

/-- Module-valued presheaves on a small site can be sheafified, the coefficient category having
all the limits and colimits that the plus construction uses. -/
instance moduleCat_hasSheafify {C : Type s} [SmallCategory C] (J : GrothendieckTopology C)
    [Small.{s} Λ] : HasSheafify J (ModuleCat.{s} Λ) := by
  let : PreservesColimits (forget₂ (ModuleCat.{s} Λ) AddCommGrpCat.{s}) :=
    ModuleCat.forget₂PreservesColimitsOfSize.{s, r, s, s} Λ
  let : PreservesFilteredColimits (forget (ModuleCat.{s} Λ)) :=
    comp_preservesFilteredColimits
      (forget₂ (ModuleCat.{s} Λ) AddCommGrpCat) (forget AddCommGrpCat)
  exact HasSheafify.mk' _ _ (plusPlusAdjunction J (ModuleCat.{s} Λ))

end Coefficients

section Category

variable (Λ : Type r) [Ring Λ] (X : Scheme.{u})

attribute [local instance] moduleCat_hasLimitsOfSize

/-- Module-valued presheaves on the small étale site can be sheafified, by transport from a
small model of the site. -/
instance etaleModules_hasSheafify :
    HasSheafify X.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ) :=
  hasSheafifyEssentiallySmallSite.{_, _, _, _, max (u + 1) r} _ _

end Category

end DCAG.EtaleCohomology

end
