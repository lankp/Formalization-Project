/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/DerivedPullbackCompositionPullbackData.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DerivedPullbackTriangulated
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.LiftDifferenceDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.DerivedPullbackPseudofunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.LimitDerivedHom
public import Preliminaries.Categories.PullbackData.LimitHomSystem

/-!
# A pseudofunctoriality datum of derived pullback as a pullback pseudofunctor datum

A `AlgebraicGeometry.Space.DerivedPullbackComposition` carries, for the derived pullback
`Lf^* : D(𝒪_Y) ⥤ D(𝒪_X)` along morphisms of algebraic spaces, the identifications
`Lg^* ⋙ Lf^* ≅ Lk^*` attached to the factorisations `f ≫ g = k`, the identification
`L(𝟙)^* ≅ 𝟭`, and their associativity and unit coherences. This is exactly a coherent
`CategoryTheory.PullbackData` on the category of algebraic spaces, with fibre `D(𝒪_X)` over `X`.
Under this translation, the system of derived homomorphism sets of a relative descent situation
(Stacks 0DKU) is the system of morphism sets of `CategoryTheory.PullbackData.LimitSystem`.

## Main definitions

* `AlgebraicGeometry.Space.DerivedPullbackComposition.toPullbackData`: the pullback pseudofunctor
  datum of a pseudofunctoriality datum of derived pullback.

## Main results

* `AlgebraicGeometry.Space.DerivedPullbackComposition.isCoherent_toPullbackData`: the datum is
  coherent.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u v

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (B S hS) in
/-- The derived category of `𝒪`-modules on an algebraic space, in the spelling of the small étale
ringed topos that derived pullback is built on, as a family indexed by the algebraic spaces over
`S`. -/
abbrev derivedToposModules (X : AlgebraicSpaces B S hS) :=
  @DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
    _ _ (HasDerivedCategory.standard _)

namespace DerivedPullbackComposition

variable (P : DerivedPullbackComposition B S hS)

/-- **A pseudofunctoriality datum of derived pullback, as a pullback pseudofunctor datum** on the
category of algebraic spaces, with fibre `D(𝒪_X)` over `X`: the inverse image along `f` is `Lf^*`,
the unit law is the identification `L(𝟙)^* ≅ 𝟭` and the composition comparison is the inverse of
the identification `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*`. -/
def toPullbackData : PullbackData (AlgebraicSpaces B S hS) (derivedToposModules B S hS) where
  pull f := smallEtaleDerivedModulePullback B S hS f
  idIso X := P.idIso X
  compIso f g := (P.iso f g (f ≫ g) rfl).symm

/-- The inverse image of `P.toPullbackData` along `f` is additive. -/
instance additive_toPullbackData_pull {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (P.toPullbackData.pull f).Additive :=
  inferInstanceAs (smallEtaleDerivedModulePullback B S hS f).Additive

/-- The inverse image of `P.toPullbackData` along `f` commutes with the shift by `ℤ`. -/
instance commShift_toPullbackData_pull {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (P.toPullbackData.pull f).CommShift ℤ :=
  inferInstanceAs ((smallEtaleDerivedModulePullback B S hS f).CommShift ℤ)

/-- The inverse image of `P.toPullbackData` along `f` is a triangulated functor. -/
instance isTriangulated_toPullbackData_pull {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (P.toPullbackData.pull f).IsTriangulated :=
  inferInstanceAs (smallEtaleDerivedModulePullback B S hS f).IsTriangulated

/-- The comparison of the datum attached to a factorisation is the inverse of the identification
of the pseudofunctoriality datum. -/
theorem triangle_toPullbackData {X Y Z : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y ⟶ Z}
    {k : X ⟶ Z} (h : f ≫ g = k) :
    P.toPullbackData.triangle h = (P.iso f g k h).symm := by
  subst h
  exact P.toPullbackData.triangle_rfl f g

/-- **The datum is coherent**: its unit and associativity laws are the coherences of the
pseudofunctoriality datum. -/
theorem isCoherent_toPullbackData : P.toPullbackData.IsCoherent where
  triangle_id {a b} g hk := by
    rw [triangle_toPullbackData, P.iso_id g hk]
    ext M
    rfl
  triangle_comp {a b c d f g p k q r} hk hq hr hkr := by
    rw [triangle_toPullbackData, triangle_toPullbackData, triangle_toPullbackData,
      triangle_toPullbackData]
    ext M
    have key := congrArg Iso.inv (P.iso_assoc f g p q k r hq hk hkr hr M)
    simp only [Iso.trans_inv, Iso.app_inv, Functor.mapIso_inv] at key
    change (P.iso k p r hkr).inv.app M ≫
        (P.iso f g k hk).inv.app ((smallEtaleDerivedModulePullback B S hS p).obj M) =
      (P.iso f q r hr).inv.app M ≫
        (smallEtaleDerivedModulePullback B S hS f).map ((P.iso g p q hq).inv.app M) ≫ 𝟙 _
    rw [Category.comp_id]
    exact key

end DerivedPullbackComposition

end AlgebraicGeometry.Space

end
