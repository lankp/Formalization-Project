/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/DerivedPullbackCompositionPullbackData.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DerivedPullbackComposition
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DerivedPullbackTriangulated
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RelativelyPerfect
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationComposition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.DerivedPullbackData
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.InverseSystemSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.PseudoCoherentPullbackRepresentable
public import Preliminaries.Categories.PullbackData.LimitHomSystem
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# The derived pullbacks of algebraic spaces as a system of pullback functors

A `AlgebraicGeometry.Space.DerivedPullbackComposition` has isomorphisms `Lf^* ∘ Lg^* ≅ L(g ∘ f)^*`
and `L(id)^* ≅ id` with their coherences. It is the same as a coherent `CategoryTheory.PullbackData`
on the category of algebraic spaces with fibre `D(𝒪_X)` over `X`.

## Main definitions

* `AlgebraicGeometry.Space.DerivedPullbackComposition.toPullbackData`: the pullback data.

## Main results

* `AlgebraicGeometry.Space.DerivedPullbackComposition.isCoherent_toPullbackData`: they are coherent.

## References

* [Stacks Project, Tag 0DKU](https://stacks.math.columbia.edu/tag/0DKU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u v

attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (B S hS) in
/-- The derived categories of modules on the algebraic spaces over `S`, as a family. -/
abbrev derivedToposModules (X : AlgebraicSpaces B S hS) :=
  @DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
    _ _ (HasDerivedCategory.standard _)

namespace DerivedPullbackComposition

variable (P : DerivedPullbackComposition B S hS)

/-- The derived pullbacks of algebraic spaces as pullback data. The fibre over `X` is `D(𝒪_X)`, and
the pullback along `f` is `Lf^*`. -/
def toPullbackData : PullbackData (AlgebraicSpaces B S hS) (derivedToposModules B S hS) where
  pull f := smallEtaleDerivedModulePullback B S hS f
  idIso X := P.idIso X
  compIso f g := (P.iso f g (f ≫ g) rfl).symm

/-- The pullback along `f` is additive. -/
instance additive_toPullbackData_pull {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (P.toPullbackData.pull f).Additive :=
  inferInstanceAs (smallEtaleDerivedModulePullback B S hS f).Additive

/-- The pullback along `f` commutes with the shift. -/
instance commShiftToPullbackDataPull {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (P.toPullbackData.pull f).CommShift ℤ :=
  inferInstanceAs ((smallEtaleDerivedModulePullback B S hS f).CommShift ℤ)

/-- The pullback along `f` is a triangulated functor. -/
instance isTriangulated_toPullbackData_pull {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (P.toPullbackData.pull f).IsTriangulated :=
  inferInstanceAs (smallEtaleDerivedModulePullback B S hS f).IsTriangulated

/-- The isomorphism of the pullback data for a composite is the inverse of that of the derived
pullbacks. -/
theorem triangle_toPullbackData {X Y Z : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y ⟶ Z}
    {k : X ⟶ Z} (h : f ≫ g = k) :
    P.toPullbackData.triangle h = (P.iso f g k h).symm := by
  subst h
  exact P.toPullbackData.triangle_rfl f g

/-- The pullback data are coherent. -/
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
