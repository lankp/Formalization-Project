/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/OpenImmersion/DerivedRestrictAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.DerivedCategories.DerivedGlobalSections
public import Preliminaries.DerivedCategories.DerivedTildeEquivalence.DerivedAdjunction
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint

/-!
# The derived adjunction `j^* ⊣ Rj_*` along an open immersion

Let `j : X ⟶ Y` be an open immersion of schemes. Restriction along `j` is exact and induces
`j^* : D(𝒪_Y) ⥤ D(𝒪_X)`. It is left adjoint to `Rj_*`, for every choice of the two derived
categories, and so are the restrictions of the two functors to full subcategories that they
preserve.

## Main definitions

* `DCAG.Duality.OpenImmersion.derivedRestrict`: the functor `j^* : D(𝒪_Y) ⥤ D(𝒪_X)`.
* `DCAG.Duality.OpenImmersion.derivedRestrictPushforwardAdjunction`: the adjunction `j^* ⊣ Rj_*`.
* `DCAG.Duality.OpenImmersion.liftDerivedRestrictPushforwardAdjunction`: the adjunction between full
  subcategories.

## References

* [Stacks Project, Tag 079Q](https://stacks.math.columbia.edu/tag/079Q)
* [Stacks Project, Tag 08DF](https://stacks.math.columbia.edu/tag/08DF)
* [Stacks Project, Tag 09IS](https://stacks.math.columbia.edu/tag/09IS)
* [Stacks Project, Tag 0A9A](https://stacks.math.columbia.edu/tag/0A9A)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe w u

namespace DCAG.Duality.OpenImmersion

section

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
  [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w} Y.Modules]

/-- The functor `j^* : D(𝒪_Y) ⥤ D(𝒪_X)` induced by restriction along an open immersion. -/
abbrev derivedRestrict : DerivedCategory Y.Modules ⥤ DerivedCategory X.Modules :=
  (Scheme.Modules.restrictFunctor j).mapDerivedCategory

/-- The adjunction `j^* ⊣ Rj_*` along an open immersion of schemes. -/
def derivedRestrictPushforwardAdjunction :
    derivedRestrict j ⊣ DCAG.Duality.derivedPushforward j :=
  DCAG.SmallDerivedCategory.derivedAdjunction (Scheme.Modules.restrictAdjunction j)
    (Iso.refl _)
    ((DCAG.Duality.homotopyPushforward j).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)))
    (AlgebraicGeometry.Scheme.Modules.exists_quasiIso_isKInjective X)

/-- `j^* : D(𝒪_Y) ⥤ D(𝒪_X)` is a left adjoint. -/
instance isLeftAdjoint_derivedRestrict : (derivedRestrict j).IsLeftAdjoint :=
  (derivedRestrictPushforwardAdjunction j).isLeftAdjoint

/-- `Rj_* : D(𝒪_X) ⥤ D(𝒪_Y)` is a right adjoint. -/
instance isRightAdjoint_derivedPushforward :
    (DCAG.Duality.derivedPushforward j).IsRightAdjoint :=
  (derivedRestrictPushforwardAdjunction j).isRightAdjoint

end

/-! ### The adjunction between full subcategories -/

section Subcategories

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
  [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w} Y.Modules]
  (A : ObjectProperty (DerivedCategory Y.Modules))
  (B : ObjectProperty (DerivedCategory X.Modules))
  (hres : ∀ K : A.FullSubcategory, B ((derivedRestrict j).obj K.obj))
  (hpush : ∀ L : B.FullSubcategory,
    A ((DCAG.Duality.derivedPushforward j).obj L.obj))

/-- The functor `A ⥤ B` induced by `j^*`, for full subcategories `A` of `D(𝒪_Y)` and `B` of `D(𝒪_X)`
with `j^* A ⊆ B`. -/
abbrev liftDerivedRestrict : A.FullSubcategory ⥤ B.FullSubcategory :=
  B.lift (A.ι ⋙ derivedRestrict j) hres

/-- The functor `B ⥤ A` induced by `Rj_*`, for full subcategories `A` of `D(𝒪_Y)` and `B` of
`D(𝒪_X)` with `Rj_* B ⊆ A`. -/
abbrev liftDerivedPushforward : B.FullSubcategory ⥤ A.FullSubcategory :=
  A.lift (B.ι ⋙ DCAG.Duality.derivedPushforward j) hpush

/-- The adjunction between the functors induced by `j^*` and `Rj_*` on full subcategories that they
preserve. -/
def liftDerivedRestrictPushforwardAdjunction :
    liftDerivedRestrict j A B hres ⊣ liftDerivedPushforward j A B hpush :=
  Adjunction.restrictFullyFaithful (derivedRestrictPushforwardAdjunction j) A.fullyFaithfulι
    B.fullyFaithfulι (B.liftCompιIso (A.ι ⋙ derivedRestrict j) hres).symm
    (A.liftCompιIso (B.ι ⋙ DCAG.Duality.derivedPushforward j) hpush).symm

end Subcategories

end DCAG.Duality.OpenImmersion

end
