/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/QuasiCoherentPushforwardAdjoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.KInjective.Enlargement
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.DerivedCategories.BrownRepresentability
public import Preliminaries.Injectives.KInjective.FunctorialResolution

/-!
# The derived direct image on complexes with quasi-coherent cohomology

## Main definitions

* `DCAG.Duality.derivedPushforward`: the functor `Rf_* : D(𝒪_X) ⥤ D(𝒪_Y)` of a morphism of schemes.
* `DCAG.Duality.quasiCoherentDerivedCategory`: the full subcategory `D_QCoh(𝒪_X)` of `D(𝒪_X)` of the
  complexes with quasi-coherent cohomology.
* `DCAG.Duality.quasiCoherentDerivedPushforward`: the functor `D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`, if `Rf_*`
  preserves quasi-coherent cohomology.

## Main results

* `DCAG.Duality.hasRightDerivedFunctor_of_isGrothendieckAbelian`: every functor on `K(A)` has a
  right derived functor if `A` is a Grothendieck category.
* `DCAG.Duality.isLeftAdjoint_quasiCoherentDerivedPushforward`: the functor
  `D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` has a right adjoint if it is exact and commutes with direct sums and
  `D_QCoh(𝒪_X)` is compactly generated.

## Implementation notes

The morphisms of the derived categories lie in a free universe `w`. Direct sums in `D_QCoh(𝒪_X)`
exist for `w = u`, not for `HasDerivedCategory.standard`.

## References

* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
* [Stacks Project, Tag 0A8G](https://stacks.math.columbia.edu/tag/0A8G)
* [Amnon Neeman, *The Grothendieck duality theorem via Bousfield's techniques and Brown
  representability*, Example 4.2][Neeman-Grothendieck]
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
  Opposite

universe w v u v' u'

namespace DCAG.Duality

/-! ### Total right derived functors in a Grothendieck abelian category -/

/-- Every functor on the homotopy category of complexes in a Grothendieck category has a right
derived functor with respect to the quasi-isomorphisms ([Stacks, Tag 070K], [Stacks, Tag 079P]). -/
theorem hasRightDerivedFunctor_of_isGrothendieckAbelian
    {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{v} A]
    {H : Type u'} [Category.{v'} H] (F : HomotopyCategory A (ComplexShape.up ℤ) ⥤ H) :
    F.HasRightDerivedFunctor (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) := by
  have := (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{v,
    v', v, u, u', u} F
      (DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian A)).1
  infer_instance

/-! ### The quasi-coherent derived category of a scheme -/

section

variable (Z : Scheme.{u}) [HasDerivedCategory.{w} Z.Modules]

/-- The full subcategory `D_QCoh(𝒪_Z)` of `D(𝒪_Z)` of the complexes with quasi-coherent cohomology.
-/
@[sga "6 II 3.7"]
abbrev quasiCoherentDerivedCategory : Type (u + 1) :=
  (DerivedCategoryB.derivedCategoryB
    (A := Z.Modules) (SheafOfModules.isQuasicoherent Z.ringCatSheaf)).FullSubcategory

end

/-! ### Derived direct image of sheaves of modules on schemes -/

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w} Y.Modules]

/-- The functor `K(𝒪_X) ⥤ D(𝒪_Y)` induced by the direct image along `f : X ⟶ Y`. -/
abbrev homotopyPushforward :
    HomotopyCategory X.Modules (ComplexShape.up ℤ) ⥤ DerivedCategory Y.Modules :=
  (Scheme.Modules.pushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

/-- The functor `K(𝒪_X) ⥤ D(𝒪_Y)` induced by the direct image has a right derived functor. -/
instance hasRightDerivedFunctor_homotopyPushforward :
    (homotopyPushforward f).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) :=
  hasRightDerivedFunctor_of_isGrothendieckAbelian _

/-- The derived direct image `Rf_* : D(𝒪_X) ⥤ D(𝒪_Y)` of a morphism of schemes `f : X ⟶ Y`. -/
abbrev derivedPushforward : DerivedCategory X.Modules ⥤ DerivedCategory Y.Modules :=
  (homotopyPushforward f).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))

/-! ### The restriction of `Rf_*` to quasi-coherent cohomology -/

/-- The functor `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`, if `Rf_*` preserves quasi-coherent cohomology.
-/
abbrev quasiCoherentDerivedPushforward
    (hpush : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
      ((DerivedCategory.homologyFunctor Y.Modules i).obj
        ((derivedPushforward f).obj K.obj)).IsQuasicoherent) :
    quasiCoherentDerivedCategory X ⥤ quasiCoherentDerivedCategory Y :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ derivedPushforward f) hpush

/-! ### The right adjoint, from Brown representability -/

/-- Let `f : X ⟶ Y` be a morphism of schemes such that `Rf_*` preserves quasi-coherent cohomology.
If `D_QCoh(𝒪_X)` and `D_QCoh(𝒪_Y)` are triangulated subcategories, `D_QCoh(𝒪_X)` has direct sums and
is generated by compact objects `E i`, and `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` is exact and commutes
with direct sums, then this functor has a right adjoint. This is the formal part of [Stacks, Tag
0A9E]. -/
theorem isLeftAdjoint_quasiCoherentDerivedPushforward
    [(DerivedCategoryB.derivedCategoryB
      (A := X.Modules) (SheafOfModules.isQuasicoherent X.ringCatSheaf)).IsTriangulated]
    [(DerivedCategoryB.derivedCategoryB
      (A := Y.Modules) (SheafOfModules.isQuasicoherent Y.ringCatSheaf)).IsTriangulated]
    [HasCoproducts.{w} (quasiCoherentDerivedCategory X)]
    (hpush : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
      ((DerivedCategory.homologyFunctor Y.Modules i).obj
        ((derivedPushforward f).obj K.obj)).IsQuasicoherent)
    [(quasiCoherentDerivedPushforward f hpush).CommShift ℤ]
    [(quasiCoherentDerivedPushforward f hpush).IsTriangulated]
    [∀ α : Type w, PreservesColimitsOfShape (Discrete α)
      (quasiCoherentDerivedPushforward f hpush)]
    {ι : Type w} (E : ι → quasiCoherentDerivedCategory X)
    [∀ (i : ι) (α : Type w),
      PreservesColimitsOfShape (Discrete α) (preadditiveCoyoneda.obj (op (E i)))]
    (hE : ∀ K : quasiCoherentDerivedCategory X,
      ((ofObj E).shiftClosure ℤ).rightOrthogonal K → IsZero K) :
    (quasiCoherentDerivedPushforward f hpush).IsLeftAdjoint := by
  obtain ⟨_, adj, _, _⟩ :=
    Pretriangulated.exists_isTriangulated_rightAdjoint_of_compactlyGenerated
      (quasiCoherentDerivedPushforward f hpush) E hE
  exact adj.isLeftAdjoint

end DCAG.Duality

end
