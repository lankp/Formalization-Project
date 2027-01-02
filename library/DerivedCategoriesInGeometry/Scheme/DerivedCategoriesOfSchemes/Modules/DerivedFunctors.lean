/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.ShiftLemmas
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.DerivedFunctors.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.DerivedFunctors.PullbackTensor
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.AlongAnIsomorphism
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionUnitCoherence
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparisonCommShift
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionCommShift
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.OnARingedSpace
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalDerivedTensorCommShiftTwo

/-!
# The derived functors of modules on schemes and their shifts

For a morphism `f : X ⟶ Y` of schemes, the derived pullback, the derived direct image and the
derived tensor product on the derived categories of all modules, with the isomorphisms
$\mathbf Lf^* \mathbf Lg^* \cong \mathbf L(f ≫ g)^*$,
$\mathbf Rg_* \mathbf Rf_* \cong \mathbf R(f ≫ g)_*$ and
$\mathbf Lf^*(K \otimes^{\mathbf L} L) \cong \mathbf Lf^*K \otimes^{\mathbf L} \mathbf Lf^*L$ of
AxiomMath, each compatible with the shifts.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.derivedPullbackFactorIso`,
  `AlgebraicGeometry.Scheme.Modules.derivedPushforwardFactorIso`: the isomorphisms for a
  factorization `f ≫ g = h`.
* `AlgebraicGeometry.Scheme.Modules.derivedUnitIso`,
  `AlgebraicGeometry.Scheme.Modules.derivedCounitIso`: the unit and the counit of
  $\mathbf Lf^* \dashv \mathbf Rf_*$ for an isomorphism `f`.

## References

* [Stacks Project, Tags 079U, 079W, 0D5S, 0D5T](https://stacks.math.columbia.edu)
-/

@[expose] public section

open CategoryTheory

open scoped Prod

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {X Y Z : Scheme.{u}}

/-! ### The modules -/

/-- The modules on a scheme, spelled as in AxiomMath's files on ringed spaces; this is Mathlib's
`AlgebraicGeometry.Scheme.Modules`.  An abbreviation, so that both spellings are found by
unification. -/
abbrev Sheaves (X : Scheme.{u}) : Type (u + 1) :=
  SheafOfModules.{u} (structureSheafRing X.toRingedSpace)

/-! ### The adjunction -/

/-- The adjunction $\mathbf Lf^* \dashv \mathbf Rf_*$ (AxiomMath, Stacks 079W). -/
def derivedPullbackPushforwardAdjunction (f : X ⟶ Y) :
    derivedPullback f ⊣ derivedPushforward f :=
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f.toLRSHom.toShHom

instance instCommShiftDerivedPullbackPushforwardAdjunction (f : X ⟶ Y) :
    (derivedPullbackPushforwardAdjunction f).CommShift ℤ :=
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction_commShift
    f.toLRSHom.toShHom

/-! ### Composition -/

/-- The isomorphism $\mathbf Lf^* \mathbf Lg^* \cong \mathbf L(f ≫ g)^*$ (AxiomMath, Stacks
0D5S). -/
def derivedPullbackCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    derivedPullback g ⋙ derivedPullback f ≅ derivedPullback (f ≫ g) :=
  DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical f.toLRSHom.toShHom
    g.toLRSHom.toShHom

instance instCommShiftDerivedPullbackCompIsoHom (f : X ⟶ Y) (g : Y ⟶ Z) :
    NatTrans.CommShift (derivedPullbackCompIso f g).hom ℤ :=
  DCAG.UnitPullbackComposition.commShift_derivedPullbackCompIsoCanonical_hom
    f.toLRSHom.toShHom g.toLRSHom.toShHom

/-- The isomorphism $\mathbf Lf^* \mathbf Lg^* \cong \mathbf Lh^*$ for a factorization
`f ≫ g = h` (AxiomMath, Stacks 0D5S). -/
def derivedPullbackFactorIso (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (w : f ≫ g = h) :
    derivedPullback g ⋙ derivedPullback f ≅ derivedPullback h :=
  derivedPullbackCompIso f g ≪≫ eqToIso (congrArg derivedPullback w)

instance instCommShiftDerivedPullbackFactorIsoHom (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    (w : f ≫ g = h) : NatTrans.CommShift (derivedPullbackFactorIso f g h w).hom ℤ := by
  subst w
  have e : (derivedPullbackFactorIso f g (f ≫ g) rfl).hom = (derivedPullbackCompIso f g).hom :=
    Category.comp_id _
  rw [e]
  infer_instance

/-- The isomorphism $\mathbf Rg_* \mathbf Rf_* \cong \mathbf Rh_*$ for a factorization
`f ≫ g = h`, the conjugate of `derivedPullbackFactorIso` (Stacks 0D5T). -/
def derivedPushforwardFactorIso (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (w : f ≫ g = h) :
    derivedPushforward f ⋙ derivedPushforward g ≅ derivedPushforward h :=
  conjugateIsoEquiv ((derivedPullbackPushforwardAdjunction g).comp
    (derivedPullbackPushforwardAdjunction f)) (derivedPullbackPushforwardAdjunction h)
      (derivedPullbackFactorIso f g h w).symm

instance instCommShiftDerivedPushforwardFactorIsoHom (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    (w : f ≫ g = h) : NatTrans.CommShift (derivedPushforwardFactorIso f g h w).hom ℤ :=
  DCAG.Mates.commShift_conjugateEquiv _ _ (derivedPullbackFactorIso f g h w).inv

/-! ### Isomorphisms of schemes -/

instance instIsEquivalenceDerivedPullback (e : X ⟶ Y) [IsIso e] :
    (derivedPullback e).IsEquivalence :=
  (DCAG.Cohomology.DerivedPullbackAlongIso.derivedPullbackEquivalence
    ((Scheme.forgetToLocallyRingedSpace ⋙ LocallyRingedSpace.forgetToSheafedSpace).mapIso
      (asIso e))).isEquivalence_functor

/-- For an isomorphism `e`, the unit $K \cong \mathbf Re_*\mathbf Le^*K$. -/
def derivedUnitIso (e : X ⟶ Y) [IsIso e] :
    𝟭 (DerivedCategory Y.Modules) ≅ derivedPullback e ⋙ derivedPushforward e :=
  asIso (derivedPullbackPushforwardAdjunction e).unit

instance instCommShiftDerivedUnitIsoHom (e : X ⟶ Y) [IsIso e] :
    NatTrans.CommShift (derivedUnitIso e).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift (derivedPullbackPushforwardAdjunction e).unit ℤ)

/-- For an isomorphism `e`, the counit $\mathbf Le^*\mathbf Re_*K \cong K$. -/
def derivedCounitIso (e : X ⟶ Y) [IsIso e] :
    derivedPushforward e ⋙ derivedPullback e ≅ 𝟭 (DerivedCategory X.Modules) :=
  have := (derivedPullbackPushforwardAdjunction e).isEquivalence_right_of_isEquivalence_left
  asIso (derivedPullbackPushforwardAdjunction e).counit

end AlgebraicGeometry.Scheme.Modules
