/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Mates.ShiftLemmas
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.CohomologyOfModules
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Monoidal.CanonicalDerivedTensorCommShiftTwoField
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.AlongAnIsomorphism
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.CompositionUnitCoherence
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.PullbackTensorComparisonCommShift
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.AdjunctionCommShift
public import StacksFrontier.Topology.Sheaves.Cohomology.TorAmplitude.OnARingedSpace

/-!
# The derived functors of modules on schemes and their shifts

For a morphism `f : X ⟶ Y` of schemes, the derived pullback, the derived direct image and the
derived tensor product on the derived categories of all modules, with the isomorphisms
$\mathbf Lf^* \mathbf Lg^* \cong \mathbf L(f ≫ g)^*$,
$\mathbf Rg_* \mathbf Rf_* \cong \mathbf R(f ≫ g)_*$ and
$\mathbf Lf^*(K \otimes^{\mathbf L} L) \cong \mathbf Lf^*K \otimes^{\mathbf L} \mathbf Lf^*L$ of
AxiomMath, each compatible with the shifts.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.derivedPullback`,
  `AlgebraicGeometry.Scheme.Modules.derivedPushforward`,
  `AlgebraicGeometry.Scheme.Modules.derivedTensor`: the functors.
* `AlgebraicGeometry.Scheme.Modules.derivedPullbackFactorIso`,
  `AlgebraicGeometry.Scheme.Modules.derivedPushforwardFactorIso`: the isomorphisms for a
  factorization `f ≫ g = h`.
* `AlgebraicGeometry.Scheme.Modules.derivedPullbackTensorIso`: the pullback of a tensor product.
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

/-! ### The functors -/

/-- The modules on a scheme, spelled as in AxiomMath's files on ringed spaces; this is Mathlib's
`AlgebraicGeometry.Scheme.Modules`.  An abbreviation, so that both spellings are found by
unification. -/
abbrev Sheaves (X : Scheme.{u}) : Type (u + 1) :=
  SheafOfModules.{u} (structureSheafRing X.toRingedSpace)

/-- The derived pullback $\mathbf Lf^*$ on the derived categories of modules (AxiomMath,
`Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback`, Stacks 079W). An abbreviation,
so that AxiomMath's results on it apply. -/
abbrev derivedPullback (f : X ⟶ Y) : DerivedCategory (Sheaves Y) ⥤ DerivedCategory (Sheaves X) :=
  Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f.toLRSHom.toShHom

/-- The derived direct image $\mathbf Rf_*$ on the derived categories of modules (AxiomMath,
`Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward`, Stacks 079W). An
abbreviation, so that AxiomMath's results on it apply. -/
abbrev derivedPushforward (f : X ⟶ Y) : DerivedCategory (Sheaves X) ⥤ DerivedCategory (Sheaves Y) :=
  Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f.toLRSHom.toShHom

/-- The derived tensor product on the derived category of modules (AxiomMath,
`Stacks.Cohomology.TorAmplitude.derTensor`, Stacks 06YU). An abbreviation, so that AxiomMath's
results on it apply. -/
abbrev derivedTensor (X : Scheme.{u}) :
    DerivedCategory (Sheaves X) ⥤ DerivedCategory (Sheaves X) ⥤ DerivedCategory (Sheaves X) :=
  (Stacks.Cohomology.TorAmplitude.derTensor X.toRingedSpace).tensor

/-- The derived pullback commutes with the shifts, as a left derived functor. -/
instance instCommShiftDerivedPullback (f : X ⟶ Y) : (derivedPullback f).CommShift ℤ :=
  Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackLeftDerivedCommShift
    f.toLRSHom.toShHom

/-- The derived direct image commutes with the shifts, as a right derived functor. -/
instance instCommShiftDerivedPushforward (f : X ⟶ Y) : (derivedPushforward f).CommShift ℤ :=
  Functor.IsRightDerivedFunctor.commShift
    (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward f.toLRSHom.toShHom)
    (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforwardUnit
      f.toLRSHom.toShHom)
    (HomotopyCategory.quasiIso (SheafOfModules.{u}
      (structureSheafRing X.toRingedSpace))
      (ComplexShape.up ℤ)) ℤ

/-- The derived tensor product commutes with the shifts in both variables. -/
instance instCommShift₂DerivedTensor (X : Scheme.{u}) : (derivedTensor X).CommShift₂Int :=
  (Stacks.Cohomology.TorAmplitude.derTensor X.toRingedSpace).commShift₂

/-- The derived tensor product with a fixed second factor commutes with the shifts. -/
instance instCommShiftDerivedTensorFlipObj (L : DerivedCategory (Sheaves X)) :
    ((derivedTensor X).flip.obj L).CommShift ℤ :=
  (instCommShift₂DerivedTensor X).commShiftFlipObj L

/-! ### The adjunction -/

/-- The adjunction $\mathbf Lf^* \dashv \mathbf Rf_*$ (AxiomMath, Stacks 079W). -/
def derivedPullbackPushforwardAdjunction (f : X ⟶ Y) :
    derivedPullback f ⊣ derivedPushforward f :=
  Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f.toLRSHom.toShHom

instance instCommShiftDerivedPullbackPushforwardAdjunction (f : X ⟶ Y) :
    (derivedPullbackPushforwardAdjunction f).CommShift ℤ :=
  Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction_commShift
    f.toLRSHom.toShHom

/-! ### Composition -/

/-- The isomorphism $\mathbf Lf^* \mathbf Lg^* \cong \mathbf L(f ≫ g)^*$ (AxiomMath, Stacks
0D5S). -/
def derivedPullbackCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    derivedPullback g ⋙ derivedPullback f ≅ derivedPullback (f ≫ g) :=
  Stacks.DerivedPullback.Composition.derivedPullbackCompIsoCanonical f.toLRSHom.toShHom
    g.toLRSHom.toShHom

instance instCommShiftDerivedPullbackCompIsoHom (f : X ⟶ Y) (g : Y ⟶ Z) :
    NatTrans.CommShift (derivedPullbackCompIso f g).hom ℤ :=
  StacksDraft.UnitPullbackComposition.commShift_derivedPullbackCompIsoCanonical_hom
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
  FourierMukai.Mates.commShift_conjugateEquiv _ _ (derivedPullbackFactorIso f g h w).inv

/-! ### The pullback of a tensor product -/

/-- The isomorphism $\mathbf Lf^*(K \otimes^{\mathbf L} L) \cong \mathbf Lf^*K \otimes^{\mathbf L}
\mathbf Lf^*L$, natural in `K` (AxiomMath, Stacks 079U). -/
def derivedPullbackTensorIso (f : X ⟶ Y) (L : DerivedCategory (Sheaves Y)) :
    (derivedTensor Y).flip.obj L ⋙ derivedPullback f ≅
      derivedPullback f ⋙ (derivedTensor X).flip.obj ((derivedPullback f).obj L) :=
  NatIso.ofComponents (fun K ↦ (Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso
      f.toLRSHom.toShHom).app (K, L))
    fun u ↦ (Functor.bifunctorComparisonFlip
      (Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso
        f.toLRSHom.toShHom).hom L).naturality u

open Stacks.Cohomology.DerivedPullbackTensor in
/-- The compatibility of `derivedPullbackTensorIso` with the shifts, for shift structures on the
tensor products that are equal to AxiomMath's `canonicalTensor_commShift₂Int`. -/
private lemma commShift_derivedPullbackTensorIso_hom (f : X ⟶ Y) (L : DerivedCategory (Sheaves Y))
    (dY : (derivedTensor Y).CommShift₂Int) (dX : (derivedTensor X).CommShift₂Int)
    (hY : dY = Stacks.SheafOfModules.DerivedMonoidal.canonicalTensor_commShift₂Int
      Y.toRingedSpace.sheaf)
    (hX : dX = Stacks.SheafOfModules.DerivedMonoidal.canonicalTensor_commShift₂Int
      X.toRingedSpace.sheaf) :
    letI := dY.commShiftFlipObj L
    letI := dX.commShiftFlipObj ((derivedPullback f).obj L)
    NatTrans.CommShift (derivedPullbackTensorIso f L).hom ℤ := by
  subst hY hX
  exact derivedPullbackTensorIso_bifunctorComparisonFlip_commShift f.toLRSHom.toShHom L

instance instCommShiftDerivedPullbackTensorIsoHom (f : X ⟶ Y)
    (L : DerivedCategory (Sheaves Y)) :
    NatTrans.CommShift (derivedPullbackTensorIso f L).hom ℤ :=
  commShift_derivedPullbackTensorIso_hom f L _ _
    (Stacks.SheafOfModules.DerivedMonoidal.canonicalDerivedTensorProduct_commShift₂_eq
      Y.toRingedSpace.sheaf)
    (Stacks.SheafOfModules.DerivedMonoidal.canonicalDerivedTensorProduct_commShift₂_eq
      X.toRingedSpace.sheaf)

/-- A comparison of bifunctors is natural in the second variable. -/
private lemma naturality_right_of_uncurry {C D : Type*} [Category* C] [Category* D]
    {T : C ⥤ C ⥤ C} {T' : D ⥤ D ⥤ D} {F : C ⥤ D}
    (δ : Functor.uncurry.obj T ⋙ F ⟶ F.prod F ⋙ Functor.uncurry.obj T') (K : C) {L L' : C}
    (v : L ⟶ L') :
    F.map ((T.obj K).map v) ≫ δ.app (K, L') = δ.app (K, L) ≫ (T'.obj (F.obj K)).map (F.map v) := by
  simpa using δ.naturality (𝟙 K ×ₘ v)

/-- The isomorphism `derivedPullbackTensorIso` is natural in the second factor. -/
lemma derivedPullbackTensorIso_naturality (f : X ⟶ Y) {L L' : DerivedCategory (Sheaves Y)}
    (v : L ⟶ L') (K : DerivedCategory (Sheaves Y)) :
    (derivedPullback f).map (((derivedTensor Y).obj K).map v) ≫
        (derivedPullbackTensorIso f L').hom.app K =
      (derivedPullbackTensorIso f L).hom.app K ≫
        ((derivedTensor X).obj ((derivedPullback f).obj K)).map ((derivedPullback f).map v) :=
  naturality_right_of_uncurry (Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso
    f.toLRSHom.toShHom).hom K v

/-! ### Isomorphisms of schemes -/

instance instIsEquivalenceDerivedPullback (e : X ⟶ Y) [IsIso e] :
    (derivedPullback e).IsEquivalence :=
  (Stacks.Cohomology.DerivedPullbackAlongIso.derivedPullbackEquivalence
    ((Scheme.forgetToLocallyRingedSpace ⋙ LocallyRingedSpace.forgetToSheafedSpace).mapIso
      (asIso e))).isEquivalence_functor

/-- For an isomorphism `e`, the unit $K \cong \mathbf Re_*\mathbf Le^*K$. -/
def derivedUnitIso (e : X ⟶ Y) [IsIso e] :
    𝟭 (DerivedCategory (Sheaves Y)) ≅ derivedPullback e ⋙ derivedPushforward e :=
  asIso (derivedPullbackPushforwardAdjunction e).unit

instance instCommShiftDerivedUnitIsoHom (e : X ⟶ Y) [IsIso e] :
    NatTrans.CommShift (derivedUnitIso e).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift (derivedPullbackPushforwardAdjunction e).unit ℤ)

/-- For an isomorphism `e`, the counit $\mathbf Le^*\mathbf Re_*K \cong K$. -/
def derivedCounitIso (e : X ⟶ Y) [IsIso e] :
    derivedPushforward e ⋙ derivedPullback e ≅ 𝟭 (DerivedCategory (Sheaves X)) :=
  have := (derivedPullbackPushforwardAdjunction e).isEquivalence_right_of_isEquivalence_left
  asIso (derivedPullbackPushforwardAdjunction e).counit

end AlgebraicGeometry.Scheme.Modules
