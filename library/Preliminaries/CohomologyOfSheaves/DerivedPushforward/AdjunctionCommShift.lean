/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/AdjunctionCommShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.TwistedInverseImage.QuasiCoherentPullback
public import Preliminaries.Categories.Localization.MapHomotopyCategoryAdjunctionCounit
public import Preliminaries.Categories.Shift.AdjunctionMateCommShift
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedSections.SheafificationOfTheCohomologyPresheaf
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange

/-!
# The derived adjunction commutes with the shift

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. The derived pullback `Lf^*` is a left
derived functor and the derived pushforward `Rf_*` a right derived functor. Each commutes with the
shift for this reason, and the adjunction `Lf^* ⊣ Rf_*` is compatible with both commutations.

## Main results

* `CategoryTheory.Functor.IsLeftDerivedFunctor.commShift_ext`: a left derived functor has at most
  one commutation with the shift that is compatible with its counit.
* `CategoryTheory.Adjunction.commShift_of_isLeftDerivedFunctor`: a criterion for an adjunction of
  derived functors.
* `DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction_commShift`: the statement for
  ringed spaces.

## References

* [Stacks Project, Tag 079W](https://stacks.math.columbia.edu/tag/079W)
* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
-/

attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public section

open CategoryTheory Category Functor
open AlgebraicGeometry
open RingedSpaceModuleAdjunction

noncomputable section

namespace CategoryTheory

/-! ### Commutations with the shift with the same isomorphisms -/

/-- Two commutations of a functor with the shift whose isomorphisms have the same components are
equal: the two other fields of `Functor.CommShift` are propositions. -/
theorem Functor.CommShift.ext_of_commShiftIso_hom_app {C D : Type*} [Category* C] [Category* D]
    {G : C ⥤ D} {A : Type*} [AddMonoid A] [HasShift C A] [HasShift D A]
    {h₁ h₂ : G.CommShift A}
    (e : ∀ (a : A) (X : C),
      (letI := h₁; G.commShiftIso a).hom.app X = (letI := h₂; G.commShiftIso a).hom.app X) :
    h₁ = h₂ := by
  cases h₁ with
  | mk i₁ _ _ =>
    cases h₂ with
    | mk i₂ _ _ =>
      obtain rfl : i₁ = i₂ := funext fun a ↦ Iso.ext (NatTrans.ext (funext (e a)))
      rfl

/-! ### Uniqueness of the commutation of a left derived functor with the shift -/

/-- Let `α : L ⋙ LF ⟶ F` exhibit `LF` as a left derived functor of `F`. Two commutations of `LF`
with the shift are equal if `α` commutes with the shift for both. -/
theorem Functor.IsLeftDerivedFunctor.commShift_ext {C D H : Type*} [Category* C] [Category* D]
    [Category* H] (LF : H ⥤ D) {F : C ⥤ D} {L : C ⥤ H} (α : L ⋙ LF ⟶ F)
    (W : MorphismProperty C) [L.IsLocalization W] [LF.IsLeftDerivedFunctor α W]
    (A : Type*) [AddGroup A] [HasShift C A] [HasShift D A] [HasShift H A]
    [F.CommShift A] [L.CommShift A] (h₁ h₂ : LF.CommShift A)
    (hα₁ : letI := h₁; NatTrans.CommShift α A) (hα₂ : letI := h₂; NatTrans.CommShift α A) :
    h₁ = h₂ := by
  have key : ∀ (h : LF.CommShift A) (_ : let := h; NatTrans.CommShift α A) (a : A) (X : C),
      (let := h; LF.commShiftIso a).hom.app (L.obj X) ≫ (α.app X)⟦a⟧' =
        LF.map ((L.commShiftIso a).inv.app X) ≫ α.app (X⟦a⟧) ≫
          (F.commShiftIso a).hom.app X := by
    intro h hα a X
    let := h
    have : NatTrans.CommShift α A := hα
    have hc := NatTrans.shift_app_comm α a X
    rw [Functor.commShiftIso_comp_hom_app, assoc] at hc
    rw [← hc, ← LF.map_comp_assoc, Iso.inv_hom_id_app, LF.map_id, id_comp]
  refine Functor.CommShift.ext_of_commShiftIso_hom_app fun a ↦ ?_
  have : (let := h₁; LF.commShiftIso a).hom = (let := h₂; LF.commShiftIso a).hom :=
    leftDerived_ext (LF ⋙ shiftFunctor D a)
      ((Functor.associator _ _ _).inv ≫ whiskerRight α (shiftFunctor D a)) W _ _ _ (by
        ext X
        simpa using (key h₁ hα₁ a X).trans (key h₂ hα₂ a X).symm)
  exact fun X ↦ congr_app this X

/-! ### Uniqueness of the commutation of a left adjoint with the shift -/

/-- If an adjunction commutes with the shift, then the commutation of the left adjoint is the one
that corresponds to the commutation of the right adjoint. -/
theorem Adjunction.leftAdjointCommShift_eq {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (A : Type*) [AddGroup A] [HasShift C A]
    [HasShift D A] [F.CommShift A] [G.CommShift A] [adj.CommShift A] :
    adj.leftAdjointCommShift A = ‹F.CommShift A› := by
  refine Functor.CommShift.ext_of_commShiftIso_hom_app fun a X ↦ ?_
  have h : Adjunction.CommShift.CompatibilityUnit adj (F.commShiftIso a) (G.commShiftIso a) :=
    fun Y ↦ by
      simpa [Functor.commShiftIso_comp_hom_app] using
        (adj.unit_app_commShiftIso_hom_app A a Y).symm
  exact congr_app (congrArg Iso.hom (Adjunction.CommShift.compatibilityUnit_unique_left adj _ _ _
    (Adjunction.LeftAdjointCommShift.compatibilityUnit_iso adj a) h)) X

/-! ### Restriction of a shift-compatible adjunction along fully faithful functors -/

/-- Let `L' ⊣ R'` be an adjunction that commutes with the shift, and let `L` and `R` be its
restrictions along fully faithful functors that commute with the shift. Then the restricted
adjunction commutes with the shift. -/
theorem Adjunction.commShift_restrictFullyFaithful {C D C' D' : Type*} [Category* C]
    [Category* D] [Category* C'] [Category* D'] {iC : C ⥤ C'} {iD : D ⥤ D'} {L' : C' ⥤ D'}
    {R' : D' ⥤ C'} (adj : L' ⊣ R') (hiC : iC.FullyFaithful) (hiD : iD.FullyFaithful)
    [iC.Full] [iC.Faithful] [iD.Full] [iD.Faithful] {L : C ⥤ D} {R : D ⥤ C}
    (e₁ : L ⋙ iD ≅ iC ⋙ L') (e₂ : R ⋙ iC ≅ iD ⋙ R') (A : Type*) [AddMonoid A]
    [HasShift C A] [HasShift D A] [HasShift C' A] [HasShift D' A] [iC.CommShift A]
    [iD.CommShift A] [L'.CommShift A] [R'.CommShift A] [adj.CommShift A] :
    letI := Functor.CommShift.ofComp e₁ A
    letI := Functor.CommShift.ofComp e₂ A
    (adj.restrictFullyFaithful hiC hiD e₁.symm e₂.symm).CommShift A := by
  let := Functor.CommShift.ofComp e₁ A
  let := Functor.CommShift.ofComp e₂ A
  have := Functor.CommShift.ofComp_compatibility e₁ A
  have := Functor.CommShift.ofComp_compatibility e₂ A
  refine Adjunction.CommShift.mk' _ _ ?_
  refine NatTrans.CommShift.of_comp_faithful (G := iC) ?_
  refine NatTrans.commShift_of_eq (θ := iC.leftUnitor.hom ≫ iC.rightUnitor.inv ≫
    whiskerLeft iC adj.unit ≫ (Functor.associator iC L' R').inv ≫ whiskerRight e₁.inv R' ≫
    (Functor.associator L iD R').hom ≫ whiskerLeft L e₂.inv ≫ (Functor.associator L R iC).inv) ?_
  ext X
  simp

/-! ### The induced adjunctions on complexes and on homotopy categories -/

section MapHomotopyCategory

variable {A : Type*} [Category* A] [Preadditive A] {B : Type*} [Category* B] [Preadditive B]
  {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive] (adj : G ⊣ F)

/-- The adjunction induced degreewise on cochain complexes commutes with the shift: in each
degree its unit is the unit of `adj`, and the commutations of both functors with the shift are
degreewise identities. -/
instance Adjunction.mapHomologicalComplexAdjunction_commShift :
    (Adjunction.mapHomologicalComplexAdjunction adj (ComplexShape.up ℤ)).CommShift ℤ := by
  refine Adjunction.CommShift.mk' _ _ ⟨fun a ↦ ?_⟩
  ext K n
  simp [Adjunction.mapHomologicalComplexAdjunction_unit_app_f, Functor.commShiftIso_comp_hom_app]

/-- The adjunction induced on homotopy categories commutes with the shift. -/
instance Adjunction.mapHomotopyCategoryAdjunction_commShift :
    (Adjunction.mapHomotopyCategoryAdjunction adj (ComplexShape.up ℤ)).CommShift ℤ := by
  refine Adjunction.CommShift.mk' _ _ ?_
  refine NatTrans.commShift_of_whiskerLeft (HomotopyCategory.quotient B (ComplexShape.up ℤ)) _ ?_
  refine NatTrans.commShift_of_eq
    (θ := (HomotopyCategory.quotient B (ComplexShape.up ℤ)).rightUnitor.hom ≫
      (HomotopyCategory.quotient B (ComplexShape.up ℤ)).leftUnitor.inv ≫
      whiskerRight (Adjunction.mapHomologicalComplexAdjunction adj (ComplexShape.up ℤ)).unit
        (HomotopyCategory.quotient B (ComplexShape.up ℤ)) ≫
      (Functor.associator _ _ _).hom ≫
      whiskerLeft (G.mapHomologicalComplex (ComplexShape.up ℤ))
        (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv ≫
      (Functor.associator _ _ _).inv ≫
      whiskerRight (G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv
        (F.mapHomotopyCategory (ComplexShape.up ℤ)) ≫
      (Functor.associator _ _ _).hom) ?_
  ext K
  simp only [comp_obj, id_obj, whiskerLeft_app, mapHomotopyCategoryAdjunction_unit_app_quotient,
    mapHomotopyCategoryFactors, NatTrans.comp_app, rightUnitor_hom_app, leftUnitor_inv_app,
    whiskerRight_app, associator_hom_app, Quotient.lift.isLift_inv, associator_inv_app, comp_id,
    id_comp]
  rw [Functor.map_id]
  exact (comp_id _).symm

end MapHomotopyCategory

/-! ### An adjunction between derived functors commutes with the shift -/

section DerivedAdjunction

variable {C₁ C₂ H₁ H₂ : Type*} [Category* C₁] [Category* C₂] [Category* H₁] [Category* H₂]
  {F : C₁ ⥤ C₂} {G : C₂ ⥤ C₁} (adjK : F ⊣ G)
  {L₁ : C₁ ⥤ H₁} {L₂ : C₂ ⥤ H₂} {LF : H₁ ⥤ H₂} {RG : H₂ ⥤ H₁} (adj : LF ⊣ RG)
  (α : L₁ ⋙ LF ⟶ F ⋙ L₂) (β : G ⋙ L₁ ⟶ L₂ ⋙ RG)
  (hunit : ∀ M : C₁, adj.unit.app (L₁.obj M) ≫ RG.map (α.app M) =
    L₁.map (adjK.unit.app M) ≫ β.app (F.obj M))
  (A : Type*) [AddGroup A] [HasShift C₁ A] [HasShift C₂ A] [HasShift H₁ A] [HasShift H₂ A]
  [F.CommShift A] [G.CommShift A] [L₁.CommShift A] [L₂.CommShift A] [RG.CommShift A]
  [adjK.CommShift A] [NatTrans.CommShift β A]

include hunit in
/-- For the commutation of `LF` with the shift transported from `RG` along `adj`, the
transformation `α` commutes with the shift. Under the adjunction `α` is the transpose of
`L₁(η^K) ≫ β`, by the unit factorisation `hunit`, and that transformation commutes with the
shift. -/
theorem Adjunction.natTrans_commShift_of_unit_fac :
    letI := adj.leftAdjointCommShift A
    NatTrans.CommShift α A := by
  let := adj.leftAdjointCommShift A
  have := adj.commShift_of_rightAdjoint A
  refine Adjunction.natTrans_commShift_of_homEquiv_symm A adj L₁ (F ⋙ L₂)
    (L₁.leftUnitor.inv ≫ whiskerRight adjK.unit L₁ ≫ (Functor.associator F G L₁).hom ≫
      whiskerLeft F β ≫ (Functor.associator F L₂ RG).inv) α fun M ↦ ?_
  rw [Equiv.eq_symm_apply, adj.homEquiv_unit]
  simpa using hunit M

include hunit in
/-- Let `F ⊣ G` be an adjunction that commutes with the shift, `LF` a left derived functor of `F`
and `RG` a functor with a comparison from `G`, both compatible with the shift. An adjunction
`LF ⊣ RG` whose unit is given by the unit of `F ⊣ G` commutes with the shift. -/
theorem Adjunction.commShift_of_isLeftDerivedFunctor (W₁ : MorphismProperty C₁)
    [L₁.IsLocalization W₁] [LF.IsLeftDerivedFunctor α W₁] [hLF : LF.CommShift A]
    (hα : NatTrans.CommShift α A) : adj.CommShift A := by
  have h : hLF = adj.leftAdjointCommShift A :=
    Functor.IsLeftDerivedFunctor.commShift_ext LF α W₁ A hLF _ hα
      (Adjunction.natTrans_commShift_of_unit_fac adjK adj α β hunit A)
  subst h
  exact adj.commShift_of_rightAdjoint A

end DerivedAdjunction

end CategoryTheory

/-! ### The derived adjunction on a ringed space -/

namespace DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u w₁ w₂

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  [HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing X))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (structureSheafRing Y))]

/-- The commutation of the derived pullback `Lf^*` with the shift, as a left derived functor. -/
@[instance_reducible]
def derivedPullbackLeftDerivedCommShift : (derivedPullback f).CommShift ℤ :=
  DCAG.PseudoCoherence.leftDerivedCommShift (derivedPullback f)
    (derivedPullbackComparison f)
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ)) ℤ

/-- The adjunction `Lf^* ⊣ Rf_*` commutes with the shift, for the commutations of `Lf^*` as a left
derived functor and of `Rf_*` as a right derived functor. -/
theorem derivedAdjunction_commShift :
    letI := DCAG.PseudoCoherence.leftDerivedCommShift (derivedPullback f)
      (derivedPullbackComparison f)
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ)) ℤ
    letI := Functor.IsRightDerivedFunctor.commShift (derivedPushforward f)
      (derivedPushforwardUnit f)
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ)) ℤ
    (derivedAdjunction f).CommShift ℤ :=
  by
  let := derivedPullbackLeftDerivedCommShift f
  let := Functor.IsRightDerivedFunctor.commShift _ (derivedPushforwardUnit f)
    (HomotopyCategory.quasiIso _ _) ℤ
  have := Functor.IsRightDerivedFunctor.natTrans_commShift _ (derivedPushforwardUnit f)
    (HomotopyCategory.quasiIso _ _) ℤ
  exact Adjunction.commShift_of_isLeftDerivedFunctor (homotopyPullbackPushforwardAdjunction f)
    (derivedAdjunction f) (derivedPullbackComparison f) (derivedPushforwardUnit f)
    (derivedAdjunction_unit_fac f) ℤ
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ))
    (DCAG.PseudoCoherence.leftDerivedCommShift_compatibility _ _ _ ℤ)

end DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

/-! ### The quasi-coherent derived categories of a scheme -/

namespace DCAG.Duality

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

variable (hpull : ∀ (K : quasiCoherentDerivedCategory Y) (i : ℤ),
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((derivedPullback f).obj K.obj)).IsQuasicoherent)
  (hpush : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward f).obj K.obj)).IsQuasicoherent)

/-- For a morphism of schemes, the commutation of `Lf^* : D_QCoh(O_Y) ⥤ D_QCoh(O_X)` with the shift
is induced by the one of `Lf^* : D(O_Y) ⥤ D(O_X)`. -/
theorem commShift_quasiCoherentDerivedPullback_eq :
    letI : (derivedPullback f).CommShift ℤ :=
      DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackLeftDerivedCommShift
        f.toLRSHom.toShHom
    commShiftQuasiCoherentDerivedPullback f hpull hpush =
      Functor.CommShift.ofComp (quasiCoherentDerivedPullbackCompιIso f hpull) ℤ := by
  let : (derivedPullback f).CommShift ℤ :=
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackLeftDerivedCommShift
      f.toLRSHom.toShHom
  have : (derivedAdjunction f).CommShift ℤ :=
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction_commShift
      f.toLRSHom.toShHom
  let := Functor.CommShift.ofComp (quasiCoherentDerivedPullbackCompιIso f hpull) ℤ
  have : (quasiCoherentDerivedAdjunction f hpull hpush).CommShift ℤ :=
    Adjunction.commShift_restrictFullyFaithful (derivedAdjunction f)
      (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _)
      (quasiCoherentDerivedPullbackCompιIso f hpull)
      (DerivedPushforward.quasiCoherentDerivedPushforwardCompιIso f hpush) ℤ
  exact Adjunction.leftAdjointCommShift_eq _ ℤ

end DCAG.Duality

end
