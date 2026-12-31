/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.EtaleLocalAtSource
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Chow.GenericFibreResidueFieldSquare
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Triangulated
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectProperPushforward
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.DerivedNakayama
public import SchemeTheory.GroupoidSchemes.FiniteFlatQuotient.FieldObjectDivision
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Properness.PerfectnessCoincide
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.BoundedCoherent.Reflecting
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.IsoTransport
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Characterization
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Bounded
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.QuasicoherentBound
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.UpperShriekPullback

/-!
# Bounded coherent complexes on the spectrum of a field

Over a field `k` every finitely generated module is a finite direct sum of copies of `k`, so an
object `E ∈ D^b_coh(Spec k)` is an iterated extension of shifts of `𝒪`.  Hence `E ⊗^L A` is bounded
for every bounded `A`: the object `E` has finite flat dimension.

## Main results

* `DCAG.Perfectness.dbqc_tensorObj_of_dbCoh_of_isField`: on an affine object whose
  ring is a field, `E ⊗^L A ∈ D^b_qc` for `E ∈ D^b_coh` and `A ∈ D^b_qc`.
* `DCAG.Perfectness.hasFiniteFlatDimension_of_dbCoh_space`: objects of
  `D^b_coh(Spec k)` have finite flat dimension.
* `DCAG.Perfectness.HasFiniteFlatDimension.isRelativelyPerfect`: an object of finite
  flat dimension is relatively perfect over every flat morphism.
* `DCAG.Perfectness.HasFiniteFlatDimension.of_iso`,
  `DCAG.Perfectness.HasFiniteFlatDimension.pull_iso`: finite flat dimension is
  invariant under isomorphisms of objects and of algebraic spaces.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space
open AlgebraicGeometry (yonedaSpace)

namespace DCAG.Perfectness

open DCAG.RelativelyPerfect

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Dévissage over a field.**  Let `R` be a commutative ring which is a field, and `Pr` a property
of objects of `D(R)` closed under isomorphisms, shifts and extensions, which holds for zero objects
and for `R[0]`.  Then `Pr` holds for every bounded object with finitely generated cohomology
(AxiomMath's `ObjectProperty.prop_of_isGE_of_isLE`). -/
private theorem devissage_bounded_of_isField {R : Type u} [CommRing R] (hk : IsField R)
    (Pr : ObjectProperty (DerivedCategory (ModuleCat.{u} R)))
    (hiso : ∀ {X Y : DerivedCategory (ModuleCat.{u} R)}, (X ≅ Y) → Pr X → Pr Y)
    (hshift : ∀ (X : DerivedCategory (ModuleCat.{u} R)) (n : ℤ), Pr X → Pr (X⟦n⟧))
    (hext : ∀ T ∈ distTriang (DerivedCategory (ModuleCat.{u} R)), Pr T.obj₁ → Pr T.obj₃ →
      Pr T.obj₂) (hzero : ∀ X, IsZero X → Pr X)
    (hR : Pr ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of R R)))
    (N : DerivedCategory (ModuleCat.{u} R)) (a : ℤ) (n : ℕ) (hge : N.IsGE a) (hle : N.IsLE (a + n))
    (hN : ∀ i, Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj N)) :
    Pr N := by
  have : Nontrivial R := hk.nontrivial
  have hmax : (⊥ : Ideal R).IsMaximal := Ring.isField_iff_maximal_bot.1 hk
  have hκ : Pr ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of R (R ⧸ (⊥ : Ideal R)))) :=
    hiso ((DerivedCategory.singleFunctor _ 0).mapIso
      (Submodule.quotEquivOfEqBot ⊥ rfl).symm.toModuleIso) hR
  have hfin : ∀ Y : ModuleCat.{u} R, Module.Finite R Y →
      Pr ((DerivedCategory.singleFunctor _ 0).obj Y) := fun Y _ ↦
    DerivedNakayama.devissage_torsionBy ⊥
      (fun Y ↦ Pr ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj Y))
      (fun e ↦ hiso ((DerivedCategory.singleFunctor _ 0).mapIso e))
      (fun Y hY ↦ hzero _ (Functor.map_isZero _ hY))
      (fun X hX ↦ hext _ hX.singleTriangle_distinguished) hκ Y
      (fun x a ↦ by rw [(Submodule.mem_bot R).1 a.2, zero_smul])
  have : Pr.IsClosedUnderIsomorphisms := ⟨hiso⟩
  have : Pr.IsStableUnderShift ℤ := ⟨fun n ↦ ⟨fun X h ↦ hshift X n h⟩⟩
  have : Pr.IsTriangulatedClosed₂ := .mk' hext
  exact Pr.prop_of_isGE_of_isLE a n N hge hle fun i _ _ ↦ hfin _ (hN i)

section Affine

variable (U : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]

/-- For `U` affine and Noetherian and `E ∈ D^b_coh(U)`, the complex `RΓ(U, E)` is bounded with
finitely generated cohomology. -/
private theorem exists_bounds_representedAffineDerivedSections
    (hU : IsNoetherianSpace (yonedaSpace B S hS U))
    {E : D B S hS (yonedaSpace B S hS U)} (hE : DbCoh _ E) :
    ∃ (a : ℤ) (n : ℕ), ((representedAffineDerivedSections B S hS U).obj E).IsGE a ∧
      ((representedAffineDerivedSections B S hS U).obj E).IsLE (a + n) ∧
      ∀ i, Module.Finite Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))
          i).obj ((representedAffineDerivedSections B S hS U).obj E)) := by
  have hcoh := (isPseudoCoherent_iff_isCoherent_homology
    (yonedaSpace B S hS U) hU
    ⟨E, hE.1.2⟩).1 hE.2
  obtain ⟨⟨a, b, ha, hb⟩, -⟩ := (dbqc_iff E).1 hE.1
  have hz : ∀ i, IsZero ((DerivedCategory.homologyFunctor _ i).obj E) →
      IsZero ((DerivedCategory.homologyFunctor _ i).obj
        ((representedAffineDerivedSections B S hS U).obj E)) := fun i h ↦
    ((representedAffineSections B S hS U).map_isZero h).of_iso
      (representedAffineDerivedSectionsHomologyIso B S hS U E hE.1.2 i)
  exact ⟨a, (b - a).toNat, (DerivedCategory.isGE_iff _ a).2 fun i hi ↦
      hz i ((DerivedCategory.isGE_iff E a).1 ha i hi),
    (DerivedCategory.isLE_iff _ _).2 fun i hi ↦
      hz i ((DerivedCategory.isLE_iff E b).1 hb i (by lia)),
    moduleFinite_homology_representedAffineDerivedSections B S hS U E hE.1.2 hcoh.2⟩

/-- Let `U` be an affine object of the site whose ring of functions is a field.  Then
`E ⊗^L A ∈ D^b_qc(U)` for every `E ∈ D^b_coh(U)` and every `A ∈ D^b_qc(U)`. -/
theorem dbqc_tensorObj_of_dbCoh_of_isField
    (hU : IsNoetherianSpace (yonedaSpace B S hS U))
    (hk : IsField Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))
    {E A : D B S hS (yonedaSpace B S hS U)} (hE : DbCoh _ E) (hA : Dbqc _ A) :
    Dbqc _ (tensorObj E A) := by
  let R := Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
  have := Dbqc_isTriangulated (yonedaSpace B S hS U)
  have : (Dbqc (yonedaSpace B S hS U)).IsClosedUnderIsomorphisms := ⟨dbqc_of_iso⟩
  let T := (tensor (yonedaSpace B S hS U)).flip.obj A
  let : T.CommShift ℤ := RelativelyQuasiPerfect.instCommShiftTensorFlipObj A
  have : T.IsTriangulated := RelativelyQuasiPerfect.tensorFlipObj_isTriangulated A
  let Φ : DerivedCategory (ModuleCat.{u} R) ⥤ D B S hS (yonedaSpace B S hS U) :=
    representedAffineDerivedAssociated B S hS U
  let hΦ : Φ.CommShift ℤ :=
    (inferInstance : (representedAffineDerivedAssociated B S hS U).CommShift ℤ)
  have : Φ.IsTriangulated :=
    (inferInstance : (representedAffineDerivedAssociated B S hS U).IsTriangulated)
  let Pr : ObjectProperty (DerivedCategory (ModuleCat.{u} R)) := fun N ↦
    Dbqc _ (T.obj (Φ.obj N))
  have hext : ∀ T' ∈ distTriang (DerivedCategory (ModuleCat.{u} R)),
      Pr T'.obj₁ → Pr T'.obj₃ → Pr T'.obj₂ := fun T' hT' h₁ h₃ ↦
    (Dbqc (yonedaSpace B S hS U)).ext_of_isTriangulatedClosed₂ _
      (T.map_distinguished _ (Φ.map_distinguished T' hT')) h₁ h₃
  have hc := isIso_representedAffineDerivedAdjunction_counit_app B S hS U E hE.1.2
  let c : Φ.obj ((representedAffineDerivedSections B S hS U).obj E) ≅ E :=
    @asIso _ _ _ _ ((representedAffineDerivedAdjunction B S hS U).counit.app E) hc
  obtain ⟨a, n, hge, hle, hN⟩ := exists_bounds_representedAffineDerivedSections U hU hE
  exact dbqc_of_iso (T.mapIso c)
    (devissage_bounded_of_isField hk Pr (fun e h ↦ dbqc_of_iso (T.mapIso (Φ.mapIso e)) h)
      (fun X n h ↦ dbqc_of_iso
        (T.mapIso ((Φ.commShiftIso n).app X) ≪≫ (T.commShiftIso n).app (Φ.obj X)).symm
        (BaseChange.dbqc_shift h n)) hext
      (fun X hX ↦ Dbqc_of_isZero (T.map_isZero (Φ.map_isZero hX)))
      (dbqc_of_iso (T.mapIso (representedAffineDerivedAssociatedSingleUnitIso B S hS U 0) ≪≫
        RelativelyQuasiPerfect.leftUnitIso A).symm hA) _ a n hge hle hN)

end Affine

/-- Every object of `D^b_coh(Spec k)`, for `k` a field, has finite flat dimension. -/
theorem hasFiniteFlatDimension_of_dbCoh_space
    {X : AlgebraicSpaces B S hS} (x : Representative X) {E : D B S hS x.space}
    (hE : DbCoh x.space E) : HasFiniteFlatDimension x.space E := by
  let U := AlgebraicSpace.fieldObject hS x.contained x.toBase
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj U) :=
    isAffine_toScheme_obj_siteObject B S hS x
  have hk : IsField Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) :=
    AlgebraicGeometry.isField_sections_of_isoSpecField x.carrier (Iso.refl _)
  exact ⟨hE.1.2, fun A hA ↦ dbqc_tensorObj_of_dbCoh_of_isField U
    (BaseChange.isNoetherianSpace_space x) hk hE hA⟩

variable {X Y : AlgebraicSpaces B S hS}

/-- Finite flat dimension is invariant under isomorphisms in `D(𝒪_Y)`. -/
theorem HasFiniteFlatDimension.of_iso {E F : D B S hS Y} (h : HasFiniteFlatDimension Y E)
    (e : E ≅ F) : HasFiniteFlatDimension Y F :=
  have : (Dqc Y).IsClosedUnderIsomorphisms := AlgebraicSpace.isClosedUnderIsomorphisms_dqc Y
  ⟨(Dqc Y).prop_of_iso e h.1, fun A hA ↦
    dbqc_of_iso (((tensor Y).flip.obj A).mapIso e) (h.2 A hA)⟩

/-- An object of finite flat dimension is relatively perfect over every flat morphism. -/
theorem HasFiniteFlatDimension.isRelativelyPerfect {E : D B S hS Y}
    (h : HasFiniteFlatDimension Y E) (f : Y ⟶ X)
    (hf : IsFlatHom f) : RelativelyPerfect.IsRelativelyPerfect f E :=
  ⟨h.1, fun _ hA ↦ h.2 _ (RelativelyPerfect.dbqc_pull_of_isFlat f hf hA)⟩

/-- Finite flat dimension is invariant under isomorphisms of algebraic spaces. -/
theorem HasFiniteFlatDimension.pull_iso {E : D B S hS X} (h : HasFiniteFlatDimension X E)
    (e : Y ≅ X) : HasFiniteFlatDimension Y ((pull e.hom).obj E) := by
  refine ⟨derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS e.hom E h.1, fun A hA ↦ ?_⟩
  have hA' := RelativelyPerfect.dbqc_pull_of_isFlat e.inv (Openness.isFlatHom_of_iso e.symm) hA
  exact dbqc_of_iso (AlgebraicSpace.pullTensorIso e.hom E _ ≪≫
      ((tensor Y).obj _).mapIso (Openness.pullPullInvIso e A))
    (RelativelyPerfect.dbqc_pull_of_isFlat e.hom (Openness.isFlatHom_of_iso e) (h.2 _ hA'))

end DCAG.Perfectness
