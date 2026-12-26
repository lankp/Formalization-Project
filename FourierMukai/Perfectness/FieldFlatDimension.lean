/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Points.DerivedNakayama
import FourierMukai.BaseChange.BoundedCoherent.Reflecting
import FourierMukai.BaseChange.BoundedCoherent.Triangulated
import FourierMukai.BaseChange.Properness.PerfectnessCoincide
import FourierMukai.Openness.IsoTransport
import FourierMukai.Perfectness.Characterization
import FourierMukai.RelativelyPerfect.Bounded
import FourierMukai.RelativelyPerfect.QuasicoherentBound
import FourierMukai.RelativelyQuasiPerfect.UpperShriekPullback
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.PerfectProperPushforward

/-!
# Bounded coherent complexes on the spectrum of a field

Over a field `k` every finitely generated module is a finite direct sum of copies of `k`, so an
object `E ∈ D^b_coh(Spec k)` is an iterated extension of shifts of `𝒪`.  Hence `E ⊗^L A` is bounded
for every bounded `A`: the object `E` has finite flat dimension.

## Main results

* `FourierMukai.Perfectness.dbqc_tensorObj_of_dbCoh_of_isField`: on an affine object whose
  ring is a field, `E ⊗^L A ∈ D^b_qc` for `E ∈ D^b_coh` and `A ∈ D^b_qc`.
* `FourierMukai.Perfectness.hasFiniteFlatDimension_of_dbCoh_space`: objects of
  `D^b_coh(Spec k)` have finite flat dimension.
* `FourierMukai.Perfectness.HasFiniteFlatDimension.isRelativelyPerfect`: an object of finite
  flat dimension is relatively perfect over every flat morphism.
* `FourierMukai.Perfectness.HasFiniteFlatDimension.of_iso`,
  `FourierMukai.Perfectness.HasFiniteFlatDimension.pull_iso`: finite flat dimension is
  invariant under isomorphisms of objects and of algebraic spaces.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace FourierMukai.Perfectness

open FourierMukai.RelativelyPerfect

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Affine

variable (U : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]

/-- Let `U` be an affine object of the site whose ring of functions is a field.  Then
`E ⊗^L A ∈ D^b_qc(U)` for every `E ∈ D^b_coh(U)` and every `A ∈ D^b_qc(U)`. -/
theorem dbqc_tensorObj_of_dbCoh_of_isField (hZ : B.Contains (⊤_ Scheme.{u}))
    (hU : IsNoetherianSpace hZ (Space.yonedaSpace B S hS U))
    (hk : IsField Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))
    {E A : D B S hS (Space.yonedaSpace B S hS U)} (hE : DbCoh _ E) (hA : Dbqc _ A) :
    Dbqc _ (tensorObj E A) := by
  let R := Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
  have := Dbqc_isTriangulated (Space.yonedaSpace B S hS U)
  have : Nontrivial R := hk.nontrivial
  have hmax : (⊥ : Ideal R).IsMaximal := Ring.isField_iff_maximal_bot.1 hk
  have : (Dbqc (Space.yonedaSpace B S hS U)).IsClosedUnderIsomorphisms := ⟨dbqc_of_iso⟩
  let T := (tensor (Space.yonedaSpace B S hS U)).flip.obj A
  let : T.CommShift ℤ := RelativelyQuasiPerfect.instCommShiftTensorFlipObj A
  have : T.IsTriangulated := RelativelyQuasiPerfect.tensorFlipObj_isTriangulated A
  let Φ : DerivedCategory (ModuleCat.{u} R) ⥤ D B S hS (Space.yonedaSpace B S hS U) :=
    representedAffineDerivedAssociated B S hS U
  let hΦ : Φ.CommShift ℤ :=
    (inferInstance : (representedAffineDerivedAssociated B S hS U).CommShift ℤ)
  have : Φ.IsTriangulated :=
    (inferInstance : (representedAffineDerivedAssociated B S hS U).IsTriangulated)
  let Pr : ObjectProperty (DerivedCategory (ModuleCat.{u} R)) := fun N ↦
    Dbqc _ (T.obj (Φ.obj N))
  have hiso : ∀ {X Y : DerivedCategory (ModuleCat.{u} R)}, (X ≅ Y) → Pr X → Pr Y :=
    fun e h ↦ dbqc_of_iso (T.mapIso (Φ.mapIso e)) h
  have hext : ∀ T' ∈ distTriang (DerivedCategory (ModuleCat.{u} R)),
      Pr T'.obj₁ → Pr T'.obj₃ → Pr T'.obj₂ := fun T' hT' h₁ h₃ ↦
    (Dbqc (Space.yonedaSpace B S hS U)).ext_of_isTriangulatedClosed₂ _
      (T.map_distinguished _ (Φ.map_distinguished T' hT')) h₁ h₃
  have hκ : Pr ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of R (R ⧸ (⊥ : Ideal R)))) :=
    hiso ((DerivedCategory.singleFunctor _ 0).mapIso
      (Submodule.quotEquivOfEqBot ⊥ rfl).symm.toModuleIso)
      (dbqc_of_iso (T.mapIso
        (representedAffineDerivedAssociatedSingleUnitIso B S hS U 0) ≪≫
          RelativelyQuasiPerfect.leftUnitIso A).symm hA)
  have hfin : ∀ Y : ModuleCat.{u} R, Module.Finite R Y →
      Pr ((DerivedCategory.singleFunctor _ 0).obj Y) := fun Y _ ↦
    DerivedNakayama.devissage_torsionBy ⊥
      (fun Y ↦ Pr ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj Y))
      (fun e ↦ hiso ((DerivedCategory.singleFunctor _ 0).mapIso e))
      (fun Y hY ↦ Dbqc_of_isZero (T.map_isZero (Φ.map_isZero (Functor.map_isZero _ hY))))
      (fun X hX ↦ hext _ hX.singleTriangle_distinguished) hκ Y
      (fun x a ↦ by rw [(Submodule.mem_bot R).1 a.2, zero_smul])
  let N := (representedAffineDerivedSections B S hS U).obj E
  have hc := isIso_representedAffineDerivedAdjunction_counit_app B S hS U E hE.1.2
  let c : Φ.obj N ≅ E :=
    @asIso _ _ _ _ ((representedAffineDerivedAdjunction B S hS U).counit.app E) hc
  have hcoh := (isPseudoCoherent_iff_isCoherent_homology hZ (Space.yonedaSpace B S hS U) hU
    ⟨E, hE.1.2⟩).1 hE.2
  have hN := moduleFinite_homology_representedAffineDerivedSections B S hS U E hE.1.2 hcoh.2
  obtain ⟨⟨a, b, ha, hb⟩, -⟩ := (dbqc_iff E).1 hE.1
  have hz : ∀ i, IsZero ((DerivedCategory.homologyFunctor _ i).obj E) →
      IsZero ((DerivedCategory.homologyFunctor _ i).obj N) := fun i h ↦
    ((representedAffineSections B S hS U).map_isZero h).of_iso
      (representedAffineDerivedSectionsHomologyIso B S hS U E hE.1.2 i)
  have hge : N.IsGE a := (DerivedCategory.isGE_iff N a).2 fun i hi ↦
    hz i ((DerivedCategory.isGE_iff E a).1 ha i hi)
  have hle : N.IsLE (a + (b - a).toNat) := (DerivedCategory.isLE_iff N _).2 fun i hi ↦
    hz i ((DerivedCategory.isLE_iff E b).1 hb i (by lia))
  exact dbqc_of_iso (T.mapIso c)
    (DerivedNakayama.devissage_bounded Pr hiso
      (fun X n h ↦ dbqc_of_iso
        (T.mapIso ((Φ.commShiftIso n).app X) ≪≫ (T.commShiftIso n).app (Φ.obj X)).symm
        (BaseChange.dbqc_shift h n)) hext
      (fun Y ↦ Module.Finite R Y) (fun e _ ↦ Module.Finite.equiv e.toLinearEquiv)
      (fun Y hY ↦ have := ModuleCat.subsingleton_of_isZero hY; inferInstance) hfin
      _ N a hge hle hN)

end Affine

/-- Every object of `D^b_coh(Spec k)`, for `k` a field, has finite flat dimension. -/
theorem hasFiniteFlatDimension_of_dbCoh_space (hZ : B.Contains (⊤_ Scheme.{u}))
    {X : AlgebraicSpaces B S hS} (x : Representative X) {E : D B S hS x.space}
    (hE : DbCoh x.space E) : HasFiniteFlatDimension x.space E := by
  let U := AlgebraicSpace.fieldObject hS x.contained x.toBase
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj U) :=
    inferInstanceAs (IsAffine (Spec (.of x.carrier)))
  have hk : IsField Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) :=
    MulEquiv.isField (Field.toIsField x.carrier)
      (show Γ(Spec (.of x.carrier), ⊤) ≃* x.carrier from
        (Scheme.ΓSpecIso (.of x.carrier)).commRingCatIsoToRingEquiv.toMulEquiv)
  exact ⟨hE.1.2, fun A hA ↦ dbqc_tensorObj_of_dbCoh_of_isField U hZ
    (BaseChange.isNoetherianSpace_space hZ x) hk hE hA⟩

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
  exact dbqc_of_iso (RelativelyPerfect.pullTensorIso e.hom E _ ≪≫
      ((tensor Y).obj _).mapIso (Openness.pullPullInvIso e A))
    (RelativelyPerfect.dbqc_pull_of_isFlat e.hom (Openness.isFlatHom_of_iso e) (h.2 _ hA'))

end FourierMukai.Perfectness
