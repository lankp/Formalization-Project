/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/SpecFieldModules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.RingTheory.KrullDimension.Zero
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde

/-!
# Modules on the spectrum of a field

## Main definitions

* `AlgebraicGeometry.SpecField.modulesEquiv`: modules on the spectrum of a field `R` are
  `R`-modules.
* `AlgebraicGeometry.SpecField.pullbackIso`: pullback along a morphism of spectra of fields is
  extension of scalars.

## Main results

* `AlgebraicGeometry.SpecField.isIso_fromTildeΓ`: a module on the spectrum of a field is the sheaf
  associated to its global sections.
* `AlgebraicGeometry.SpecField.preservesFiniteLimits_pullback` and
  `AlgebraicGeometry.SpecField.preservesFiniteColimits_pullback`: pullback along a morphism of
  spectra of fields is exact.

## References

* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry.SpecField

universe u

/-- The spectrum of a field has at most one point. -/
theorem subsingleton_carrier {R : CommRingCat.{u}} (hR : IsField R) :
    Subsingleton (Spec R) := by
  change Subsingleton (PrimeSpectrum R)
  let : Field R := hR.toField
  exact Ring.KrullDimLE.subsingleton_primeSpectrum _

/-- A module on the spectrum of a field is the sheaf associated to its global sections. -/
theorem isIso_fromTildeΓ {R : CommRingCat.{u}} (hR : IsField R)
    (M : (Spec R).Modules) : IsIso M.fromTildeΓ := by
  have := subsingleton_carrier hR
  let ΓM : ModuleCat R := (modulesSpecToSheaf.obj M).presheaf.obj (.op ⊤)
  have hmap : IsIso (modulesSpecToSheaf.map M.fromTildeΓ) := by
    apply (isIso_iff_of_reflects_iso (modulesSpecToSheaf.map M.fromTildeΓ)
      (TopCat.Sheaf.forget _ _)).mp
    rw [NatTrans.isIso_iff_isIso_app]
    rintro ⟨U⟩
    rcases U.eq_bot_or_top with rfl | rfl
    · change IsIso ((modulesSpecToSheaf.map M.fromTildeΓ).hom.app (.op ⊥))
      have hF := TopCat.Sheaf.isTerminalOfEmpty (modulesSpecToSheaf.obj M)
      have hT := TopCat.Sheaf.isTerminalOfEmpty (modulesSpecToSheaf.obj (tilde ΓM))
      exact ⟨⟨hT.from _, hT.hom_ext _ _, hF.hom_ext _ _⟩⟩
    · change IsIso ((modulesSpecToSheaf.map M.fromTildeΓ).hom.app (.op ⊤))
      have : IsIso (tilde.toOpen ΓM ⊤) := tilde.isIso_toOpen_top
      have heq : tilde.toOpen ΓM ⊤ ≫
          (modulesSpecToSheaf.map M.fromTildeΓ).hom.app (.op ⊤) = 𝟙 ΓM := by
        simpa using Scheme.Modules.toOpen_fromTildeΓ_app M ⊤
      rw [IsIso.eq_inv_of_hom_inv_id heq]
      infer_instance
  exact SpecModulesToSheafFullyFaithful.isIso_of_isIso_map M.fromTildeΓ

section Equivalence

variable {R : CommRingCat.{u}} (hR : IsField R)

include hR

/-- For a field `R`, the category of `R`-modules is equivalent to that of modules on `Spec R`. -/
def modulesEquiv : ModuleCat R ≌ (Spec R).Modules :=
  have : ∀ M : ModuleCat R, IsIso ((tilde.adjunction (R := R)).unit.app M) := fun M ↦
    NatIso.isIso_app_of_isIso (tilde.toTildeΓNatIso (R := R)).hom M
  have : ∀ M : (Spec R).Modules, IsIso ((tilde.adjunction (R := R)).counit.app M) := fun M ↦
    isIso_fromTildeΓ hR M
  (tilde.adjunction (R := R)).toEquivalence

/-- The functor of `modulesEquiv` maps a module to the associated sheaf. -/
@[simp]
theorem modulesEquiv_functor : (modulesEquiv hR).functor = tilde.functor R := rfl

/-- The inverse of `modulesEquiv` takes global sections. -/
@[simp]
theorem modulesEquiv_inverse : (modulesEquiv hR).inverse = moduleSpecΓFunctor := rfl

/-- For a field, taking the associated sheaf is an equivalence. -/
theorem isEquivalence_tildeFunctor : (tilde.functor R).IsEquivalence :=
  (modulesEquiv hR).isEquivalence_functor

end Equivalence

section Pullback

variable {R S : CommRingCat.{u}} (hR : IsField R) (hS : IsField S) (φ : R ⟶ S)

include hR in
/-- Pullback along a morphism of spectra of fields is taking global sections, then extension of
scalars, then the associated sheaf. -/
def pullbackIso :
    Scheme.Modules.pullback (Spec.map φ) ≅
      moduleSpecΓFunctor (R := R) ⋙ ModuleCat.extendScalars φ.hom ⋙ tilde.functor S :=
  ((modulesEquiv hR).invFunIdAssoc (Scheme.Modules.pullback (Spec.map φ))).symm ≪≫
    Functor.isoWhiskerLeft (moduleSpecΓFunctor (R := R)) (pullbackTildeIso R S φ)

include hR hS in
/-- Pullback along a morphism of spectra of fields preserves finite limits. -/
theorem preservesFiniteLimits_pullback :
    PreservesFiniteLimits (Scheme.Modules.pullback (Spec.map φ)) := by
  have : PreservesFiniteLimits (ModuleCat.extendScalars (CommRingCat.Hom.hom φ)) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat (.of_isField hR _)
  have : (moduleSpecΓFunctor (R := R)).IsEquivalence := (modulesEquiv hR).isEquivalence_inverse
  have := isEquivalence_tildeFunctor hS
  have : PreservesFiniteLimits (tilde.functor S) := inferInstance
  exact preservesFiniteLimits_of_natIso (pullbackIso hR φ).symm

/-- Pullback along a morphism of spectra of fields preserves finite colimits. -/
theorem preservesFiniteColimits_pullback :
    PreservesFiniteColimits (Scheme.Modules.pullback (Spec.map φ)) :=
  have : PreservesColimitsOfSize.{0, 0} (Scheme.Modules.pullback (Spec.map φ)) :=
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).leftAdjoint_preservesColimits
  inferInstance

include hR in
/-- The global sections of the pullback along a morphism of spectra of fields are the extension of
scalars of the global sections. -/
def pullbackSectionsIso (M : (Spec R).Modules) :
    (moduleSpecΓFunctor (R := S)).obj ((Scheme.Modules.pullback (Spec.map φ)).obj M) ≅
      (ModuleCat.extendScalars (CommRingCat.Hom.hom φ)).obj
        ((moduleSpecΓFunctor (R := R)).obj M) :=
  (moduleSpecΓFunctor (R := S)).mapIso ((pullbackIso hR φ).app M) ≪≫
    (tilde.toTildeΓNatIso (R := S)).symm.app _

include hR hS in
/-- Extension of scalars along a homomorphism of fields preserves the dimension. -/
theorem finrank_extendScalars (M : ModuleCat R) :
    Module.finrank S ((ModuleCat.extendScalars (CommRingCat.Hom.hom φ)).obj M) =
      Module.finrank R M := by
  let := (CommRingCat.Hom.hom φ).toAlgebra
  let : Field R := hR.toField
  let : Field S := hS.toField
  change Module.finrank S (TensorProduct R S M) = Module.finrank R M
  exact Module.finrank_baseChange

end Pullback

end AlgebraicGeometry.SpecField
