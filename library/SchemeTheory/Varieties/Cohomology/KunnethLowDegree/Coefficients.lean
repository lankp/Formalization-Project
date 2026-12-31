/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaComplexes
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.RightDerivedFunctorComparison
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjectionFormulaInvertible.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.ChowStalk
public import SchemeTheory.Varieties.Cohomology.KunnethLowDegree.Bound
public import SchemeTheory.Varieties.EulerCharIso.SchemeIso

/-!
# The Künneth formula in degree one, with coefficients and without sections

Let `X` and `Y` be schemes over a field `k`, `X` proper, `N` a coherent module on `X` and `M` an
invertible module on `Y`.  If `N` and `M` have no nonzero global sections, then
`H¹(X ×_k Y, p₁^*N ⊗ p₂^*M) = 0`: both summands `H⁰ ⊗ H¹` and `H¹ ⊗ H⁰` of the Künneth formula
vanish.  And for a morphism `π : W ⟶ X` with a section, `H¹(X, M)` is a direct summand of
`H¹(W, π^*M)`, so it vanishes with it.

## Main results

* `DCAG.KunnethLowDegree.isZero_H1_of_isZero_H1_pullback`: the direct summand.
* `DCAG.KunnethLowDegree.isZero_H1_tensor_pullback`: the vanishing on the product.

## References

* [Stacks Project, Tag 0BED](https://stacks.math.columbia.edu/tag/0BED)
* [Stacks Project, Tag 01E8](https://stacks.math.columbia.edu/tag/01E8)
* [Stacks Project, Tag 01F2](https://stacks.math.columbia.edu/tag/01F2)
* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry RingedSpaceModuleAdjunction
open DCAG.AlgebraicGeometry.CoherentOfFiniteType
open DCAG.Cohomology.ClosedEmbeddingProjectionFormulaComplexes
open DCAG.Cohomology.HigherDirectImagePresheaf (derivedPlusToStandardObj)
open DCAG.SheafOfModules (schemeTensor)

universe u

namespace DCAG.KunnethLowDegree

section Section

variable {X W : Scheme.{u}} (i : X ⟶ W) (π : W ⟶ X)

/-- For a section `i` of `π`, the unit `M ⟶ π_* π^* M` is a split monomorphism: followed by
`π_*` of the unit of `i` it is the unit of the identity. -/
theorem isSplitMono_unit_of_section (h : i ≫ π = 𝟙 X) (M : X.Modules) :
    IsSplitMono ((Scheme.Modules.pullbackPushforwardAdjunction π).unit.app M) := by
  let a := (Scheme.Modules.pullbackPushforwardAdjunction π).comp
    (Scheme.Modules.pullbackPushforwardAdjunction i)
  let e : Scheme.Modules.pushforward i ⋙ Scheme.Modules.pushforward π ≅ 𝟭 X.Modules :=
    Scheme.Modules.pushforwardComp i π ≪≫ Scheme.Modules.pushforwardCongr h ≪≫
      Scheme.Modules.pushforwardId X
  have : (Scheme.Modules.pushforward i ⋙ Scheme.Modules.pushforward π).IsEquivalence :=
    Functor.isEquivalence_of_iso e.symm
  have := a.isEquivalence_left_of_isEquivalence_right
  have h' : IsIso (a.unit.app M) := inferInstance
  rw [Adjunction.comp_unit_app] at h'
  exact .mk' ⟨(Scheme.Modules.pushforward π).map
    ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app _) ≫ @inv _ _ _ _ _ h',
      (Category.assoc _ _ _).symm.trans (@IsIso.hom_inv_id _ _ _ _ _ h')⟩

/-- **`H¹(X, M)` vanishes with `H¹(W, π^*M)`** for a flat morphism `π : W ⟶ X` with a section `i`,
since `i^* ∘ π^*` is the identity of `H¹(X, M)`. -/
theorem isZero_H1_of_isZero_H1_pullback [Flat π] (h : i ≫ π = 𝟙 X) (M : X.Modules)
    (hM : IsZero (((moduleGlobalSections W).rightDerived 1).obj
      ((Scheme.Modules.pullback π).obj M))) :
    IsZero (((moduleGlobalSections X).rightDerived 1).obj M) := by
  have := isSplitMono_unit_of_section i π h M
  have := mono_leray₁ π ((Scheme.Modules.pullback π).obj M)
  exact .of_mono (((moduleGlobalSections X).rightDerived 1).map
    ((Scheme.Modules.pullbackPushforwardAdjunction π).unit.app M))
      (.of_mono (leray₁ π _) ((ModuleCat.restrictScalars _).map_isZero hM))

end Section

section Tensor

attribute [local instance] HasDerivedCategory.standard

/-- The functor `- ⊗ M` on modules on a scheme.  An abbreviation, since its values are read as
`schemeTensor`. -/
abbrev tensorFunctor {X : Scheme.{u}} (M : X.Modules) : X.Modules ⥤ X.Modules :=
  (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩).flip.obj M

/-- Tensoring with an invertible module is an equivalence. -/
theorem isEquivalence_tensorFunctor {X : Scheme.{u}} (M : X.Modules)
    (hM : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf M) :
    (tensorFunctor M).IsEquivalence :=
  DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor X.presheaf X.ringCatIsSheaf M

/-- The projection formula `π_*(G ⊗ π^*M) ≅ π_*G ⊗ M` for an invertible module `M`, natural in
`G`. -/
def tensorPullbackCompPushforwardIso {W Y : Scheme.{u}} (π : W ⟶ Y) (M : Y.Modules)
    (hM : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf M) :
    tensorFunctor ((modulePullback π.toLRSHom.toShHom).obj M) ⋙ Scheme.Modules.pushforward π ≅
      Scheme.Modules.pushforward π ⋙ tensorFunctor M :=
  have : DCAG.SheafOfModules.IsInvertible Y.toRingedSpace.sheaf.obj
    (DCAG.RingedSpace.structureRingSheaf Y.toRingedSpace).property M := hM
  (NatIso.ofComponents (fun G ↦
    @asIso _ _ _ _ _ (DCAG.ProjectionFormula.isIso_projectionFormulaMap π.toLRSHom.toShHom G M))
    fun g ↦ projectionFormulaMap'_natural_left π.toLRSHom.toShHom g M).symm

/-- `Rⁿπ_*(G ⊗ π^*M) ≅ Rⁿπ_*G ⊗ M` for an invertible module `M`. -/
def rightDerivedTensorPullbackIso {W Y : Scheme.{u}} (π : W ⟶ Y) (G : W.Modules) (M : Y.Modules)
    (hM : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf M) (n : ℕ) :
    ((Scheme.Modules.pushforward π).rightDerived n).obj
        (schemeTensor W G ((modulePullback π.toLRSHom.toShHom).obj M)) ≅
      schemeTensor Y (((Scheme.Modules.pushforward π).rightDerived n).obj G) M :=
  have := isEquivalence_tensorFunctor M hM
  have := isEquivalence_tensorFunctor ((modulePullback π.toLRSHom.toShHom).obj M)
    (DCAG.RingedSpace.modulePullback_isInvertible _ M)
  have : (tensorFunctor M).Additive := Functor.additive_of_preserves_binary_products _
  have : (tensorFunctor ((modulePullback π.toLRSHom.toShHom).obj M)).Additive :=
    Functor.additive_of_preserves_binary_products _
  (DCAG.RightDerivedTransport.rightDerivedPrecomposeEquivObjIso
      (tensorFunctor ((modulePullback π.toLRSHom.toShHom).obj M))
      (Scheme.Modules.pushforward π) G n).symm ≪≫
    (Functor.rightDerivedIsoOfNatIso (tensorPullbackCompPushforwardIso π M hM) n).app G ≪≫
    (Functor.rightDerivedCompIso (Scheme.Modules.pushforward π) (tensorFunctor M) n).app G

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (fX : X ⟶ Spec (.of k)) (fY : Y ⟶ Spec (.of k))

/-- **`Rⁿp₂_* p₁^*N ≅ fY^* RⁿfX_* N`** by flat base change. -/
def rightDerivedSndPullbackIso [QuasiCompact fX] [QuasiSeparated fX] (N : X.Modules)
    [N.IsQuasicoherent] (n : ℕ) :
    ((Scheme.Modules.pushforward (pullback.snd fX fY)).rightDerived n).obj
        ((modulePullback (pullback.fst fX fY).toLRSHom.toShHom).obj N) ≅
      (modulePullback fY.toLRSHom.toShHom).obj
        (((Scheme.Modules.pushforward fX).rightDerived n).obj N) :=
  haveI := flat_of_spec_field fY
  (derivedPlusToStandardObj _ _ n).symm ≪≫
    (DCAG.AlgebraicGeometry.FlatBaseChangeDerived.higherBaseChangeIso
      (IsPullback.of_hasPullback fX fY) N n).symm ≪≫
    (modulePullback fY.toLRSHom.toShHom).mapIso
      (derivedPlusToStandardObj (Scheme.Modules.pushforward fX) N n)

/-- A quasi-coherent module `V` on the spectrum of a field `k` has `f^*V ⊗ M` isomorphic to a
coproduct of copies of `M`, on a basis of the sections of `V`. -/
theorem nonempty_tensor_pullback_iso_sigma {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k))
    (V : (Spec (.of k)).Modules) [V.IsQuasicoherent] (M : Y.Modules)
    (hM : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf M) :
    Nonempty (schemeTensor Y ((modulePullback f.toLRSHom.toShHom).obj V) M ≅
      ∐ fun _ : Module.Basis.ofVectorSpaceIndex k (moduleSpecΓFunctor.obj V) ↦ M) :=
  have := isEquivalence_tensorFunctor M hM
  ⟨(tensorFunctor M).mapIso (((DCAG.ProjectiveBundleQuotients.pullbackIso f).app V).symm ≪≫
    (Scheme.Modules.pullback f).mapIso (isoFreeOfSpecField V) ≪≫
      Scheme.Modules.pullbackFreeIso f _) ≪≫
    PreservesCoproduct.iso (tensorFunctor M) (fun _ ↦ SheafOfModules.unit Y.ringCatSheaf) ≪≫
      Sigma.mapIso fun _ ↦
        DCAG.SheafOfModules.Invertible.tensorProductLeftUnitor Y.presheaf Y.ringCatIsSheaf M⟩

/-- `f^*V ⊗ M` is zero if `V` has no sections. -/
theorem isZero_tensor_pullback {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k))
    (V : (Spec (.of k)).Modules) [V.IsQuasicoherent] (M : Y.Modules)
    (hM : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf M)
    (hV : IsZero (moduleSpecΓFunctor.obj V)) :
    IsZero (schemeTensor Y ((modulePullback f.toLRSHom.toShHom).obj V) M) := by
  obtain ⟨e⟩ := nonempty_tensor_pullback_iso_sigma f V M hM
  have := ModuleCat.subsingleton_of_isZero hV
  have : IsEmpty (Module.Basis.ofVectorSpaceIndex k (moduleSpecΓFunctor.obj V)) :=
    ⟨fun i ↦ (Module.Basis.ofVectorSpace k (moduleSpecΓFunctor.obj V)).ne_zero i
      (Subsingleton.elim _ _)⟩
  exact ((IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun i ↦ isEmptyElim i)).of_iso e

/-- `f^*V ⊗ M` has no sections if `M` has none and those of `V` are finite. -/
theorem isZero_sections_tensor_pullback {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k))
    (V : (Spec (.of k)).Modules) [V.IsQuasicoherent] [V.IsFiniteType] (M : Y.Modules)
    (hM : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf M)
    (h0 : IsZero ((moduleGlobalSections Y).obj M)) :
    IsZero ((moduleGlobalSections Y).obj
      (schemeTensor Y ((modulePullback f.toLRSHom.toShHom).obj V) M)) := by
  obtain ⟨e⟩ := nonempty_tensor_pullback_iso_sigma f V M hM
  have := DCAG.AlgebraicGeometry.CoherentTFAE.finite_moduleSpecΓ V
  have : Finite (Module.Basis.ofVectorSpaceIndex k (moduleSpecΓFunctor.obj V)) :=
    Module.Finite.finite_basis (Module.Basis.ofVectorSpace k (moduleSpecΓFunctor.obj V))
  refine .of_iso ?_ ((moduleGlobalSections Y).mapIso e ≪≫
    PreservesCoproduct.iso (moduleGlobalSections Y) _)
  exact (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun _ ↦ h0.eq_of_src _ _)

/-- The higher direct images of a coherent module under a proper morphism to the spectrum of a field
are quasi-coherent and of finite type. -/
theorem isQuasicoherent_and_isFiniteType_rightDerived_pushforward [IsProper fX] (N : X.Modules)
    [N.IsCoherent] (n : ℕ) :
    (((Scheme.Modules.pushforward fX).rightDerived n).obj N).IsQuasicoherent ∧
      (((Scheme.Modules.pushforward fX).rightDerived n).obj N).IsFiniteType := by
  have := ProperCoherenceWitness.isCoherent_higherDirectImage fX N n
  let e := @derivedPlusToStandardObj _ _ _ _ _ _ (HasDerivedCategory.standard _)
    (HasDerivedCategory.standard _) _ (Scheme.Modules.pushforward fX) _ N n
  exact (isCoherent_iff_isQuasicoherent_and_isFiniteType _).1
    (DCAG.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso e.symm)

/-- **The Künneth formula in degree one without `H⁰`**: if `N` on `X` and the invertible module `M`
on `Y` have no nonzero global sections, then `H¹(X ×_k Y, p₁^*N ⊗ p₂^*M) = 0`. -/
theorem isZero_H1_tensor_pullback [IsProper fX] (N : X.Modules) [N.IsCoherent] (M : Y.Modules)
    (hM : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf M)
    (hN0 : IsZero ((moduleGlobalSections X).obj N))
    (hM0 : IsZero ((moduleGlobalSections Y).obj M)) :
    IsZero (((moduleGlobalSections (pullback fX fY)).rightDerived 1).obj
      (schemeTensor (pullback fX fY)
        ((modulePullback (pullback.fst fX fY).toLRSHom.toShHom).obj N)
        ((modulePullback (pullback.snd fX fY).toLRSHom.toShHom).obj M))) := by
  have := flat_of_spec_field fX
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian fX
  have := ((isCoherent_iff_isQuasicoherent_and_isFiniteType N).1 ‹_›).1
  have hR := isQuasicoherent_and_isFiniteType_rightDerived_pushforward fX N
  have (n : ℕ) := (hR n).1
  have := (hR 1).2
  let π := pullback.snd fX fY
  let G := schemeTensor (pullback fX fY)
    ((modulePullback (pullback.fst fX fY).toLRSHom.toShHom).obj N)
    ((modulePullback π.toLRSHom.toShHom).obj M)
  have e (n : ℕ) := rightDerivedTensorPullbackIso π
    ((modulePullback (pullback.fst fX fY).toLRSHom.toShHom).obj N) M hM n ≪≫
      (tensorFunctor M).mapIso (rightDerivedSndPullbackIso fX fY N n)
  have hV : IsZero (moduleSpecΓFunctor.obj
      (((Scheme.Modules.pushforward fX).rightDerived 0).obj N)) := by
    have : Subsingleton (moduleSpecΓFunctor.obj ((Scheme.Modules.pushforward fX).obj N)) :=
      (ModuleCat.subsingleton_of_isZero hN0 : Subsingleton ((moduleGlobalSections X).obj N))
    exact (ModuleCat.isZero_of_subsingleton _).of_iso (moduleSpecΓFunctor.mapIso
      ((Scheme.Modules.pushforward fX).rightDerivedZeroIsoSelf.app N))
  have h₀ : IsZero ((Scheme.Modules.pushforward π).obj G) :=
    (isZero_tensor_pullback fY _ M hM hV).of_iso
      (((Scheme.Modules.pushforward π).rightDerivedZeroIsoSelf.app G).symm ≪≫ e 0)
  have h₁ : IsZero ((moduleGlobalSections Y).obj
      (((Scheme.Modules.pushforward π).rightDerived 1).obj G)) :=
    (isZero_sections_tensor_pullback fY _ M hM hM0).of_iso ((moduleGlobalSections Y).mapIso (e 1))
  have h := (exact_leray₁_leray₂ π G).isZero_of_both_zeros
    ((((moduleGlobalSections Y).rightDerived 1).map_isZero h₀).eq_of_src _ _) (h₁.eq_of_tgt _ _)
  have h' : Subsingleton ((ModuleCat.restrictScalars π.appTop.hom).obj
      (((moduleGlobalSections (pullback fX fY)).rightDerived 1).obj G)) :=
    ModuleCat.subsingleton_of_isZero h
  exact @ModuleCat.isZero_of_subsingleton _ _ _ h'

end Tensor

end DCAG.KunnethLowDegree
