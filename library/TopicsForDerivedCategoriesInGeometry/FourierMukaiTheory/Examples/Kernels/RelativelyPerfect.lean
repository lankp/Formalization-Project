/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.DualNumberSpectrum
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Schemes.Hypersurfaces
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Defs
import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.ProperOverField
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.MorphismProperties
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Noetherian
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.NoetherianPermanence
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.Permanence
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.StructureSheaf.Basic
import Preliminaries.CommutativeAlgebra.TrivSqZeroExt
import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.BaseChangeCoherent
import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.PreservationCriterion
import TopicsForDerivedCategoriesInGeometry.BaseChange.Properness.CoherentTestObjects
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.DualNumbers
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Kernels.Equivalence
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.NonSmoothCubic
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.FourierMukaiKernel
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.CubeComposition
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.NotionsNonVacuity
import TopicsForDerivedCategoriesInGeometry.Perfectness.Characterization
import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.FiniteTorDimension
import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Locality
import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.StructureSheaf

/-!
# Relative perfectness on examples

Let `k` be a field and `X = Spec k[ε]`.

* For the closed immersion `i : Spec k ⟶ X`, the structure sheaf is not `i`-perfect: some
  `A ∈ Dᵇ_coh(X)` has `Li^*A` unbounded.  So the transform `Li^*` preserves perfect complexes and
  not `Dᵇ_coh`.
* The kernel of the identity functor of `Dᵇ_coh(X)`, for `X` over `k`, is relatively perfect over
  both factors after every base change, and it is not perfect.

## Main results

* `DCAG.Examples.not_isRelativelyPerfect_structureDerived_hypersurfaceι_eps`
* `DCAG.Examples.transformOver_structureObj_hypersurfaceι_eps`
* `DCAG.Examples.isRelPerfOver_baseChangeKernel_diagKernel_dualNumber`

### Hypotheses shown to hold together

* [GL26, Theorem 1.3]: a pseudo-coherent object that satisfies none of the three conditions.
* [GL26, Corollary 1.4]: a kernel in `Dᵇ_coh` that is relatively perfect over the second factor and
  not over the first.
* [GL26, Corollary 1.4 and Theorem 1.5]: a kernel that is relatively perfect and not perfect.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries
  DCAG.IntegralTransform DCAG.Openness DCAG.RelativelyPerfect
open scoped DualNumber

namespace DCAG.Examples

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {k : Type u} [Field k]
  (hk : B.Contains (Spec (.of k))) (hε : B.Contains (Spec (.of k[ε]))) (σ : Spec (.of k[ε]) ⟶ S)

/-- For the closed immersion `i : Spec k ⟶ Spec k[ε]`, the structure sheaf `𝒪` of `Spec k` is not
`i`-perfect and not `i`-quasi-perfect, and there is an `A` in `D^b_coh(Spec k[ε])` for which
`𝒪 ⊗^L Li^*A` is not in `D^b_coh(Spec k)`. -/
theorem not_isRelativelyPerfect_structureDerived_hypersurfaceι_eps :
    let i := hypersurfaceι hS hε σ (DualNumber.eps : k[ε])
    ¬ IsRelativelyPerfect i (structureDerived _) ∧
      ¬ IsQuasiPerfect i (structureDerived _) ∧
      ∃ A, DbCoh _ A ∧ ¬ DbCoh _ (tensorObj (structureDerived _) ((pull i).obj A)) := by
  intro i
  have : _root_.AlgebraicGeometry.IsNoetherian
      ((BigFppfOver.toScheme B S hS).obj (specObject hS hε σ)) :=
    inferInstanceAs (_root_.AlgebraicGeometry.IsNoetherian (Spec (.of k[ε])))
  have hX := isNoetherian_yoneda_of_isNoetherian (specObject hS hε σ)
  have hi := isProperHom_hypersurfaceι (hS := hS) hε σ (DualNumber.eps : k[ε])
  have hY := BaseChange.isNoetherianSpace_of_isProperHom i hX hi
  have h := ((hasGlobalFiniteTorDimension_tfae i hY.1).out 1 2).not.1
    (not_hasGlobalFiniteTorDimension_hypersurfaceι_eps (hS := hS) hε σ)
  have hO := Perfectness.perf_le_dbCoh hY.1 _ (isPerfect_unit _)
  have t := BaseChange.isRelativelyPerfect_tfae i hX hY hi _ hO.1.2 hO.2
  refine ⟨h, (t.out 1 3).not.1 h, ?_⟩
  have h' := (t.out 1 2).not.1 h
  push Not at h'
  exact h'

/-- Let `X = Spec k[ε]`, let `i : Spec k ⟶ X` be the closed immersion, and `K = 𝒪` on
`X ×_X Spec k ≅ Spec k`, a kernel in `D^b_coh` whose transform is `Li^*`.  This transform preserves
`Perf`, and it sends some object of `D^b_coh(X)` to one that is not in `D^b_coh(Spec k)`. -/
theorem transformOver_structureObj_hypersurfaceι_eps :
    let i := hypersurfaceι hS hε σ (DualNumber.eps : k[ε])
    let K := structureObj (pullback (𝟙 _) i)
    DbCoh _ K ∧ (∀ A, Perf _ A → Perf _ ((transformOver (𝟙 _) i K).obj A)) ∧
      ∃ A, DbCoh _ A ∧ ¬ DbCoh _ ((transformOver (𝟙 _) i K).obj A) := by
  intro i K
  have : _root_.AlgebraicGeometry.IsNoetherian
      ((BigFppfOver.toScheme B S hS).obj (specObject hS hε σ)) :=
    inferInstanceAs (_root_.AlgebraicGeometry.IsNoetherian (Spec (.of k[ε])))
  have hX := isNoetherian_yoneda_of_isNoetherian (specObject hS hε σ)
  have hi := isProperHom_hypersurfaceι (hS := hS) hε σ (DualNumber.eps : k[ε])
  have hY := BaseChange.isNoetherianSpace_of_isProperHom i hX hi
  have hP := BaseChange.isNoetherianSpace_of_isProperHom (pullback.snd (𝟙 _) i)
    hY (BaseChange.isProperHom_snd (isProperHom_id _))
  have hK : DbCoh _ K := Elliptic.dbCoh_structureObj _
  have t := BaseChange.isRelativelyPerfect_iff_transformOver_preserves (𝟙 _) i
    hX (isProperHom_id _) hi K (AlgebraicSpace.dminusCoh_of_dbCoh hP hK)
  let e := asIso (pullback.snd (𝟙 _) i)
  refine ⟨hK, t.2.1 (isRelativelyPerfect_structureObj_of_isFlatHom _
    (Openness.isFlatHom_of_iso e)), ?_⟩
  by_contra h
  push Not at h
  refine (not_isRelativelyPerfect_structureDerived_hypersurfaceι_eps (hS := hS) hε σ).1 ?_
  refine isRelativelyPerfect_of_iso (Elliptic.pullStructureIso e.inv)
    (Openness.isRelativelyPerfect_pull_of_isoSquare (pullback.fst (𝟙 _) i) i e.symm (Iso.refl _) ?_
      (t.1.2 h))
  rw [Iso.symm_hom, Iso.eq_inv_comp, Iso.refl_hom, Category.comp_id]
  exact pullback.condition.symm.trans (Category.comp_id _)

variable (τ : Spec (.of k) ⟶ S)

/-- Let `f : Spec k[ε] ⟶ Spec k` and let `K` be the kernel of the identity functor.  Then `K` is not
perfect, its transform preserves `D^b_coh` and `Perf`, and for every Noetherian `T` over `Spec k`
its derived base change is relatively perfect over both factors. -/
theorem isRelPerfOver_baseChangeKernel_diagKernel_dualNumber :
    let f := overFieldHom hS hk τ (dualNumberHom k)
    ¬ Perf _ (diagKernel f) ∧
      (∀ A, DbCoh _ A → DbCoh _ ((transformOver f f (diagKernel f)).obj A)) ∧
      (∀ A, Perf _ A → Perf _ ((transformOver f f (diagKernel f)).obj A)) ∧
      ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ _), IsNoetherianSpace T →
        IsRelPerfOverFst (pullback.snd f t) (pullback.snd f t)
            (baseChangeKernel f f t (diagKernel f)) ∧
          IsRelPerfOverSnd (pullback.snd f t) (pullback.snd f t)
            (baseChangeKernel f f t (diagKernel f)) := by
  intro f
  have hT := AlgebraicSpace.isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := τ)
  have hf := isProperHom_overFieldHom (hS := hS) hk τ (dualNumberHom k)
  have hfl := isFlatHom_overFieldHom (hS := hS) hk τ (dualNumberHom k)
  have hK := Invariance.IsFourierMukaiKernel.diagKernel hT hf
  have hp := isRelPerfOver_of_isFourierMukaiKernel hT hf hf hK
  have hP := BaseChange.isNoetherianSpace_of_isProperHom (pullback.snd f f)
    (BaseChange.isNoetherianSpace_of_isProperHom f hT hf)
    (BaseChange.isProperHom_snd hf)
  have hpr := BaseChange.isRelativelyPerfect_iff_transformOver_preserves f f hT
    hf hf _ (AlgebraicSpace.dminusCoh_of_dbCoh hP hK.1)
  have hbc := BaseChange.isRelPerfOver_baseChangeKernel_tfae f f hT hf hfl hf
    hfl hK.1
  have h₁ := (hbc.1.out 1 2).1 hp.1
  have h₂ := (hbc.2.out 1 2).1 hp.2
  exact ⟨not_perf_diagKernel_dualNumber hk τ, hpr.1.1 hp.1, hpr.2.1 hp.2, fun T t hN ↦
    ⟨h₁ T t hN, h₂ T t hN⟩⟩

end DCAG.Examples
