/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Noetherian
public import FourierMukai.AlgebraicSpace.RegularFibreProduct
public import FourierMukai.AlgebraicSpace.ResidueField.Defs
public import FourierMukai.Examples.EllipticFibration.FibreScheme
public import FourierMukai.Examples.ProjectiveBundle.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.ProjectiveBundle.LocallyFree
public import FourierMukai.Perfectness.RegularStalk
public import FourierMukai.SingularityCategory.ZeroKernel
public import StacksFrontier.AlgebraicGeometry.Spaces.Descent.Properties.Regular
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular

/-!
# Equivalences of singularity categories are not detected on fibres

Let `T` be a Noetherian scheme which is not regular and `ℰ` a vector bundle of positive rank on `T`;
the rank may vary.  The fibres of `P(ℰ) ⟶ T` are projective spaces over fields, hence regular, and
`P(ℰ)` is not regular.  So the endofunctor of `D_sg(P(ℰ))` defined by the zero kernel is not an
equivalence, although its base change to each fibre is an equivalence between trivial categories.

## Main results

* `FourierMukai.Examples.not_isEquivalence_and_isEquivalence_fibreTransformSg`: the example.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Example 1.2.
* [Stacks Project, Tag 06MK](https://stacks.math.columbia.edu/tag/06MK)

## Tags

singularity category, projective bundle, zero kernel, fibre
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open FourierMukai.SingularityCategory
open FourierMukai.AlgebraicSpace
open Stacks.RelativeProj

namespace FourierMukai.Examples

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (T : BigFppfOver B S hS)

/-- The spectrum of the residue field of a point of a scheme is a Noetherian algebraic space. -/
theorem isNoetherianSpace_residueFieldObject (y : (BigFppfOver.toScheme B S hS).obj T) :
    IsNoetherianSpace
      (Space.yonedaSpace B S hS (AlgebraicSpace.residueFieldObject T y)) :=
  have : _root_.AlgebraicGeometry.IsNoetherian
      ((BigFppfOver.toScheme B S hS).obj (AlgebraicSpace.residueFieldObject T y)) :=
    inferInstanceAs (_root_.AlgebraicGeometry.IsNoetherian (Spec _))
  AlgebraicSpace.isNoetherian_yoneda_of_isNoetherian _

/-- The morphism `Spec κ(y) ⟶ T` to a Noetherian scheme `T` is quasi-affine. -/
theorem isQuasiAffineHom_residueFieldHom
    (hT : IsNoetherianSpace (Space.yonedaSpace B S hS T))
    (y : (BigFppfOver.toScheme B S hS).obj T) :
    AlgebraicSpace.IsQuasiAffineHom (AlgebraicSpace.residueFieldHom T y) :=
  AlgebraicSpace.isQuasiAffineHom_of_isQuasiAffine hT.2.1
    (AlgebraicSpace.residueFieldObject T y) (inferInstanceAs (Scheme.IsQuasiAffine (Spec _))) _

variable (ℰ : ((BigFppfOver.toScheme B S hS).obj T).Modules)
  [SheafOfModules.IsFiniteLocallyFree.{u, u, u} ℰ]

/-- The projection `P(ℰ) ⟶ T` is proper. -/
theorem isProperHom_projectiveBundleHom : IsProperHom (projectiveBundleHom T ℰ) :=
  (Elliptic.isProper_yoneda_map_iff (projectiveBundleSiteHom T ℰ)).2
    (isProper_projectiveBundleToBase _ ℰ)

variable (hℰ : ∀ y, ℰ.fiberRank y ≠ 0)

include hℰ in
/-- If the fibres of `ℰ` are nonzero, then the projection `P(ℰ) ⟶ T` is flat. -/
theorem isFlatHom_projectiveBundleHom : IsFlatHom (projectiveBundleHom T ℰ) :=
  have := smooth_projectiveBundleToBase ℰ hℰ
  holdsOnEveryEtaleChart_yoneda_map B S hS AlgebraicGeometry.Flat.isEtaleLocalOnSourceAndTarget
    (projectiveBundleSiteHom T ℰ) (inferInstanceAs (Flat (projectiveBundleToBase _ ℰ)))

include hℰ in
/-- If `T` is not regular, then neither is `P(ℰ)` (Stacks, Tag 06MK). -/
theorem not_isRegularSpace_projectiveBundleObject
    [IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    (hT : ¬ AlgebraicGeometry.IsRegular ((BigFppfOver.toScheme B S hS).obj T)) :
    ¬ IsRegularSpace (Space.yonedaSpace B S hS (projectiveBundleObject T ℰ)) := fun h ↦
  hT ((isRegularSpace_yonedaSpace_iff T).1
    (hasEtaleLocalProperty_isRegular_of_isSurjective_of_isFlat B S hS
      (Space.yonedaSpace B S hS (projectiveBundleObject T ℰ)).2 (Space.yonedaSpace B S hS T).2
      (projectiveBundleHom T ℰ).hom (isFlatHom_projectiveBundleHom T ℰ hℰ)
      (isSurjective_yoneda_map B S hS (projectiveBundleSiteHom T ℰ)
        (surjective_projectiveBundleToBase ℰ hℰ))
      (hasEtaleLocalProperty_of_representable B S hS _ _ T (Iso.refl _) ‹_›) h))

include hℰ in
/-- The fibre of `P(ℰ)` at a point `y` of `T` is regular: it is smooth over `κ(y)`. -/
theorem isRegularSpace_pullback_projectiveBundleHom
    (y : (BigFppfOver.toScheme B S hS).obj T) :
    IsRegularSpace (Limits.pullback (projectiveBundleHom T ℰ)
      (AlgebraicSpace.residueFieldHom T y)) := by
  have := smooth_projectiveBundleToBase ℰ hℰ
  have sq := IsPullback.of_hasPullback (projectiveBundleToBase _ ℰ)
    (((BigFppfOver.toScheme B S hS).obj T).fromSpecResidueField y)
  let p : _ ⟶ Spec (.of (((BigFppfOver.toScheme B S hS).obj T).residueField y)) :=
    Limits.pullback.snd (projectiveBundleToBase _ ℰ) (Scheme.fromSpecResidueField _ y)
  have : Smooth p := MorphismProperty.of_isPullback (P := @Smooth) sq this
  exact (isRegularSpace_pullback_iff (projectiveBundleSiteHom T ℰ) _ sq).2
    (isRegular_of_smooth_over_field p)

/-- **Example 1.2.**  Let `T` be a Noetherian scheme which is not regular and `ℰ` a vector bundle on
`T` of positive rank.  The rank of `ℰ`, that is, the dimension of its fibre `ℰ ⊗ κ(y)`, is positive
at every point `y` of `T`; it may vary.  Let `Y₁ = Y₂ = P(ℰ)` and let `E` be the zero kernel on
`P(ℰ) ×_T P(ℰ)`.  Then `P(ℰ)` is not regular, and `Φ_E^sg : D_sg(P(ℰ)) ⥤ D_sg(P(ℰ))` is not an
equivalence.  For every point `y` of `T` the fibre `P(ℰ)_y` is regular, all objects of
`D_sg(P(ℰ)_y)` are zero, and the base change of `Φ_E^sg` to the fibre is an equivalence.

Source statement: "Suppose $S$ is a nonregular Noetherian scheme. Let $\mathcal{E}$ be a vector
bundle on $S$ of positive rank. Set $Y_1 = Y_2 = \mathbf{P}_S(\mathcal{E})$ and $E$ to be the zero
object. Since every fiber of $\mathbf{P}_S(\mathcal{E}) \to S$ is regular, the base change of
$\Phi_E^{\operatorname{sg}}$ to each fiber is an equivalence between trivial categories. However,
$\mathbf{P}_S(\mathcal{E})$ is not regular, so $\Phi_E^{\operatorname{sg}}$ itself is not an
equivalence." -/
@[paper Lan26g "1.2"]
theorem not_isEquivalence_and_isEquivalence_fibreTransformSg
    [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    (hT : ¬ AlgebraicGeometry.IsRegular ((BigFppfOver.toScheme B S hS).obj T)) :
    let f := projectiveBundleHom T ℰ
    let hN : IsNoetherianSpace (Space.yonedaSpace B S hS T) :=
      AlgebraicSpace.isNoetherian_yoneda_of_isNoetherian T
    let hf : IsProperHom f := isProperHom_projectiveBundleHom T ℰ
    let hfl : IsFlatHom f := isFlatHom_projectiveBundleHom T ℰ hℰ
    let h₀ := isZero_zero (D B S hS (Limits.pullback f f))
    (¬ IsRegularSpace (Space.yonedaSpace B S hS (projectiveBundleObject T ℰ)) ∧
      ¬ (transformSg f f hN hf hf (DbCoh_of_isZero h₀) (isRelativelyPerfect_of_isZero _ h₀)
        (isRelativelyPerfect_of_isZero _ h₀)).IsEquivalence) ∧
    ∀ y : (BigFppfOver.toScheme B S hS).obj T,
      IsRegularSpace (Limits.pullback f (AlgebraicSpace.residueFieldHom T y)) ∧
        (∀ A : Dsg (Limits.pullback f (AlgebraicSpace.residueFieldHom T y)), IsZero A) ∧
        (fibreTransformSg f f (AlgebraicSpace.residueFieldHom T y) hN
          (isNoetherianSpace_residueFieldObject T y)
          (isQuasiAffineHom_residueFieldHom T hN y) hf hfl hf hfl (DbCoh_of_isZero h₀)
          (isRelativelyPerfect_of_isZero _ h₀)
          (isRelativelyPerfect_of_isZero _ h₀)).IsEquivalence := by
  intro f hN hf hfl h₀
  have hP := not_isRegularSpace_projectiveBundleObject T ℰ hℰ hT
  refine ⟨⟨hP, fun h ↦ hP ((isEquivalence_transformSg_iff_of_isZero _ _ _ _ _ _ _ _ h₀).1 h).1⟩,
    fun y ↦ ?_⟩
  have hreg := isRegularSpace_pullback_projectiveBundleHom T ℰ hℰ y
  exact ⟨hreg,
    (isRegularSpace_iff_forall_isZero_dsg (BaseChange.isNoetherianSpace_of_isProperHom _
      (isNoetherianSpace_residueFieldObject T y) (BaseChange.isProperHom_snd hf))).1 hreg,
    (isEquivalence_fibreTransformSg_iff_of_isZero _ _ _ _ _ _ _ _ _ _ _ _ _ h₀).2 ⟨hreg, hreg⟩⟩

end FourierMukai.Examples
