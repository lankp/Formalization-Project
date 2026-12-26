/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.IntegralTransform.Kernels.Diagonal
import FourierMukai.IntegralTransform.Kernels.ProjectionShift
import FourierMukai.Mates.Delta

/-!
# The transform of the diagonal and the shift

For a proper morphism `f : Y ⟶ S'` of algebraic spaces with diagonal `Δ : Y ⟶ Y ×_{S'} Y`, the
integral transform `Φ_{RΔ_*𝒪_Y}` is isomorphic to the identity on `D_qc(Y)` ([GL26, Lemma 2.25]).
The comparison is constructed here with the pulled-back factor on the left, as the integral
transform is written, and shown to commute with the shifts, so that it is a 2-morphism of the
2-category of triangulated categories.

## Main definitions

* `FourierMukai.IntegralTransform.diagTransLeft`: the comparison `Φ_{RΔ_*𝒪_Y} ⟶ 𝟭` on `D(𝒪_Y)`.

## Main results

* `FourierMukai.IntegralTransform.commShift_diagTransLeft`: it commutes with the shifts.
* `FourierMukai.IntegralTransform.isIso_diagTransLeft_app`: it is invertible at the objects of
  `D_qc(Y)`.

## References

* [GL26] Lemma 2.25 (`lem:funct_on_kernel`).
* [Stacks Project, Tag 08IN](https://stacks.math.columbia.edu/tag/08IN)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.IntegralTransform

open FourierMukai.AlgebraicSpace

open FourierMukai.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {S' Y : AlgebraicSpaces B S hS} (f : Y ⟶ S')

/-- The identification of `Lg^*` with `Lg'^*` for `g = g'` commutes with the shifts. -/
theorem commShift_eqToHom_pull {X Z : AlgebraicSpaces B S hS} {g g' : X ⟶ Z} (h : g = g')
    (h' : pull g = pull g') : NatTrans.CommShift (eqToHom h') ℤ := by
  subst h
  rw [eqToHom_refl]
  infer_instance

/-- The identification of `Rg_*` with `Rg'_*` for `g = g'` commutes with the shifts. -/
theorem commShift_eqToHom_push {X Z : AlgebraicSpaces B S hS} {g g' : X ⟶ Z} (h : g = g')
    (h' : push g = push g') : NatTrans.CommShift (eqToHom h') ℤ := by
  subst h
  rw [eqToHom_refl]
  infer_instance

/-- `LΔ^* Lp^* ≅ 𝟭` commutes with the shifts, for a section `Δ` of `p`. -/
instance commShift_sectionPullIso {W : AlgebraicSpaces B S hS} (Δ : Y ⟶ W) (p : W ⟶ Y)
    (hp : Δ ≫ p = 𝟙 Y) : NatTrans.CommShift (sectionPullIso Δ p hp).hom ℤ := by
  have := Mates.delta_pullComp Δ p
  have := Mates.delta_pullId Y
  have := commShift_eqToHom_pull hp (congr_arg pull hp)
  exact inferInstanceAs (NatTrans.CommShift ((pullComp B S hS Δ p).inv ≫
    eqToHom (congr_arg pull hp) ≫ ((canon B S hS).idIso Y).hom) ℤ)

/-- `Rq_* RΔ_* ≅ 𝟭` commutes with the shifts, for a section `Δ` of `q`. -/
instance commShift_sectionPushIso {W : AlgebraicSpaces B S hS} (Δ : Y ⟶ W) (q : W ⟶ Y)
    (hq : Δ ≫ q = 𝟙 Y) : NatTrans.CommShift (sectionPushIso Δ q hq).hom ℤ := by
  have h₁ : NatTrans.CommShift (canonicalPushComp Δ q).hom ℤ :=
    pullPseudofunctor_pushComp B S hS Δ q ▸ Mates.delta_pushComp Δ q
  have h₂ := Mates.delta_pushId Y
  have h₃ := commShift_eqToHom_push hq (congr_arg push hq)
  let b : push (𝟙 Y) ≅ 𝟭 (D B S hS Y) := (pullPushData B S hS).pushId Y
  have : NatTrans.CommShift b.hom ℤ := h₂
  exact inferInstanceAs (NatTrans.CommShift
    ((canonicalPushComp Δ q).inv ≫ eqToHom (congr_arg push hq) ≫ b.hom) ℤ)

/-- **The right unit law commutes with the shifts** (AxiomMath's
`Stacks.SheafOfModules.unitNatIso_commShift`). -/
instance commShift_tensorRightUnitor (X : AlgebraicSpaces B S hS) :
    NatTrans.CommShift (tensorRightUnitor X).hom ℤ :=
  Stacks.SheafOfModules.unitNatIso_commShift _

/-- The projection formula for the diagonal: the map
`A ⊗^𝐋 RΔ_*𝒪_Y ⟶ RΔ_*(LΔ^*A ⊗^𝐋 𝒪_Y) ≅ RΔ_*LΔ^*A`, natural in `A`. -/
def diagKernelTensor : (tensor (pullback f f)).flip.obj (diagKernel f) ⟶
    pull (pullback.diagonal f) ⋙ push (pullback.diagonal f) :=
  projNatLeft (pullback.diagonal f) (structureObj Y) ≫
    Functor.whiskerLeft (pull (pullback.diagonal f))
      (Functor.whiskerRight (tensorRightUnitor Y).hom (push (pullback.diagonal f)) ≫
        (Functor.leftUnitor (push (pullback.diagonal f))).hom)

/-- The map `A ⊗^𝐋 RΔ_*𝒪_Y ⟶ RΔ_*LΔ^*A` commutes with the shifts. -/
instance commShift_diagKernelTensor : NatTrans.CommShift (diagKernelTensor f) ℤ := by
  unfold diagKernelTensor
  infer_instance

/-- The map `A ⊗^𝐋 RΔ_*𝒪_Y ⟶ RΔ_*LΔ^*A` is invertible for `A` in `D_qc`, if `f` is proper. -/
theorem isIso_diagKernelTensor_app (hf : IsProperHom f) {A : D B S hS (pullback f f)}
    (hA : Dqc _ A) : IsIso ((diagKernelTensor f).app A) := by
  have h₁ : IsIso ((projNatLeft (pullback.diagonal f) (structureObj Y)).app A) :=
    isIso_projNatLeft_app _ (isQuasiCompact_diagonal f hf) (isQuasiSeparated_diagonal f)
      (Dqc_structureObj Y) hA
  have h₂ : IsIso (Functor.whiskerLeft (pull (pullback.diagonal f))
      (Functor.whiskerRight (tensorRightUnitor Y).hom (push (pullback.diagonal f)) ≫
        (Functor.leftUnitor (push (pullback.diagonal f))).hom)) := inferInstance
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ (inferInstanceAs (IsIso (NatTrans.app _ A)))

/-- `Rp₂_* RΔ_* LΔ^* Lp₁^* ≅ 𝟭`, as `p₁Δ` and `p₂Δ` are the identity. -/
def diagEnd : pull (pullback.fst f f) ⋙ (pull (pullback.diagonal f) ⋙
    push (pullback.diagonal f)) ⋙ push (pullback.snd f f) ≅ 𝟭 (D B S hS Y) :=
  Functor.isoWhiskerLeft (pull (pullback.fst f f)) (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (pull (pullback.diagonal f))
      (sectionPushIso (pullback.diagonal f) (pullback.snd f f) (pullback.diagonal_snd f)) ≪≫
        Functor.rightUnitor _) ≪≫
          sectionPullIso (pullback.diagonal f) (pullback.fst f f) (pullback.diagonal_fst f)

/-- `Rp₂_* RΔ_* LΔ^* Lp₁^* ≅ 𝟭` commutes with the shifts. -/
instance commShift_diagEnd : NatTrans.CommShift (diagEnd f).hom ℤ := by
  simp only [diagEnd, Iso.trans_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

/-- **The comparison `Φ_{RΔ_*𝒪_Y} ⟶ 𝟭`** on `D(𝒪_Y)`, by the projection formula for the diagonal:
`Rp₂_*(Lp₁^*E ⊗^𝐋 RΔ_*𝒪_Y) ⟶ Rp₂_*RΔ_*(LΔ^*Lp₁^*E ⊗^𝐋 𝒪_Y) ≅ E`. -/
def diagTransLeft : transformOver f f (diagKernel f) ⟶ 𝟭 (D B S hS Y) :=
  (spanTransformIsoComp (pullback.fst f f) (pullback.snd f f) (diagKernel f)).hom ≫
    Functor.whiskerLeft (pull (pullback.fst f f))
      (Functor.whiskerRight (diagKernelTensor f) (push (pullback.snd f f))) ≫ (diagEnd f).hom

/-- **The comparison `Φ_{RΔ_*𝒪_Y} ⟶ 𝟭` commutes with the shifts**: it is a 2-morphism of the
2-category of triangulated categories. -/
instance commShift_diagTransLeft : NatTrans.CommShift (diagTransLeft f) ℤ := by
  have h₁ := spanTransformIsoComp_hom_commShift (pullback.fst f f) (pullback.snd f f)
    (diagKernel f)
  have h₂ : NatTrans.CommShift (Functor.whiskerLeft (pull (pullback.fst f f))
      (Functor.whiskerRight (diagKernelTensor f) (push (pullback.snd f f))) ≫ (diagEnd f).hom) ℤ :=
    inferInstance
  exact @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂

/-- **[GL26, Lemma 2.25]**, invertibility: the comparison `Φ_{RΔ_*𝒪_Y} ⟶ 𝟭` is invertible at every
object of `D_qc(Y)`, if `f` is proper. -/
theorem isIso_diagTransLeft_app (hf : IsProperHom f) {E : D B S hS Y} (hE : Dqc Y E) :
    IsIso ((diagTransLeft f).app E) := by
  have h₁ := isIso_diagKernelTensor_app f hf
    (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS
      (pullback.fst f f) E hE)
  have h₂ : IsIso ((push (pullback.snd f f)).map ((diagKernelTensor f).app
    ((pull (pullback.fst f f)).obj E))) := Functor.map_isIso _ _
  exact @IsIso.comp_isIso _ _ _ _ _ _ _
    ((spanTransformIsoComp (pullback.fst f f) (pullback.snd f f) (diagKernel f)).app E).isIso_hom
    (@IsIso.comp_isIso _ _ _ _ _ _ _ h₂ (inferInstanceAs (IsIso ((diagEnd f).hom.app E))))

end FourierMukai.IntegralTransform
