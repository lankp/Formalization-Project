/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.IntegralTransform.Kernels.Diagonal
public import FourierMukai.IntegralTransform.Kernels.ProjectionShift
public import FourierMukai.Mates.Delta

/-!
# The transform of the diagonal and the shift

For a proper morphism `f : Y ⟶ S'` of algebraic spaces with diagonal `Δ : Y ⟶ Y ×_{S'} Y`, the
integral transform `Φ_{RΔ_*𝒪_Y}` is isomorphic to the identity on `D_qc(Y)` ([GL26, Lemma 2.25]).
The comparison is constructed here with the pulled-back factor on the left, as the integral
transform is written, and shown to commute with the shifts, so that it is a 2-morphism of the
2-category of triangulated categories.

## Main definitions

* `FourierMukai.IntegralTransform.sectionTransLeft`: the comparison `Rq_*(Lp^*(-) ⊗^𝐋 RΔ_*𝒪_Y) ⟶ 𝟭`
  for a common section `Δ` of `p` and `q`.
* `FourierMukai.IntegralTransform.diagTransLeft`: its value at the diagonal, the
  comparison `Φ_{RΔ_*𝒪_Y} ⟶ 𝟭` on `D(𝒪_Y)`.

## Main results

* `FourierMukai.IntegralTransform.commShift_diagTransLeft`: it commutes with the shifts.
* `FourierMukai.IntegralTransform.isIso_diagTransLeft_app`: it is invertible at the objects of
  `D_qc(Y)`.

## References

* [GL26] Lemma 2.25 (`lem:funct_on_kernel`).
* [Stacks Project, Tag 08IN](https://stacks.math.columbia.edu/tag/08IN)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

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
    eqToHom (congr_arg pull hp) ≫ ((DerivedPullbackComposition.canonical B S hS).idIso Y).hom) ℤ)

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

/-! ### The comparison for a section -/

section Section

variable {W : AlgebraicSpaces B S hS} (Δ : Y ⟶ W) (p q : W ⟶ Y) (hp : Δ ≫ p = 𝟙 Y)
  (hq : Δ ≫ q = 𝟙 Y)

/-- The projection formula for `Δ : Y ⟶ W`: the map
`A ⊗^𝐋 RΔ_*𝒪_Y ⟶ RΔ_*(LΔ^*A ⊗^𝐋 𝒪_Y) ≅ RΔ_*LΔ^*A`, natural in `A`. -/
def sectionTensor : (tensor W).flip.obj ((push Δ).obj (structureObj Y)) ⟶ pull Δ ⋙ push Δ :=
  projNatLeft Δ (structureObj Y) ≫ Functor.whiskerLeft (pull Δ)
    (Functor.whiskerRight (tensorRightUnitor Y).hom (push Δ) ≫ (Functor.leftUnitor (push Δ)).hom)

/-- The map `A ⊗^𝐋 RΔ_*𝒪_Y ⟶ RΔ_*LΔ^*A` commutes with the shifts. -/
instance commShift_sectionTensor : NatTrans.CommShift (sectionTensor Δ) ℤ := by
  unfold sectionTensor
  infer_instance

/-- The map `A ⊗^𝐋 RΔ_*𝒪_Y ⟶ RΔ_*LΔ^*A` is invertible for `A` in `D_qc`, if `Δ` is quasi-compact
and quasi-separated. -/
theorem isIso_sectionTensor_app (hqc : IsQuasiCompact B S hS Δ.hom)
    (hqs : IsQuasiSeparated B S hS Δ.hom) {A : D B S hS W} (hA : Dqc W A) :
    IsIso ((sectionTensor Δ).app A) := by
  have h₁ : IsIso ((projNatLeft Δ (structureObj Y)).app A) :=
    isIso_projNatLeft_app _ hqc hqs (Dqc_structureObj Y) hA
  have h₂ : IsIso (Functor.whiskerLeft (pull Δ) (Functor.whiskerRight (tensorRightUnitor Y).hom
      (push Δ) ≫ (Functor.leftUnitor (push Δ)).hom)) := inferInstance
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ (inferInstanceAs (IsIso (NatTrans.app _ A)))

/-- `Rq_* RΔ_* LΔ^* Lp^* ≅ 𝟭`, for a common section `Δ` of `p` and `q`. -/
def sectionEnd : pull p ⋙ (pull Δ ⋙ push Δ) ⋙ push q ≅ 𝟭 (D B S hS Y) :=
  Functor.isoWhiskerLeft (pull p) (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (pull Δ) (sectionPushIso Δ q hq) ≪≫ Functor.rightUnitor _) ≪≫
      sectionPullIso Δ p hp

/-- `Rq_* RΔ_* LΔ^* Lp^* ≅ 𝟭` commutes with the shifts. -/
instance commShift_sectionEnd : NatTrans.CommShift (sectionEnd Δ p q hp hq).hom ℤ := by
  simp only [sectionEnd, Iso.trans_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

/-- The comparison `Rq_*(Lp^*(-) ⊗^𝐋 RΔ_*𝒪_Y) ⟶ 𝟭` on `D(𝒪_Y)`, for a common section `Δ` of `p` and
`q`, by the projection formula for `Δ`. -/
def sectionTransLeft : spanTransform p q ((push Δ).obj (structureObj Y)) ⟶ 𝟭 (D B S hS Y) :=
  (spanTransformIsoComp p q ((push Δ).obj (structureObj Y))).hom ≫
    Functor.whiskerLeft (pull p) (Functor.whiskerRight (sectionTensor Δ) (push q)) ≫
      (sectionEnd Δ p q hp hq).hom

/-- The comparison `Rq_*(Lp^*(-) ⊗^𝐋 RΔ_*𝒪_Y) ⟶ 𝟭` commutes with the shifts. -/
instance commShift_sectionTransLeft :
    NatTrans.CommShift (sectionTransLeft Δ p q hp hq) ℤ := by
  have h₁ := spanTransformIsoComp_hom_commShift p q ((push Δ).obj (structureObj Y))
  have h₂ : NatTrans.CommShift (Functor.whiskerLeft (pull p) (Functor.whiskerRight
      (sectionTensor Δ) (push q)) ≫ (sectionEnd Δ p q hp hq).hom) ℤ := inferInstance
  exact @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂

/-- The comparison `Rq_*(Lp^*(-) ⊗^𝐋 RΔ_*𝒪_Y) ⟶ 𝟭` is invertible at every object of `D_qc(Y)`, if
`Δ` is quasi-compact and quasi-separated. -/
theorem isIso_sectionTransLeft_app (hqc : IsQuasiCompact B S hS Δ.hom)
    (hqs : IsQuasiSeparated B S hS Δ.hom) {E : D B S hS Y} (hE : Dqc Y E) :
    IsIso ((sectionTransLeft Δ p q hp hq).app E) := by
  have h₁ := isIso_sectionTensor_app Δ hqc hqs
    (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS p E hE)
  have h₂ : IsIso ((push q).map ((sectionTensor Δ).app ((pull p).obj E))) :=
    Functor.map_isIso _ _
  exact @IsIso.comp_isIso _ _ _ _ _ _ _
    ((spanTransformIsoComp p q ((push Δ).obj (structureObj Y))).app E).isIso_hom
    (@IsIso.comp_isIso _ _ _ _ _ _ _ h₂ (inferInstanceAs (IsIso ((sectionEnd Δ p q hp hq).hom.app
      E))))

end Section

/-! ### The comparison for the diagonal -/

/-- **The comparison `Φ_{RΔ_*𝒪_Y} ⟶ 𝟭`** on `D(𝒪_Y)`, by the projection formula for the diagonal:
`Rp₂_*(Lp₁^*E ⊗^𝐋 RΔ_*𝒪_Y) ⟶ Rp₂_*RΔ_*(LΔ^*Lp₁^*E ⊗^𝐋 𝒪_Y) ≅ E`; `sectionTransLeft` for the
diagonal. -/
def diagTransLeft : transformOver f f (diagKernel f) ⟶ 𝟭 (D B S hS Y) :=
  sectionTransLeft (W := pullback f f) (pullback.diagonal f) (pullback.fst f f) (pullback.snd f f)
    (pullback.diagonal_fst f) (pullback.diagonal_snd f)

/-- **The comparison `Φ_{RΔ_*𝒪_Y} ⟶ 𝟭` commutes with the shifts**: it is a 2-morphism of the
2-category of triangulated categories. -/
instance commShift_diagTransLeft : NatTrans.CommShift (diagTransLeft f) ℤ :=
  commShift_sectionTransLeft (W := pullback f f) (pullback.diagonal f) (pullback.fst f f)
    (pullback.snd f f) (pullback.diagonal_fst f) (pullback.diagonal_snd f)

/-- **[GL26, Lemma 2.25]**, invertibility: the comparison `Φ_{RΔ_*𝒪_Y} ⟶ 𝟭` is invertible at every
object of `D_qc(Y)`, if `f` is proper. -/
theorem isIso_diagTransLeft_app (hf : IsProperHom f) {E : D B S hS Y} (hE : Dqc Y E) :
    IsIso ((diagTransLeft f).app E) := by
  have h := isIso_sectionTransLeft_app (W := pullback f f) (pullback.diagonal f) (pullback.fst f f)
    (pullback.snd f f) (pullback.diagonal_fst f) (pullback.diagonal_snd f)
    (isQuasiCompact_diagonal f hf) (isQuasiSeparated_diagonal f) hE
  -- `ι` is the identity; comparing the two values at `E` by unfolding is too slow for the kernel
  let ι : transformOver f f (diagKernel f) ≅
    spanTransform (pullback.fst f f) (pullback.snd f f) (diagKernel f) := Iso.refl _
  have e : diagTransLeft f = ι.hom ≫ sectionTransLeft (W := pullback f f) (pullback.diagonal f)
      (pullback.fst f f) (pullback.snd f f) (pullback.diagonal_fst f) (pullback.diagonal_snd f) :=
    (Category.id_comp (diagTransLeft f)).symm
  rw [e, NatTrans.comp_app]
  exact IsIso.comp_isIso' inferInstance h

end FourierMukai.IntegralTransform
