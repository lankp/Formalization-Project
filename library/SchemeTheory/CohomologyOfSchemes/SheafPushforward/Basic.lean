/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SheafPushforward/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineHigherDirectImage.Natural
public import SchemeTheory.CohomologyOfSchemes.Cech.AffineVanishing
public import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
public import SchemeTheory.CohomologyOfSchemes.IdealPushforwardAffine
public import SchemeTheory.PropertiesOfSchemes.IdealPowerMultiple
public import SchemeTheory.PropertiesOfSchemes.IdealPowerSmul.Coherence

/-!
# Direct images and products with ideals

Let `f : Y ⟶ X` be affine, `ℱ` a quasi-coherent module on `Y` and `𝒥` a quasi-coherent ideal on `X`.
Then `𝒥 · f_* ℱ = f_* (f⁻¹𝒥 · ℱ)` in `f_* ℱ`. If `Y` is affine, then the cohomology of this module
vanishes in positive degrees.  If `f` is finite and `ℱ` coherent, then the module is coherent.

## Main definitions

* `DCAG.AlgebraicGeometry.PushforwardIdealSubsheaf.pushforwardSubmodule`: the submodule `f_* N` of
  `f_* M`.

## Main results

* `DCAG.AlgebraicGeometry.PushforwardIdealSubsheaf.submodule_ext_affineOpens`: a submodule is
  determined by its sections over affine opens.
* `DCAG.AlgebraicGeometry.PushforwardIdealSubsheaf.idealPowSmul_pushforward_eq`: the equality.
* `DCAG.AlgebraicGeometry.PushforwardIdealSubsheaf.isZero_hgroup_idealPowSmul_pushforward`,
  `DCAG.AlgebraicGeometry.PushforwardIdealSubsheaf.isCoherent_idealPowSmul_pushforward`: vanishing
  and coherence.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01YM, 01YP
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.PushforwardIdealSubsheaf

attribute [local instance] HasDerivedCategory.standard

variable {X Y : Scheme.{u}}

/-! ### Submodules and affine opens -/

/-- A section of `M` whose restrictions to affine opens lie in a submodule `N` lies in `N`. -/
theorem mem_of_forall_affineOpens {M : X.Modules} (N : M.Submodule) {V : X.Opens} (s : Γ(M, V))
    (h : ∀ (W : X.affineOpens) (hW : W.1 ≤ V),
      M.presheaf.map (homOfLE hW).op s ∈ N.toSubmodule.obj (op W.1)) :
    s ∈ N.toSubmodule.obj (op V) := by
  refine N.isSheaf s fun x hx ↦ ?_
  obtain ⟨-, ⟨W, hWaff, rfl⟩, hxW, hWle⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx V.isOpen
  exact ⟨W, homOfLE hWle, h ⟨W, hWaff⟩ hWle, hxW⟩

/-- An inclusion of submodules can be checked over affine opens. -/
private theorem le_of_forall_affineOpens {M : X.Modules} {N₁ N₂ : M.Submodule}
    (h : ∀ U : X.affineOpens, N₁.toSubmodule.obj (op U.1) ≤ N₂.toSubmodule.obj (op U.1)) :
    N₁ ≤ N₂ := by
  refine PresheafOfModules.Submodule.le_iff.2 fun V s hs ↦ ?_
  obtain ⟨V⟩ := V
  exact mem_of_forall_affineOpens N₂ s fun W hW ↦ h W (N₁.toSubmodule.map_mem (homOfLE hW).op hs)

/-- Submodules with the same sections over affine opens are equal. -/
theorem submodule_ext_affineOpens {M : X.Modules} {N₁ N₂ : M.Submodule}
    (h : ∀ U : X.affineOpens, N₁.toSubmodule.obj (op U.1) = N₂.toSubmodule.obj (op U.1)) :
    N₁ = N₂ :=
  le_antisymm (le_of_forall_affineOpens fun U ↦ (h U).le)
    (le_of_forall_affineOpens fun U ↦ (h U).ge)

/-! ### Direct images of submodules -/

/-- The direct image `f_* N ⊆ f_* M` of a submodule `N ⊆ M`. -/
def pushforwardSubmodule (f : Y ⟶ X) {M : Y.Modules} (N : M.Submodule) :
    ((Scheme.Modules.pushforward f).obj M).Submodule where
  toSubmodule :=
    { obj V :=
        { carrier := {s : Γ((Scheme.Modules.pushforward f).obj M, V.unop) |
            (s : Γ(M, f ⁻¹ᵁ V.unop)) ∈ N.toSubmodule.obj (op (f ⁻¹ᵁ V.unop))}
          add_mem' := fun ha hb ↦ (N.toSubmodule.obj (op (f ⁻¹ᵁ V.unop))).add_mem ha hb
          zero_mem' := (N.toSubmodule.obj (op (f ⁻¹ᵁ V.unop))).zero_mem
          smul_mem' := fun c _ hx ↦ (N.toSubmodule.obj (op (f ⁻¹ᵁ V.unop))).smul_mem
            ((f.app V.unop).hom c) hx }
      map := fun {V _} i s hs ↦ N.toSubmodule.map_mem ((Opens.map f.base).map i.unop).op hs }
  isSheaf := by
    intro V s hs
    refine N.isSheaf (X := op (f ⁻¹ᵁ V.unop)) s fun y hy ↦ ?_
    obtain ⟨W, g, hg, hyW⟩ := hs (f.base y) hy
    exact ⟨f ⁻¹ᵁ W, homOfLE fun z hz ↦ g.le hz, hg, hyW⟩

/-- The module of the submodule `f_* N` is the direct image of `N`. -/
theorem toSheafOfModules_pushforwardSubmodule (f : Y ⟶ X) {M : Y.Modules} (N : M.Submodule) :
    (pushforwardSubmodule f N).toSheafOfModules =
      (Scheme.Modules.pushforward f).obj N.toSheafOfModules :=
  rfl

/-! ### Products with ideals -/

/-- Let `f` be affine, `ℱ` quasi-coherent and `𝒥` a quasi-coherent ideal.  Then
`𝒥 · f_* ℱ = f_* (f⁻¹𝒥 · ℱ)` as submodules of `f_* ℱ`. -/
@[stacks 01YP "𝒥 · f₊ℱ = f₊((f⁻¹𝒥) · ℱ)"]
theorem idealPowSmul_pushforward_eq (f : Y ⟶ X) [IsAffineHom f] (J : X.IdealSheafData)
    (ℱ : Y.Modules) [ℱ.IsQuasicoherent] :
    IdealPowerSmul.idealPowSmul J 1 ((Scheme.Modules.pushforward f).obj ℱ) =
      pushforwardSubmodule f (IdealPowerSmul.idealPowSmul (J.comap f) 1 ℱ) := by
  refine submodule_ext_affineOpens fun U ↦ ?_
  have hpre : (IdealPowerSmul.idealPowSmul (J.comap f) 1 ℱ).toSubmodule.obj (op (f ⁻¹ᵁ U.1)) =
      (J.comap f).ideal ⟨f ⁻¹ᵁ U.1, U.2.preimage f⟩ ^ 1 •
        (⊤ : Submodule Γ(Y, f ⁻¹ᵁ U.1) Γ(ℱ, f ⁻¹ᵁ U.1)) :=
    IdealPowerSmul.obj_idealPowSmul (J.comap f) 1 ℱ ⟨f ⁻¹ᵁ U.1, U.2.preimage f⟩
  refine SetLike.ext fun s ↦ ?_
  rw [IdealPowerSmul.obj_idealPowSmul J 1 ((Scheme.Modules.pushforward f).obj ℱ) U, pow_one]
  change _ ↔ (s : Γ(ℱ, f ⁻¹ᵁ U.1)) ∈
    (IdealPowerSmul.idealPowSmul (J.comap f) 1 ℱ).toSubmodule.obj (op (f ⁻¹ᵁ U.1))
  rw [hpre, pow_one]
  exact Set.ext_iff.mp (AffineIdealPushforward.ideal_smul_pushforward_sections_eq f J ℱ U) s

/-! ### Cohomology and coherence -/

/-- Let `f : Y ⟶ X` be affine with `Y` affine.  Then `Hᵖ(X, 𝒥 · f_* ℱ) = 0` for `p > 0`. -/
theorem isZero_hgroup_idealPowSmul_pushforward
    (f : Y ⟶ X) [IsAffineHom f] [IsAffine Y] (J : X.IdealSheafData) (ℱ : Y.Modules)
    [ℱ.IsQuasicoherent] (p : ℕ) (hp : 0 < p) :
    IsZero (Hgroup X.ringCatSheaf ⊤ p (IdealPowerSmul.idealPowSmul J 1
      ((Scheme.Modules.pushforward f).obj ℱ)).toSheafOfModules) := by
  have : (IdealPowerSmul.idealPowSmul (J.comap f) 1 ℱ).toSheafOfModules.IsQuasicoherent :=
    IdealPowerSmul.isQuasicoherent_idealPowSmul (J.comap f) 1 ℱ
  have hiso := AffineCohomologyPushforward.cohomologyPushforwardIsoApp f p
    (IdealPowerSmul.idealPowSmul (J.comap f) 1 ℱ).toSheafOfModules
  rw [idealPowSmul_pushforward_eq f J ℱ, toSheafOfModules_pushforwardSubmodule]
  exact IsZero.of_iso (DCAG.Cohomology.Cech.isZero_hgroup_of_isAffine Y _ p hp) hiso.symm

/-- Let `f : Y ⟶ X` be finite with `Y` affine and `X` locally Noetherian.  Then `𝒥 · f_* ℱ` is
coherent for coherent `ℱ`. -/
theorem isCoherent_idealPowSmul_pushforward (f : Y ⟶ X) [IsFinite f] [IsAffine Y]
    [IsLocallyNoetherian X] (J : X.IdealSheafData) (ℱ : Y.Modules) [ℱ.IsQuasicoherent]
    [ℱ.IsCoherent] :
    (IdealPowerSmul.idealPowSmul J 1
      ((Scheme.Modules.pushforward f).obj ℱ)).toSheafOfModules.IsCoherent := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian Y := ⟨⟩
  have : (IdealPowerSmul.idealPowSmul (J.comap f) 1 ℱ).toSheafOfModules.IsQuasicoherent :=
    IdealPowerSmul.isQuasicoherent_idealPowSmul (J.comap f) 1 ℱ
  have : (IdealPowerSmul.idealPowSmul (J.comap f) 1 ℱ).toSheafOfModules.IsCoherent :=
    IdealPowerSmul.isCoherent_idealPowSmul (J.comap f) 1 ℱ
  rw [idealPowSmul_pushforward_eq f J ℱ, toSheafOfModules_pushforwardSubmodule]
  exact FiniteDirectImageCoherent.isCoherent_pushforward_of_isFinite f _

end DCAG.AlgebraicGeometry.PushforwardIdealSubsheaf
