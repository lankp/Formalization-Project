/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IdealPowerChartComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.IdealPowerMultiple
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerQuasicoherent
public import SchemeTheory.CohomologyOfSchemes.IdealPowerSmul.IdealSmul

/-!
# Ideal powers over the opens of a chart's scheme

Let `ℐ` be a quasi-coherent sheaf of ideals and `𝒢` a quasi-coherent module on an algebraic space,
and `Mc` a quasi-coherent module on a scheme `T` whose sections over affine opens are compared with
those of `𝒢` over affine étale charts.  A section of `Mc` over an open lies in `Iᵏ Mc` if its
comparisons lie in `ℐᵏ𝒢`.

## Main definitions

* `Submodule.mapSemilinear`: the image of a submodule under an additive isomorphism that is
  semilinear over a surjective ring map.

## Main results

* `Submodule.mem_pow_smul_top_of_mem_map_pow_smul_top`: membership in `Jᵏ · M` descends along such
  an isomorphism.
* `mem_obj_idealPowSmul_of_forall_chart`: the comparison over an open.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01YB, 03DX, 07UM
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

universe u m

namespace DCAG.Submodule

variable {R R' : Type*} [CommRing R] [CommRing R'] {M M' : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M']

/-- The image of an `R`-submodule of `M` under an additive isomorphism `e : M ≃+ M'` that is
semilinear over a surjective ring map `g : R →+* R'`, as an `R'`-submodule of `M'`. -/
def mapSemilinear (g : R →+* R') (hg : Function.Surjective g) (e : M ≃+ M')
    (he : ∀ (r : R) (x : M), e (r • x) = g r • e x) (N : Submodule R M) : Submodule R' M' where
  carrier := e '' (N : Set M)
  add_mem' := by
    rintro - - ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, N.add_mem ha hb, map_add e a b⟩
  zero_mem' := ⟨0, N.zero_mem, map_zero e⟩
  smul_mem' := by
    rintro c - ⟨a, ha, rfl⟩
    obtain ⟨r, rfl⟩ := hg c
    exact ⟨r • a, N.smul_mem r ha, he r a⟩

/-- If `e : M ≃+ M'` is semilinear over a surjective ring map `g : R →+* R'` and `e x` lies in
`(J.map g) ^ k • ⊤`, then `x` lies in `J ^ k • ⊤`. -/
theorem mem_pow_smul_top_of_mem_map_pow_smul_top (g : R →+* R') (hg : Function.Surjective g)
    (e : M ≃+ M') (he : ∀ (r : R) (x : M), e (r • x) = g r • e x) (J : Ideal R) (k : ℕ)
    {x : M} (hx : e x ∈ (J.map g) ^ k • (⊤ : Submodule R' M')) :
    x ∈ J ^ k • (⊤ : Submodule R M) := by
  have hle : (J.map g) ^ k • (⊤ : Submodule R' M') ≤
      mapSemilinear g hg e he (J ^ k • (⊤ : Submodule R M)) := by
    refine Submodule.smul_le.2 fun r hr y _ ↦ ?_
    rw [← Ideal.map_pow] at hr
    obtain ⟨b, hb, rfl⟩ := (Ideal.mem_map_iff_of_surjective g hg).1 hr
    refine ⟨b • e.symm y, Submodule.smul_mem_smul hb Submodule.mem_top, ?_⟩
    rw [he b (e.symm y), e.apply_symm_apply]
  obtain ⟨z, hz, hez⟩ := hle hx
  rwa [e.injective hez] at hz

end DCAG.Submodule

namespace DCAG.AlgebraicGeometry.IdealPowerSmul

variable {T : Scheme.{u}}

/-! ### Membership in `I ^ n • F` over an open -/

/-- A section of `F` over an open `U` lies in `I ^ n • F` if and only if its restriction to every
affine open `W ≤ U` lies in `I(W) ^ n • Γ(F, W)`. -/
theorem mem_obj_idealPowSmul_iff (I : T.IdealSheafData) (n : ℕ) (F : T.Modules)
    [F.IsQuasicoherent] {U : T.Opens} (s : Γ(F, U)) :
    s ∈ (idealPowSmul I n F).toSubmodule.obj (op U) ↔
      ∀ (W : T.affineOpens) (h : W.1 ≤ U),
        F.presheaf.map (homOfLE h).op s
          ∈ I.ideal W ^ n • (⊤ : Submodule Γ(T, W.1) Γ(F, W.1)) := Iff.rfl

end DCAG.AlgebraicGeometry.IdealPowerSmul

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-! ### Over an affine chart -/

/-- Let the sections `Γ(Mc, V)` be compared with the sections of `𝒢` over an affine étale chart `P`,
semilinearly over a surjective ring map that carries the ideal `J` onto `ℐ(P)`.  A section whose
comparison lies in `ℐᵏ𝒢` lies in `Jᵏ · Γ(Mc, V)`. -/
theorem mem_pow_ideal_smul_top_of_mem_chartSubmodule
    (ℐ : IdealSheaves B S hS F hF) (hℐ : ℐ.toSheafOfModules.IsQuasicoherentOnSite)
    (𝒢 : Modules.{u, u} B S hS F hF) (h𝒢 : 𝒢.IsQuasicoherentOnSite) (k : ℕ)
    {T : Scheme.{u}} (Mc : T.Modules) {V : T.Opens}
    (P : SmallEtale B S hS F)
    (hP : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj P))
    (g : Γ(T, V) →+* chartRing B S hS F hF P) (hg : Function.Surjective g)
    (e : Γ(Mc, V) ≃+ 𝒢.val.obj (op P))
    (he : ∀ (r : Γ(T, V)) (y : Γ(Mc, V)), e (r • y) = g r • e y)
    (J : Ideal Γ(T, V)) (hJ : Ideal.map g J = chartSectionIdeal B S hS F hF ℐ P)
    {x : Γ(Mc, V)}
    (hx : e x ∈ chartSubmodule B S hS F hF (idealPowSubmodule ℐ k 𝒢) P) :
    x ∈ J ^ k • (⊤ : Submodule Γ(T, V) Γ(Mc, V)) := by
  refine DCAG.Submodule.mem_pow_smul_top_of_mem_map_pow_smul_top g hg e he J k ?_
  rwa [hJ, ← chartSubmodule_idealPowSubmodule_eq_of_isAffine B S hS F hF ℐ 𝒢
    (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF 𝒢 h𝒢)
    (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF ℐ.toSheafOfModules hℐ) k hP]

/-! ### Over an open of the scheme -/

/-- A section of `Mc` over an open `U` lies in `Iᵏ Mc` if for every affine open `W ≤ U` its
comparison lies in the sections of `ℐᵏ𝒢` over the affine étale chart that belongs to `W`. -/
theorem mem_obj_idealPowSmul_of_forall_chart
    (ℐ : IdealSheaves B S hS F hF) (hℐ : ℐ.toSheafOfModules.IsQuasicoherentOnSite)
    (𝒢 : Modules.{u, u} B S hS F hF) (h𝒢 : 𝒢.IsQuasicoherentOnSite) (k : ℕ)
    {T : Scheme.{u}} (I : T.IdealSheafData) (Mc : T.Modules) [Mc.IsQuasicoherent]
    {U : T.Opens} {x : Γ(Mc, U)}
    (P : ∀ W : T.affineOpens, W.1 ≤ U → SmallEtale B S hS F)
    (hP : ∀ (W : T.affineOpens) (hW : W.1 ≤ U),
      IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj (P W hW)))
    (g : ∀ (W : T.affineOpens) (hW : W.1 ≤ U),
      Γ(T, W.1) →+* chartRing B S hS F hF (P W hW))
    (hg : ∀ (W : T.affineOpens) (hW : W.1 ≤ U), Function.Surjective (g W hW))
    (e : ∀ (W : T.affineOpens) (hW : W.1 ≤ U), Γ(Mc, W.1) ≃+ 𝒢.val.obj (op (P W hW)))
    (he : ∀ (W : T.affineOpens) (hW : W.1 ≤ U) (r : Γ(T, W.1)) (y : Γ(Mc, W.1)),
      e W hW (r • y) = g W hW r • e W hW y)
    (hJ : ∀ (W : T.affineOpens) (hW : W.1 ≤ U),
      Ideal.map (g W hW) (I.ideal W) = chartSectionIdeal B S hS F hF ℐ (P W hW))
    (hx : ∀ (W : T.affineOpens) (hW : W.1 ≤ U),
      e W hW (Mc.presheaf.map (homOfLE hW).op x)
        ∈ chartSubmodule B S hS F hF (idealPowSubmodule ℐ k 𝒢) (P W hW)) :
    x ∈ (DCAG.AlgebraicGeometry.IdealPowerSmul.idealPowSmul I k Mc).toSubmodule.obj (op U) :=
  (DCAG.AlgebraicGeometry.IdealPowerSmul.mem_obj_idealPowSmul_iff I k Mc x).2
    fun W hW ↦ mem_pow_ideal_smul_top_of_mem_chartSubmodule B S hS F hF ℐ hℐ 𝒢 h𝒢 k Mc
      (P W hW) (hP W hW) (g W hW) (hg W hW) (e W hW) (he W hW) (I.ideal W) (hJ W hW) (hx W hW)

end AlgebraicGeometry.Space

end
