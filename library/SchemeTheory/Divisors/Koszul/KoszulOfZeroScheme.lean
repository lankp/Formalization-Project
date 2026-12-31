/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic
public import SchemeTheory.PropertiesOfSchemes.DualPairing
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleFinitePresentation
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroSectionKoszul.LocalGenerators

/-!
# The Koszul resolution of the zero scheme of a map to an invertible module

Let `Y` be a scheme, `τ : M ⟶ L` a morphism of `𝒪_Y`-modules with `L` invertible, and `i : Z ⟶ Y` a
closed immersion. Suppose that around each point there are an affine open `W`, sections
`m₁, …, m_r` of `M` over `W` whose germs form a basis of the stalk, a generator `σ` of `L` over `W`
and functions `f_j` with `τ(m_j) = f_j σ`, such that the `f_j` generate the ideal of `Z` over `W`,
and either one of them is a unit or they form a Koszul-regular sequence. Then the Koszul complex of
`M ⊗ L^∨ ⟶ 𝒪_Y` is a resolution of `i_*𝒪_Z`.

## Main results

* `AlgebraicGeometry.nonempty_exteriorPowerResolution_pairing`: the statement above.

## References

* [Stacks Project, Tag 0FEF](https://stacks.math.columbia.edu/tag/0FEF)
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.AlgebraicGeometry.ReflexiveModules

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

namespace AlgebraicGeometry

variable {Y Z : Scheme.{u}} {M L : Y.Modules} [DCAG.Ample.IsInvertibleModule Y L]

omit [DCAG.Ample.IsInvertibleModule Y L] in
/-- Let `m` and `σ` be sections of `M` and `L` over `W` with `τ(m) = f σ`, and suppose that the germ
of `σ` at `y` is a basis. The functional on the stalk at `y` of `M ⊗ L^∨` induced by `τ` takes the
value `f` at `m ⊗ σ^∨`, where `σ^∨` is the dual basis. -/
theorem koszulStalkDual_pairing_germ_tmul_coord [L.IsFinitePresentation] (τ : M ⟶ L) {W : Y.Opens}
    {y : Y} (hy : y ∈ W) (m : Γ(M, W)) (σ : Γ(L, W))
    (hσ : DCAG.Divisors.IsStalkBasis L y (L.presheaf.germ W y hy σ)) (f : Γ(Y, W))
    (hf : τ.app W m = f • σ) :
    Scheme.Modules.koszulStalkDual (pairing τ) y (tensorStalkTmul M (dualSheaf L) y
        (M.presheaf.germ W y hy m) ((dualStalkEquiv L y).symm hσ.coord.toLinearMap)) =
      Y.presheaf.germ W y hy f := by
  set ℓ := (dualStalkEquiv L y).symm hσ.coord.toLinearMap
  obtain ⟨V', hyV', lam, hlam⟩ := (dualSheaf L).presheaf.exists_germ_eq ℓ
  have hyU : y ∈ W ⊓ V' := ⟨hy, hyV'⟩
  have hUW : W ⊓ V' ≤ W := inf_le_left
  have hUV : W ⊓ V' ≤ V' := inf_le_right
  have hℓ : ℓ = (dualSheaf L).presheaf.germ (W ⊓ V') y hyU
      ((dualSheaf L).presheaf.map (homOfLE hUV).op lam) :=
    hlam.symm.trans ((dualSheaf L).presheaf.germ_res_apply (homOfLE hUV) y hyU lam).symm
  have key := congrArg₂ (tensorStalkTmul M (dualSheaf L) y)
    (M.presheaf.germ_res_apply (homOfLE hUW) y hyU m).symm hℓ
  refine (congrArg (Scheme.Modules.koszulStalkDual (pairing τ) y) key).trans ?_
  refine (koszulStalkDual_pairing_tensorStalkTmul τ y (W ⊓ V') hyU _ _).trans ?_
  have h₁ : τ.app (W ⊓ V') (M.presheaf.map (homOfLE hUW).op m) =
      L.presheaf.map (homOfLE hUW).op (τ.app W m) :=
    PresheafOfModules.naturality_apply τ.val (homOfLE hUW).op m
  rw [h₁, hf, Scheme.Modules.map_smul L (homOfLE hUW) f σ, evalAt_smul_right, smul_eq_mul,
    DCAG.ProjectiveCompletion.sheaf_obj_germ_eq, map_mul]
  have h₃ := DCAG.ProjectiveCompletion.dualStalkEquiv_presheaf_germ_res L y hUW hyU
    ((dualSheaf L).presheaf.map (homOfLE hUV).op lam) σ
  have h₄ : dualStalkEquiv L y ℓ (L.presheaf.germ W y (hUW hyU) σ) = 1 := by
    rw [LinearEquiv.apply_symm_apply]
    exact hσ.coord_self
  rw [← hℓ] at h₃
  rw [← h₃, h₄, mul_one]
  exact Y.presheaf.germ_res_apply (homOfLE hUW) y hyU f

/-- Let `m_j` be sections of `M` over `W` whose germs at `y` form a basis and `σ` a section of `L`
whose germ is a basis, with `τ(m_j) = f_j σ`. The stalk at `y` of `M ⊗ L^∨` has a basis on which the
functional induced by `τ` takes the values `f_j`. -/
theorem exists_basis_koszulStalkDual_pairing (τ : M ⟶ L) {W : Y.Opens} {y : Y} (hy : y ∈ W) {r : ℕ}
    (m : Fin r → Γ(M, W)) (b : Module.Basis (Fin r) (Y.presheaf.stalk y) (M.presheaf.stalk y))
    (hb : ∀ j, b j = M.presheaf.germ W y hy (m j)) (σ : Γ(L, W))
    (hσ : DCAG.Divisors.IsStalkBasis L y (L.presheaf.germ W y hy σ)) (f : Fin r → Γ(Y, W))
    (hf : ∀ j, τ.app W (m j) = f j • σ) :
    ∃ b' : Module.Basis (Fin r) ↑(TopCat.Presheaf.stalk Y.sheaf.obj y)
        ↑(TopCat.Presheaf.stalk (Scheme.Modules.tensorObj M (dualSheaf L)).val.presheaf y),
      ∀ j, Scheme.Modules.koszulStalkDual (pairing τ) y (b' j) = Y.presheaf.germ W y hy (f j) := by
  have : L.IsFinitePresentation :=
    DCAG.SheafOfModules.isFinitePresentation_of_isInvertible Y.ringCatSheaf.property L
      (DCAG.RelativeVeryAmple.stacksIsInvertible Y L)
  obtain ⟨bE, hbE⟩ := DCAG.ProjectiveCompletion.exists_basis_tensorStalkTmul M (dualSheaf L) y b
    (DCAG.ProjectiveCompletion.isStalkBasis_dualStalkEquiv_symm_coord L hσ)
  refine ⟨bE, fun j ↦ (congrArg _ ((hbE j).trans ?_)).trans
    (koszulStalkDual_pairing_germ_tmul_coord τ hy (m j) σ hσ (f j) (hf j))⟩
  rw [hb j]

/-- **The Koszul resolution of the zero scheme of a map to an invertible module.** Let
`τ : M ⟶ L` be a morphism with `L` invertible and `i : Z ⟶ Y` a closed immersion. Suppose that
around each `y` there are an affine open `W`, sections `m_j` of `M` whose germs at `y` form a basis,
a section `σ` of `L` whose germ at `y` is a basis and functions `f_j` with `τ(m_j) = f_j σ`, which
generate the ideal of `Z` over `W`, and of which one is a unit or which form a Koszul-regular
sequence. Then `i_*𝒪_Z` is resolved by the exterior powers of `M ⊗ L^∨`. -/
theorem nonempty_exteriorPowerResolution_pairing (i : Z ⟶ Y) [IsClosedImmersion i] (τ : M ⟶ L)
    (r : ℕ)
    (h : ∀ y : Y, ∃ (W : Y.Opens) (_ : IsAffineOpen W) (hy : y ∈ W) (m : Fin r → Γ(M, W))
      (b : Module.Basis (Fin r) (Y.presheaf.stalk y) (M.presheaf.stalk y)) (σ : Γ(L, W))
      (f : Fin r → Γ(Y, W)), (∀ j, b j = M.presheaf.germ W y hy (m j)) ∧
        DCAG.Divisors.IsStalkBasis L y (L.presheaf.germ W y hy σ) ∧
        (∀ j, τ.app W (m j) = f j • σ) ∧
        RingHom.ker (i.app W).hom = Ideal.span (Set.range f) ∧
        ((∃ j, IsUnit (f j)) ∨ Koszul.IsKoszulRegular f)) :
    Nonempty (DCAG.Chow.ExteriorPowerResolution
      ((DerivedCategory.singleFunctor Y.Modules 0).obj
        ((Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf)))
      (((DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf).obj M).obj (dualSheaf L))) := by
  refine ⟨DCAG.Chow.ExteriorPowerResolution.ofLocalGenerators i (pairing τ) r (fun y ↦ ?_)
    fun y ↦ ?_⟩
  · obtain ⟨W, hW, hy, m, b, σ, f, hb, hσ, hf, -, hr⟩ := h y
    obtain ⟨b', hb'⟩ := exists_basis_koszulStalkDual_pairing τ hy m b hb σ hσ f hf
    rcases hr with ⟨j, hj⟩ | hr
    · left
      obtain ⟨c, hc⟩ := (hj.map (Y.presheaf.germ W y hy).hom).exists_left_inv
      exact ⟨(show ↑(TopCat.Presheaf.stalk Y.sheaf.obj y) from c) • b' j,
        (map_smul _ _ _).trans ((congrArg (fun z : Y.presheaf.stalk y ↦ c • z) (hb' j)).trans hc)⟩
    · right
      refine ⟨b', ?_⟩
      rw [show (fun j ↦ Scheme.Modules.koszulStalkDual (pairing τ) y (b' j)) =
        fun j ↦ Y.presheaf.germ W y hy (f j) from funext hb']
      refine DCAG.ProjectiveCompletion.isKoszulRegular_sheaf_obj_stalk ?_
      let : Algebra Γ(Y, W) (Y.presheaf.stalk y) := (Y.presheaf.germ W y hy).hom.toAlgebra
      have := hW.isLocalization_stalk ⟨y, hy⟩
      have := IsLocalization.flat (Y.presheaf.stalk y)
        (hW.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
      exact Koszul.isKoszulRegular_map_of_flat _ hr
  · obtain ⟨W, hW, hy, m, b, σ, f, hb, hσ, hf, hker, -⟩ := h y
    obtain ⟨b', hb'⟩ := exists_basis_koszulStalkDual_pairing τ hy m b hb σ hσ f hf
    exact ⟨W, hW, hy, f, b', hker, hb'⟩

end AlgebraicGeometry
