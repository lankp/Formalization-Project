/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution

/-!
# Projective resolutions of modules from exact sequences

An exact sequence $\cdots \to X_2 \to X_1 \to X_0 \to Z \to 0$ of modules with projective $X_n$
gives a projective resolution of $Z$ in the category of modules.

## Main definitions

* `ModuleCat.chainComplexOfLinearMaps`: the chain complex of a sequence of linear maps.
* `ModuleCat.projectiveResolutionOfExact`: the projective resolution of an exact sequence.

## Tags

projective resolution, module
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace ModuleCat

variable {R : Type u} [Ring R] (X : ℕ → Type u) [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]
  (d : ∀ n, X (n + 1) →ₗ[R] X n) (hd : ∀ n, d n ∘ₗ d (n + 1) = 0)

/-- The chain complex of modules with terms `X n` and differentials `d n`. -/
noncomputable def chainComplexOfLinearMaps : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (X n)) (fun n ↦ ModuleCat.ofHom (d n))
    fun n ↦ ModuleCat.hom_ext (hd n)

/-- The differential from degree `n + 1` to degree `n` of the chain complex of a sequence of linear
maps `d` with $d_n\circ d_{n+1}=0$ is `d n`. -/
@[simp]
theorem chainComplexOfLinearMaps_d (n : ℕ) :
    (chainComplexOfLinearMaps X d hd).d (n + 1) n = ModuleCat.ofHom (d n) :=
  ChainComplex.of_d (fun n ↦ ModuleCat.of R (X n)) (fun n ↦ ModuleCat.ofHom (d n)) n

variable {Z : Type u} [AddCommGroup Z] [Module R Z] (ε : X 0 →ₗ[R] Z) (hε : ε ∘ₗ d 0 = 0)

/-- The augmentation of the chain complex of a sequence of linear maps. -/
noncomputable def augmentationOfLinearMaps :
    chainComplexOfLinearMaps X d hd ⟶ (ChainComplex.single₀ (ModuleCat.{u} R)).obj
      (ModuleCat.of R Z) :=
  ChainComplex.mkHom _ _ (ModuleCat.ofHom ε) 0
    (by
      rw [zero_comp, chainComplexOfLinearMaps_d]
      exact (ModuleCat.hom_ext hε).symm)
    fun n _ ↦ ⟨0, (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
      (ModuleCat.of R Z) (n + 1 + 1) (by lia)).eq_of_tgt _ _⟩

/-- In degree `0` the augmentation of the chain complex of a sequence of linear maps is the given
map $\varepsilon\colon X_0\to Z$. -/
@[simp]
theorem augmentationOfLinearMaps_f_zero :
    (augmentationOfLinearMaps X d hd ε hε).f 0 = ModuleCat.ofHom ε := rfl

variable (hexact : ∀ n, LinearMap.range (d (n + 1)) = LinearMap.ker (d n))
  (hexact₀ : LinearMap.range (d 0) = LinearMap.ker ε) (hsurj : Function.Surjective ε)

include hexact in
/-- The chain complex of an exact sequence is exact in positive degrees. -/
theorem chainComplexOfLinearMaps_exactAt_succ (n : ℕ) :
    (chainComplexOfLinearMaps X d hd).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n
    (ChainComplex.prev ℕ (n + 1)) (by simp),
    ShortComplex.moduleCat_exact_iff_range_eq_ker]
  simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
  rw [show n + 2 = (n + 1) + 1 by lia, chainComplexOfLinearMaps_d, chainComplexOfLinearMaps_d]
  exact hexact n

include hexact₀ hsurj in
/-- The augmentation of an exact sequence is a quasi-isomorphism in degree zero. -/
theorem quasiIsoAt_zero_augmentationOfLinearMaps :
    QuasiIsoAt (augmentationOfLinearMaps X d hd ε hε) 0 := by
  rw [ChainComplex.quasiIsoAt₀_iff]
  let S₁ := (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R)
    (ComplexShape.down ℕ) 1 0 0).obj (chainComplexOfLinearMaps X d hd)
  let S₂ := (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R)
    (ComplexShape.down ℕ) 1 0 0).obj
      ((ChainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R Z))
  let c := (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R)
    (ComplexShape.down ℕ) 1 0 0).map (augmentationOfLinearMaps X d hd ε hε)
  have htgt : ∀ i j, ((ChainComplex.single₀ (ModuleCat.{u} R)).obj
      (ModuleCat.of R Z)).d i j = 0 := fun _ _ ↦ by rw [HomologicalComplex.single_obj_d]
  have htgtf : S₂.f = 0 := htgt 1 0
  have htgtg : S₂.g = 0 := htgt 0 0
  have hex : (ShortComplex.mk S₁.f c.τ₂ (by rw [← c.comm₁₂, htgtf, comp_zero])).Exact := by
    rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    change LinearMap.range ((chainComplexOfLinearMaps X d hd).d 1 0).hom = LinearMap.ker ε
    rw [chainComplexOfLinearMaps_d]
    exact hexact₀
  exact (ShortComplex.quasiIso_iff_of_zeros' c rfl htgtf htgtg).2
    ⟨hex, (ModuleCat.epi_iff_surjective _).2 hsurj⟩

include hexact in
/-- The augmentation of an exact sequence is a quasi-isomorphism in positive degrees. -/
theorem quasiIsoAt_succ_augmentationOfLinearMaps (n : ℕ) :
    QuasiIsoAt (augmentationOfLinearMaps X d hd ε hε) (n + 1) := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h₁ := (chainComplexOfLinearMaps_exactAt_succ X d hd hexact n).isZero_homology
  have h₂ : IsZero (((ChainComplex.single₀ (ModuleCat.{u} R)).obj
      (ModuleCat.of R Z)).homology (n + 1)) := by
    rw [← HomologicalComplex.exactAt_iff_isZero_homology]
    exact ChainComplex.exactAt_succ_single_obj _ _
  rw [h₁.eq_of_src (HomologicalComplex.homologyMap _ (n + 1)) 0]
  exact (isIsoZero_iff_source_target_isZero _ _).2 ⟨h₁, h₂⟩

/-- An exact sequence $\cdots \to X_1 \to X_0 \to Z \to 0$ of modules with projective $X_n$, as a
projective resolution of `Z`. -/
noncomputable def projectiveResolutionOfExact [∀ n, Module.Projective R (X n)] :
    ProjectiveResolution (ModuleCat.of R Z) where
  complex := chainComplexOfLinearMaps X d hd
  projective n := (IsProjective.iff_projective (R := R) (P := X n)).mp inferInstance
  π := augmentationOfLinearMaps X d hd ε hε
  quasiIso := by
    rw [quasiIso_iff]
    rintro (_ | n)
    · exact quasiIsoAt_zero_augmentationOfLinearMaps X d hd ε hε hexact₀ hsurj
    · exact quasiIsoAt_succ_augmentationOfLinearMaps X d hd ε hε hexact n

end ModuleCat
