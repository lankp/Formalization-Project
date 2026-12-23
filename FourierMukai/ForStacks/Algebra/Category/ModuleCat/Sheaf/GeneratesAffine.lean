/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedFiniteType
import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentBaseChange

/-!
# Generators of a graded module over an affine open

Let `A` be a graded algebra and `M` a graded `A`-module on a scheme, both with quasi-coherent
pieces.  If finitely many homogeneous sections `s_1, …, s_n` of `M` over an affine open `U`
generate `M` over `U` locally, in the sense of AxiomMath's
`SheafOfModules.GradedModule.Generates`, then every homogeneous section of `M` over `U` is a
combination of the `s_i` with coefficients homogeneous sections of `A` over `U`.

## Main results

* `SheafOfModules.GradedModule.Generates.exists_sum_smulSection_eq`.

## References

* [Stacks Project, Tag 01PB](https://stacks.math.columbia.edu/tag/01PB)

## Tags

graded module, finite type, quasi-coherent
-/

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.QuasicoherentBaseChange

/-- Let `Φ : N → P` be a linear map, let `f : N → N'` and `p : P → P'` be localizations at `S`, and
let `Φ' : N' → P'` be compatible with `Φ` and with multiplication by `S`.  If the image of `t` in
`P'` is a value of `Φ'`, then a multiple of `t` by an element of `S` is a value of `Φ`. -/
theorem IsLocalizedModule.exists_smul_mem_range {R N P N' P' : Type*} [CommRing R]
    [AddCommGroup N] [AddCommGroup P] [AddCommGroup N'] [AddCommGroup P'] [Module R N]
    [Module R P] [Module R N'] [Module R P'] (S : Submonoid R) (f : N →ₗ[R] N') (p : P →ₗ[R] P')
    [IsLocalizedModule S f] [IsLocalizedModule S p] (Φ : N →ₗ[R] P) (Φ' : N' → P')
    (hΦ : ∀ x, Φ' (f x) = p (Φ x)) (hsmul : ∀ (r : R) (y : N'), Φ' (r • y) = r • Φ' y) {t : P}
    {y : N'} (hy : Φ' y = p t) : ∃ r ∈ S, r • t ∈ LinearMap.range Φ := by
  obtain ⟨⟨x, b⟩, hx⟩ := IsLocalizedModule.surj S f y
  have h : p (Φ x) = p (b • t) := by
    rw [← hΦ, ← hx, Submonoid.smul_def, hsmul, hy, Submonoid.smul_def, map_smul]
  obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists S p).mp h
  refine ⟨c * b, mul_mem c.2 b.2, c • x, ?_⟩
  rw [mul_smul, ← Submonoid.smul_def b, ← Submonoid.smul_def c, ← hc, Submonoid.smul_def,
    Submonoid.smul_def, map_smul]

/-- The homogeneous piece of degree `n` of a graded algebra on a scheme `X`, as an object of the
category of modules on `X`. -/
def SheafOfModules.GradedAlgebra.pieceModules {X : Scheme.{u}}
    (A : SheafOfModules.GradedAlgebra.{u, u} X.ringCatSheaf) (n : ℤ) : X.Modules := A.piece n

namespace SheafOfModules.GradedModule

variable {X : Scheme.{u}} {A : SheafOfModules.GradedAlgebra.{u, u} X.ringCatSheaf}
  (M : GradedModule.{u, u, u} A)

/-- The homogeneous piece of degree `n` of a graded module on a scheme `X`, as an object of the
category of modules on `X`. -/
def pieceModules (n : ℤ) : X.Modules := M.piece n

/-- The linear map `(c_i) ↦ ∑ s_i c_i` from the coefficients of degrees `k - d_i` to the sections of
degree `k`, for homogeneous sections `s_i` of degrees `d_i` over an open `U`. -/
noncomputable def combinationHom {U : X.Opens} {n : ℕ} {d : Fin n → ℤ}
    (s : ∀ i, (M.piece (d i)).val.obj (op U)) (k : ℤ) :
    (∀ i, Γ(A.pieceModules (k - d i), U)) →ₗ[Γ(X, U)] Γ(M.pieceModules k, U) where
  toFun c := ∑ i, M.smulSection k (s i) (c i)
  map_add' _ _ := (Finset.sum_congr rfl fun i _ ↦ map_add (M.smulSection k (s i)) _ _).trans
    Finset.sum_add_distrib
  map_smul' r c := (Finset.sum_congr rfl fun i _ ↦
    M.smulSection_smul_right k r (s i) (c i)).trans Finset.smul_sum.symm

variable {M}

/-- Finitely many homogeneous sections `s_i` over an affine open `U` that generate `M` locally over
`U` generate it over `U`: the map `(c_i) ↦ ∑ s_i c_i` is surjective in every degree.  The proof
clears denominators in the localizations
`Stacks.AlgebraicGeometry.QuasicoherentBaseChange.isLocalizedModule_restrictₗ` of the sections
over `U`. -/
theorem Generates.combinationHom_surjective [∀ n, (A.pieceModules n).IsQuasicoherent]
    [∀ n, (M.pieceModules n).IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ}
    {d : Fin n → ℤ} {s : ∀ i, (M.piece (d i)).val.obj (op U)} (hs : M.Generates d s) (k : ℤ) :
    Function.Surjective (combinationHom M s k) := by
  refine LinearMap.range_eq_top.mp (eq_top_iff.mpr fun t _ ↦ ?_)
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _
    {g : Γ(X, U) | ∃ r ∈ Submonoid.powers g, r • t ∈ LinearMap.range (combinationHom M s k)}
    (hU.self_le_iSup_basicOpen_iff.mp fun x hx ↦ ?_) t ?_
  · obtain ⟨V, f, hf, hxV⟩ := hs k U (𝟙 U) t x hx
    obtain ⟨g, hgV, hxg⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ hx
    refine Opens.mem_iSup.mpr ⟨⟨g, ?_⟩, hxg⟩
    have hg := X.basicOpen_le g
    obtain ⟨c, hc⟩ := (M.combinationSieve d s k (𝟙 U) t).downward_closed hf (homOfLE hgV)
    let _ (N : X.Modules) := moduleOfLE N hg
    have _ (N : X.Modules) [N.IsQuasicoherent] := isLocalizedModule_restrictₗ N hU g rfl hg
    refine IsLocalizedModule.exists_smul_mem_range (Submonoid.powers g)
      (.pi fun i ↦ restrictₗ (A.pieceModules (k - d i)) hg ∘ₗ .proj i)
      (restrictₗ (M.pieceModules k) hg) (combinationHom M s k)
      (combinationHom M (fun i ↦ (M.piece (d i)).val.restrictₛₗ (homOfLE hg).op (s i)) k)
      (fun a ↦ ?_) (fun r a ↦ ?_) (y := c) hc
    · exact ((map_sum (restrictₗ (M.pieceModules k) hg)
        (fun i ↦ M.smulSection k (s i) (a i)) Finset.univ).trans (Finset.sum_congr rfl fun i _ ↦
          M.smulSection_restrictₛₗ k (homOfLE hg).op (s i) (a i))).symm
    · exact map_smul (combinationHom M _ k) (X.presheaf.map (homOfLE hg).op r) a
  · rintro ⟨g, _, ⟨m, rfl⟩, h⟩
    exact ⟨m, h⟩

/-- Over an affine open `U` on which homogeneous sections `s_i` of degrees `d_i` generate `M`
locally, every section of degree `k` is a combination `∑ s_i c_i` with `c_i` a section of `A` of
degree `k - d_i` over `U`. -/
theorem Generates.exists_sum_smulSection_eq [∀ n, (A.piece n).IsQuasicoherent]
    [∀ n, (M.piece n).IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ}
    {d : Fin n → ℤ} {s : ∀ i, (M.piece (d i)).val.obj (op U)} (hs : M.Generates d s) (k : ℤ)
    (t : (M.piece k).val.obj (op U)) :
    ∃ c : ∀ i, (A.piece (k - d i)).val.obj (op U), ∑ i, M.smulSection k (s i) (c i) = t :=
  have _ (n : ℤ) : (A.pieceModules n).IsQuasicoherent := inferInstanceAs (A.piece n).IsQuasicoherent
  have _ (n : ℤ) : (M.pieceModules n).IsQuasicoherent := inferInstanceAs (M.piece n).IsQuasicoherent
  hs.combinationHom_surjective hU k t

end SheafOfModules.GradedModule
