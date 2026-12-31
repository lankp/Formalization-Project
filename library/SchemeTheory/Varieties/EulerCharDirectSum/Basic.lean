/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EulerCharDirectSum/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Pi
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.EulerCharAdditivity.Basic
public import SchemeTheory.Varieties.EulerCharIso.Basic

/-!
# The Euler characteristic of a power of a coherent sheaf

Let `𝒢^{⊞ n}` be the direct sum of `n` copies of a module `𝒢` on a scheme over a field `k`. The
cohomology of `𝒢^{⊞ n}` is the `n`-th power of the cohomology of `𝒢`. If `𝒢` is coherent and the
scheme is proper, then `χ(X, 𝒢^{⊞ n}) = n · χ(X, 𝒢)`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.biprodPow`: the direct sum `𝒢^{⊞ n}` of `n` copies of `𝒢`.
* `AlgebraicGeometry.biprodShortComplex`: the short exact sequence of a biproduct of modules.

## Main results

* `Module.finrank_fun_fin`: `dim Vⁿ = n · dim V` for every vector space `V`.
* `AlgebraicGeometry.nonempty_cohomologyOverField_biprod_linearEquiv`: the cohomology of a biproduct
  is the product of the cohomologies.
* `AlgebraicGeometry.nonempty_cohomologyOverField_biprodPow_linearEquiv`: the cohomology of
  `𝒢^{⊞ n}` is the `n`-th power of the cohomology of `𝒢`.
* `AlgebraicGeometry.eulerCharacteristic_biprodPow`: `χ(X, 𝒢^{⊞ n}) = n · χ(X, 𝒢)`.
* `AlgebraicGeometry.exists_eulerCharacteristic_eq_mul_of_iso_biprodPow`: the same for a module
  isomorphic to `𝒢^{⊞ n}`.

## References

* [Stacks Project, Tag 0AYT](https://stacks.math.columbia.edu/tag/0AYT)
* [Stacks Project, Tag 0BEJ](https://stacks.math.columbia.edu/tag/0BEJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ZeroObject

universe u

/-! ### The dimension of a finite power of a vector space -/

namespace Module

/-- The dimension of `Vⁿ` is `n` times the dimension of `V`, for every vector space `V`; the
dimension of an infinite-dimensional space is `0` here. -/
theorem finrank_fun_fin (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V]
    (n : ℕ) : finrank k (Fin n → V) = n * finrank k V := by
  simp [finrank, rank_pi]

end Module

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-! ### Powers of a module under the biproduct -/

/-- The direct sum `𝒢^{⊞ n}` of `n` copies of a module `𝒢`, by recursion on `n`. -/
def Scheme.Modules.biprodPow (G : X.Modules) : ℕ → X.Modules
  | 0 => 0
  | (n + 1) => G ⊞ G.biprodPow n

/-- A zero module is coherent. -/
theorem SheafOfModules.isCoherent_of_isZero {Z : X.Modules} (hZ : IsZero Z) :
    Z.IsCoherent :=
  ObjectProperty.prop_of_isZero
    (P := fun M : _root_.SheafOfModules X.ringCatSheaf ↦ M.IsCoherent) hZ

/-- A biproduct of coherent modules is coherent. -/
theorem SheafOfModules.isCoherent_biprod (A B : X.Modules) (hA : A.IsCoherent)
    (hB : B.IsCoherent) : (A ⊞ B).IsCoherent := by
  let P : ObjectProperty X.Modules := fun M ↦ M.IsCoherent
  let : P.IsWeakSerreClass := _root_.DCAG.SheafOfModules.coherentModules_isWeakSerreClass
  exact P.prop_biprod hA hB

/-- The module `𝒢^{⊞ n}` is coherent if `𝒢` is. -/
theorem SheafOfModules.isCoherent_biprodPow (G : X.Modules) (hG : G.IsCoherent) :
    ∀ n : ℕ, (G.biprodPow n).IsCoherent
  | 0 => SheafOfModules.isCoherent_of_isZero (isZero_zero X.Modules)
  | (n + 1) => SheafOfModules.isCoherent_biprod G _ hG (SheafOfModules.isCoherent_biprodPow G hG n)

/-! ### The short exact sequence of a biproduct -/

/-- The short complex `𝒜 ⟶ 𝒜 ⊞ ℬ ⟶ ℬ` of a biproduct of modules. -/
def biprodShortComplex (A B : X.Modules) : ShortComplex X.Modules :=
  ShortComplex.mk (biprod.inl : A ⟶ A ⊞ B) (biprod.snd : A ⊞ B ⟶ B) (by simp)

/-- The splitting of the short complex `0 ⟶ 𝒜 ⟶ 𝒜 ⊞ ℬ ⟶ ℬ ⟶ 0` by `biprod.fst` and `biprod.inr`. -/
def biprodShortComplexSplitting (A B : X.Modules) :
    (biprodShortComplex A B).Splitting where
  r := biprod.fst
  s := biprod.inr
  f_r := biprod.inl_fst
  s_g := biprod.inr_snd
  id := biprod.total

variable (k : Type u) [Field k] (f : X ⟶ Spec (.of k))

/-! ### Cohomology of a biproduct -/

/-- If `ψ` is a retraction of `φ`, then the map on cohomology induced by `ψ` is a retraction of that
induced by `φ`. -/
private theorem cohomologyOverFieldMap_hom_comp_eq_id {F G : X.Modules} {φ : F ⟶ G} {ψ : G ⟶ F}
    (h : φ ≫ ψ = 𝟙 F) (m : ℕ) :
    (cohomologyOverFieldMap k f ψ m).hom ∘ₗ (cohomologyOverFieldMap k f φ m).hom =
      LinearMap.id := by
  rw [← ModuleCat.hom_comp, ← cohomologyOverFieldMap_comp, h, cohomologyOverFieldMap_id,
    ModuleCat.hom_id]

/-- The cohomology of a biproduct of modules on a scheme over `k` is the product of the
cohomologies, as a `k`-vector space. -/
theorem nonempty_cohomologyOverField_biprod_linearEquiv (A B : X.Modules) (m : ℕ) :
    Nonempty (cohomologyOverField k f (A ⊞ B) m ≃ₗ[k]
      cohomologyOverField k f A m × cohomologyOverField k f B m) := by
  obtain ⟨d, -, hab, -, -⟩ :=
    exists_cohomologyOverField_longExactSequence k f
      (biprodShortComplexSplitting A B).shortExact
  have hsect := cohomologyOverFieldMap_hom_comp_eq_id k f
    (biprod.inr_snd : (biprod.inr : B ⟶ A ⊞ B) ≫ biprod.snd = 𝟙 B) m
  exact ⟨((hab m).splitInjectiveEquiv (LinearMap.surjective_of_comp_eq_id _ _ hsect)
    ⟨_, cohomologyOverFieldMap_hom_comp_eq_id k f biprod.inl_fst m⟩).1⟩

/-- The cohomology of `𝒢^{⊞ n}` is the `n`-th power of the cohomology of `𝒢`, as a `k`-vector
space. -/
theorem nonempty_cohomologyOverField_biprodPow_linearEquiv (G : X.Modules) (m : ℕ) :
    ∀ n : ℕ, Nonempty (cohomologyOverField k f (G.biprodPow n) m ≃ₗ[k]
      (Fin n → cohomologyOverField k f G m))
  | 0 =>
    have := ModuleCat.subsingleton_of_isZero
      (isZero_cohomologyOverField_of_isZero k f (isZero_zero X.Modules) m)
    ⟨LinearEquiv.ofSubsingleton (cohomologyOverField k f (0 : X.Modules) m) _⟩
  | (n + 1) => by
    obtain ⟨e⟩ := nonempty_cohomologyOverField_biprod_linearEquiv k f G (G.biprodPow n) m
    obtain ⟨e'⟩ := nonempty_cohomologyOverField_biprodPow_linearEquiv G m n
    exact ⟨e.trans (((LinearEquiv.refl k _).prodCongr e').trans
      (Fin.consLinearEquiv k (fun _ : Fin (n + 1) ↦ cohomologyOverField k f G m)))⟩

/-- The dimension of the cohomology of `𝒢^{⊞ n}` is `n` times that of the cohomology of `𝒢`. -/
theorem finrank_cohomologyOverField_biprodPow (G : X.Modules) (n m : ℕ) :
    Module.finrank k (cohomologyOverField k f (G.biprodPow n) m) =
      n * Module.finrank k (cohomologyOverField k f G m) := by
  obtain ⟨e⟩ := nonempty_cohomologyOverField_biprodPow_linearEquiv k f G m n
  rw [e.finrank_eq, Module.finrank_fun_fin]

/-! ### The Euler characteristic of a power -/

/-- The Euler characteristic of `𝒢^{⊞ n}` is `n` times that of `𝒢`, for a coherent module `𝒢` on a
proper scheme over a field. -/
theorem eulerCharacteristic_biprodPow [IsProper f] (G : X.Modules) [G.IsCoherent]
    (n : ℕ) (hGn : (G.biprodPow n).IsCoherent) :
    eulerCharacteristic k f (G.biprodPow n) =
      (n : ℤ) * eulerCharacteristic k f G := by
  rw [eulerCharacteristic_eq_finsum, eulerCharacteristic_eq_finsum, mul_finsum]
  refine finsum_congr fun m ↦ ?_
  rw [finrank_cohomologyOverField_biprodPow]
  push_cast
  ring

/-- A module `𝒯` isomorphic to `𝒢^{⊞ n}`, for a coherent module `𝒢` on a proper scheme over a field,
is coherent and has Euler characteristic `n · χ(X, 𝒢)`. -/
theorem exists_eulerCharacteristic_eq_mul_of_iso_biprodPow [IsProper f] (G : X.Modules)
    [hG : G.IsCoherent] (T : X.Modules) (n : ℕ) (e : T ≅ G.biprodPow n) :
    ∃ _ : T.IsCoherent, eulerCharacteristic k f T = (n : ℤ) * eulerCharacteristic k f G := by
  have hGn := SheafOfModules.isCoherent_biprodPow G hG n
  have hT : T.IsCoherent := ObjectProperty.prop_of_iso
    (P := fun M : _root_.SheafOfModules X.ringCatSheaf ↦ M.IsCoherent) e.symm hGn
  exact ⟨hT, (eulerCharacteristic_eq_of_iso k f e).trans
    (eulerCharacteristic_biprodPow k f G n hGn)⟩

end AlgebraicGeometry

end
