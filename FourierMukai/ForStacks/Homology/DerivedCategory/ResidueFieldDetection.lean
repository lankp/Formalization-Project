/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import FourierMukai.ForMathlib.Algebra.Homology.DerivedCategory.SingleFactorization
import FourierMukai.ForMathlib.Algebra.Homology.DerivedCategory.Sup
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.LocalRing.Module
import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGEOfIsLESingle

/-!
# Morphisms to the shifts of a vector space over the residue field

Let `R` be a local ring with maximal ideal `𝔪` and `L` a nonzero module with `𝔪 L = 0`, that is, a
nonzero direct sum of copies of the residue field.  A finitely generated module `H` with
`Hom(H, L) = 0` is zero, by Nakayama's lemma.  Hence an object of `D⁻(R)` with finitely generated
cohomology is zero if it has no nonzero morphism to a shift of `L`.

## Main results

* `Module.subsingleton_of_forall_linearMap_eq_zero`: the statement for modules.
* `DerivedCategory.isZero_of_forall_hom_singleFunctor_eq_zero`: the statement in `D⁻(R)`.

## References

* [Lan26m] P. Lank, the proof of Lemma 6.8.
* [Stacks Project, Tag 06XS](https://stacks.math.columbia.edu/tag/06XS)

## Tags

local ring, residue field, Nakayama's lemma, derived category
-/

public section

open CategoryTheory CategoryTheory.Limits IsLocalRing
open scoped TensorProduct

universe u w

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- A finitely generated module over a local ring without nonzero linear maps to the residue field
is zero. -/
private theorem Module.subsingleton_of_forall_linearMap_residueField {H : Type*} [AddCommGroup H]
    [Module R H] [Module.Finite R H] (h : ∀ f : H →ₗ[R] ResidueField R, f = 0) :
    Subsingleton H := by
  have h₁ (g : ResidueField R ⊗[R] H →ₗ[ResidueField R] ResidueField R) : g = 0 := by
    ext x
    exact LinearMap.congr_fun (h ((g.restrictScalars R).comp (TensorProduct.mk R _ H 1))) x
  refine IsLocalRing.subsingleton_tensorProduct.1 (⟨fun x y ↦ ?_⟩ :
    Subsingleton (ResidueField R ⊗[R] H))
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff (ResidueField R)]
  exact fun g ↦ by rw [h₁ g, LinearMap.zero_apply]

/-- Let `L` be a nonzero module over a local ring that is killed by the maximal ideal.  A finitely
generated module without nonzero linear maps to `L` is zero. -/
theorem Module.subsingleton_of_forall_linearMap_eq_zero {H L : Type*} [AddCommGroup H]
    [Module R H] [Module.Finite R H] [AddCommGroup L] [Module R L] [Nontrivial L]
    (hL : Module.IsTorsionBySet R L (maximalIdeal R)) (h : ∀ f : H →ₗ[R] L, f = 0) :
    Subsingleton H := by
  obtain ⟨l, hl⟩ := exists_ne (0 : L)
  have h₁ : maximalIdeal R ≤ LinearMap.ker (LinearMap.toSpanSingleton R L l) :=
    fun a ha ↦ hL (x := l) (a := ⟨a, ha⟩)
  have h₂ : LinearMap.ker (LinearMap.toSpanSingleton R L l) = maximalIdeal R :=
    ((IsLocalRing.maximalIdeal.isMaximal R).eq_of_le
      (fun h ↦ hl (by simpa using (LinearMap.ker_eq_top.1 h ▸ rfl :
        LinearMap.toSpanSingleton R L l 1 = 0))) h₁).symm
  let i : ResidueField R →ₗ[R] L := (maximalIdeal R).liftQ _ h₁
  have hi : Function.Injective i := LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ h₂.le)
  refine Module.subsingleton_of_forall_linearMap_residueField fun f ↦ LinearMap.ext fun x ↦ hi ?_
  exact (LinearMap.congr_fun (h (i.comp f)) x).trans i.map_zero.symm

namespace DerivedCategory

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- Let `L` be a nonzero module over a local ring `R` that is killed by the maximal ideal.  An
object of `D⁻(R)` with finitely generated cohomology modules is zero if every morphism from it to a
shift of `L` is zero.  In the top degree `n`, the morphisms `M ⟶ L[-n]` are the linear maps
`Hⁿ(M) ⟶ L` (Stacks, Tag 06XS). -/
theorem isZero_of_forall_hom_singleFunctor_eq_zero {M : DerivedCategory (ModuleCat.{u} R)}
    (hM : TStructure.t.minus M)
    (hM' : ∀ n, Module.Finite R ((homologyFunctor (ModuleCat.{u} R) n).obj M))
    {L : ModuleCat.{u} R} [Nontrivial L] (hL : Module.IsTorsionBySet R L (maximalIdeal R))
    (h : ∀ (n : ℤ) (f : M ⟶ (singleFunctor (ModuleCat.{u} R) n).obj L), f = 0) : IsZero M := by
  by_contra h₀
  have := isLE_sup h₀ hM
  let n := M.sup
  let S := singleFunctor (ModuleCat.{u} R) n
  let τ : M ⟶ S.obj ((homologyFunctor (ModuleCat.{u} R) n).obj M) :=
    (TStructure.t.truncGEπ n).app M ≫ (truncGEIsoSingleHomologyOfIsLE M n).hom
  have := isIso_homologyMap_truncGEπ_app (C := ModuleCat.{u} R) n n le_rfl M
  have : IsIso ((homologyFunctor (ModuleCat.{u} R) n).map τ) := by
    rw [Functor.map_comp]
    infer_instance
  have : Subsingleton ((homologyFunctor (ModuleCat.{u} R) n).obj M) :=
    Module.subsingleton_of_forall_linearMap_eq_zero hL fun f ↦ congrArg ModuleCat.Hom.hom
      (S.map_injective ((eq_zero_of_epi_homologyMap n τ (S.map (ModuleCat.ofHom f)) (h n _)).trans
        (S.map_zero _ _).symm))
  exact not_isZero_homology_sup h₀ hM (ModuleCat.isZero_of_subsingleton _)

end DerivedCategory
