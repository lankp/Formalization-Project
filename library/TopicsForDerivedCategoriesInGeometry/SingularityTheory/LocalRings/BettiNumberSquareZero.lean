/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Algebra.Module.SpanRankOperations
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.BettiNumber

/-!
# Betti numbers over a local ring whose maximal ideal has square zero

Let $(R,\mathfrak m,k)$ be a local ring with $\mathfrak m^2=0$ and let
$e=\dim_k\mathfrak m/\mathfrak m^2$ be finite.  The first syzygy of `k` is
$\mathfrak m\cong k^e$, so the Betti numbers of `k` are $\beta_n=e^n$.

## Main results

* `IsLocalRing.length_ext_succ_residueField`: dimension shifting for a maximal ideal isomorphic to
  $k^e$.
* `IsLocalRing.bettiNumber_residueField_of_sq_eq_bot`: the Betti numbers of `k` are $e^n$.

## Tags

Betti number, local ring, square zero
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- $\operatorname{Ext}^0(k,k)$ has length one. -/
theorem length_ext_zero_residueField :
    Module.length R (Ext.{u} (ModuleCat.of R (ResidueField R)) (ModuleCat.of R (ResidueField R))
      0) = 1 := by
  let f : (ResidueField R →ₗ[R] ResidueField R) →ₗ[R] ResidueField R := LinearMap.applyₗ 1
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun g hg ↦ LinearMap.ext fun x ↦ ?_, fun c ↦
      ⟨LinearMap.mulLeft R c, mul_one c⟩⟩
    obtain ⟨r, rfl⟩ := residue_surjective x
    have : residue R r = r • (1 : ResidueField R) := (Algebra.algebraMap_eq_smul_one r)
    rw [this, map_smul, show g 1 = 0 from hg, smul_zero, LinearMap.zero_apply]
  have : IsSimpleModule R (ResidueField R) :=
    isSimpleModule_iff_quot_maximal.2 ⟨maximalIdeal R, inferInstance, ⟨LinearEquiv.refl R _⟩⟩
  rw [(Ext.linearEquiv₀ (R := R)).length_eq, ModuleCat.homLinearEquiv.length_eq,
    (LinearEquiv.ofBijective f hf).length_eq, Module.length_eq_one]

/-- For an exact sequence $0\to X\to R\to k\to0$, the connecting maps
$\operatorname{Ext}^n(X,k)\to\operatorname{Ext}^{n+1}(k,k)$ are bijective. -/
private theorem bijective_precompOfLinear_extClass {X : ModuleCat.{u} R}
    {i : X ⟶ ModuleCat.of R R} {p : ModuleCat.of R R ⟶ ModuleCat.of R (ResidueField R)}
    {hip : i ≫ p = 0} (hS : (ShortComplex.mk i p hip).ShortExact) (n : ℕ) :
    Function.Bijective (hS.extClass.precompOfLinear R (ModuleCat.of R (ResidueField R))
      (add_comm 1 n)) := by
  let k := ModuleCat.of R (ResidueField R)
  have hi (y : X) : i y ∈ maximalIdeal R := by
    let q : R →ₗ[R] ResidueField R := p.hom
    have hq (r : R) : q r = residue R r * q 1 := by
      calc q r = q (r • 1) := by rw [smul_eq_mul, mul_one]
        _ = residue R r * q 1 := (q.map_smul r 1).trans (Algebra.smul_def _ _)
    obtain ⟨r, hr⟩ : ∃ r, q r = 1 := (ModuleCat.epi_iff_surjective p).1 hS.epi_g 1
    have h1 : q 1 ≠ 0 := fun h ↦ one_ne_zero (α := ResidueField R) (by rw [← hr, hq, h, mul_zero])
    refine (residue_eq_zero_iff _).1 ((mul_eq_zero.1 ?_).resolve_right h1)
    rw [← hq]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hip) y
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun x ↦
    Ext.contravariant_sequence_exact₃ hS k x (Ext.eq_zero_of_projective _) (add_comm 1 n)⟩
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₁ hS k x (add_comm 1 n) hx
  rcases n with _ | n
  · obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).surjective y
    rw [Ext.mk₀_comp_mk₀, show i ≫ g = 0 from ?_, Ext.mk₀_zero]
    ext z
    change g (i z) = 0
    rw [← mul_one (i z), ← smul_eq_mul, map_smul, Algebra.smul_def]
    exact mul_eq_zero_of_left ((residue_eq_zero_iff _).2 (hi z)) _
  · rw [Ext.eq_zero_of_projective y, Ext.comp_zero]

/-- If $\mathfrak m\cong k^e$, then $\operatorname{Ext}^{n+1}(k,k)$ has `e` times the length of
$\operatorname{Ext}^n(k,k)$. -/
theorem length_ext_succ_residueField {e : ℕ}
    (φ : (Fin e → ResidueField R) ≃ₗ[R] maximalIdeal R) (n : ℕ) :
    Module.length R (Ext.{u} (ModuleCat.of R (ResidueField R)) (ModuleCat.of R (ResidueField R))
      (n + 1)) =
    e * Module.length R (Ext.{u} (ModuleCat.of R (ResidueField R))
      (ModuleCat.of R (ResidueField R)) n) := by
  let k := ModuleCat.of R (ResidueField R)
  let X : Fin e → ModuleCat.{u} R := fun _ ↦ k
  let i : (⨁ X) ⟶ ModuleCat.of R R := (ModuleCat.biproductIsoPi X).hom ≫
    ModuleCat.ofHom ((maximalIdeal R).subtype.comp φ.toLinearMap)
  let p : ModuleCat.of R R ⟶ k := ModuleCat.ofHom (Algebra.linearMap R (ResidueField R))
  have hi (r : maximalIdeal R) : ∃ y, i y = (r : R) :=
    ⟨(ModuleCat.biproductIsoPi X).inv (φ.symm r), by simp [i]⟩
  have hi' (y) : i y ∈ maximalIdeal R := (φ ((ModuleCat.biproductIsoPi X).hom y)).2
  have hip : i ≫ p = 0 := by
    ext y
    exact (residue_eq_zero_iff _).2 (hi' y)
  have hS : (ShortComplex.mk i p hip).ShortExact :=
    { exact := (ShortComplex.moduleCat_exact_iff _).2 fun r hr ↦
        hi ⟨r, (residue_eq_zero_iff r).1 hr⟩
      mono_f := by
        have : Mono (ModuleCat.ofHom ((maximalIdeal R).subtype.comp φ.toLinearMap)) :=
          (ModuleCat.mono_iff_injective _).2 (Subtype.val_injective.comp φ.injective)
        exact mono_comp _ _
      epi_g := (ModuleCat.epi_iff_surjective _).2 residue_surjective }
  let δ := hS.extClass.precompOfLinear R k (add_comm 1 n)
  have hδ : Function.Bijective δ := bijective_precompOfLinear_extClass hS n
  let β : Ext.{u} (⨁ X) k n ≃ₗ[R] (Fin e → Ext.{u} k k n) :=
    { Ext.biproductAddEquiv (biproduct.isBilimit X) k n with
      map_smul' := fun r x ↦ funext fun j ↦ Ext.comp_smul _ _ (zero_add n) _ }
  rw [← (LinearEquiv.ofBijective δ hδ).length_eq, β.length_eq, Module.length_pi]
  simp [k]

/-- Let $(R,\mathfrak m,k)$ be a Noetherian local ring with $\mathfrak m^2=0$ and let `e` be the
minimal number of generators of $\mathfrak m$.  Then $\beta_n^R(k)=e^n$. -/
theorem bettiNumber_residueField_of_sq_eq_bot [IsNoetherianRing R] (h : maximalIdeal R ^ 2 = ⊥)
    (n : ℕ) : bettiNumber R (ResidueField R) n = (maximalIdeal R).spanFinrank ^ n := by
  have hbot : maximalIdeal R • (⊤ : Submodule R (maximalIdeal R)) = ⊥ := by
    refine Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype ?_
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, Submodule.map_bot, ← h,
      pow_two, smul_eq_mul]
  let φ : (Fin (Module.finrank (ResidueField R) (CotangentSpace R)) → ResidueField R) ≃ₗ[R]
      maximalIdeal R :=
    ((Module.finBasis (ResidueField R) (CotangentSpace R)).equivFun.restrictScalars R).symm.trans
      (Submodule.quotEquivOfEqBot _ hbot)
  have hlen : Module.length R (Ext.{u} (ModuleCat.of R (ResidueField R))
      (ModuleCat.of R (ResidueField R)) n) = ((maximalIdeal R).spanFinrank ^ n : ℕ) := by
    rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
    induction n with
    | zero => rw [length_ext_zero_residueField, pow_zero, Nat.cast_one]
    | succ n ih => rw [length_ext_succ_residueField φ, ih, pow_succ', Nat.cast_mul]
  exact bettiNumber_eq_of_length_eq hlen

end IsLocalRing
