/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/TorCriterion/NilpotentIdeal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.Tensor
public import Preliminaries.CommutativeAlgebra.Flat.TorCriterion.Tor1Vanishing
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Flatness from the vanishing of `Tor₁`

Let `I` be an ideal of `R` and let `M` be an `R`-module with `M/IM` flat over `R/I` and
`Tor₁^R(R/I, M) = 0`.

## Main results

* `tor1_vanishes_of_annihilated`: `Tor₁^R(N, M) = 0` for every `N` annihilated by a power of `I`.
* `flat_quotient_pow`: `M/IⁿM` is flat over `R/Iⁿ` for every `n ≥ 1`.

If `I` is nilpotent, then `M` is flat over `R`.

## References

* [Stacks Project, Tag 051C](https://stacks.math.columbia.edu/tag/051C)
-/

@[expose] public section

open CategoryTheory TensorProduct

universe u

/-! ## Flatness of `M ⧸ J M` over `R ⧸ J` -/

section BaseChangeFlat

variable {R : Type u} [CommRing R] (I : Ideal R)
variable {M : Type u} [AddCommGroup M] [Module R M]

open DCAG.Flatness.TorComplex in
/-- If `Tor₁^R(Fr ⧸ P, M) = 0`, then `rTensor M P.subtype : P ⊗_R M → Fr ⊗_R M` is injective. -/
theorem rTensor_subtype_injective_of_tor1_vanishes
    {Fr : Type u} [AddCommGroup Fr] [Module R Fr] (P : Submodule R Fr)
    (hQ : Tor1Vanishes R (Fr ⧸ P) M) :
    Function.Injective (LinearMap.rTensor M P.subtype) := by
  let Pr : ProjectiveResolution (ModuleCat.of R M) := ProjectiveResolution.of (ModuleCat.of R M)
  set S := (shortCx P).map (torPhi Pr.complex) with hSdef
  have hS : S.ShortExact := mappedSES_shortExact P Pr
  have hrel : (ComplexShape.down ℕ).Rel 1 0 := by simp [ComplexShape.down]
  have hX3 : Limits.IsZero (S.X₃.homology 1) :=
    Limits.IsZero.of_iso hQ (torIsoHomology Pr (Fr ⧸ P)).symm
  have hδ0 : hS.δ 1 0 hrel = 0 := hX3.eq_of_src _ _
  have e1 := hS.homology_exact₁ 1 0 hrel
  have hmono : Mono (HomologicalComplex.homologyMap S.f 0) := e1.mono_g hδ0
  exact (mono_homologyMap_zero_iff (ModuleCat.ofHom P.subtype) Pr).mp hmono

/-- If `Tor₁^R(N, M) = 0` for every `R`-module `N` annihilated by the ideal `J`, then `M ⧸ JM` is
flat over `R ⧸ J`. See also [SGA, 1 IV 5.2], [SGA, 1 IV 5.3], [EGA, 0 6.1.1]. -/
@[sga "1 IV 5.4"]
theorem flat_quotient_of_tor1_vanishes
    {J : Ideal R}
    (hKill : ∀ N : Type u, ∀ _ : AddCommGroup N, ∀ _ : Module R N,
        J • (⊤ : Submodule R N) = ⊥ → Tor1Vanishes R N M) :
    Module.Flat (R ⧸ J) (M ⧸ (J • (⊤ : Submodule R M))) := by
  have hflat : Module.Flat (R ⧸ J) ((R ⧸ J) ⊗[R] M) := by
    rw [Module.Flat.iff_rTensor_injective']
    intro K
    rw [← rTensor_restrictScalars_injective_iff]
    set P : Submodule R (R ⧸ J) := K.restrictScalars R with hPdef
    change Function.Injective (LinearMap.rTensor M (P.subtype))
    have hkill : J • (⊤ : Submodule R ((R ⧸ J) ⧸ P)) = ⊥ := by
      rw [eq_bot_iff, Submodule.smul_le]
      intro r hr x _
      rw [Submodule.mem_bot]
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective P x
      rw [← Submodule.Quotient.mk_smul]
      have : r • z = 0 := by
        obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hr,
          zero_mul]
      rw [this, Submodule.Quotient.mk_zero]
    have hQ : Tor1Vanishes R ((R ⧸ J) ⧸ P) M := hKill ((R ⧸ J) ⧸ P) _ _ hkill
    exact rTensor_subtype_injective_of_tor1_vanishes P hQ
  exact Module.Flat.of_linearEquiv (quotTensorRIEquiv J).symm

end BaseChangeFlat

variable {R : Type u} [CommRing R] (I : Ideal R)
variable {M : Type u} [AddCommGroup M] [Module R M]

/-- If `M/IM` is flat over `R/I` and `Tor₁^R(R/I, M) = 0`, then `Tor₁^R(N, M) = 0` for every
`R`-module `N` annihilated by `Iᵐ` for some `m`. See also [SGA, 1 IV 5.2], [SGA, 3 VIB 12.7],
[SGA, 1 IV 5.3]. -/
@[stacks 051C "(2)"]
theorem tor1_vanishes_of_annihilated
    (H1 : Module.Flat (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M))))
    (H2 : Tor1Vanishes R (R ⧸ I) M)
    (N : Type u) [AddCommGroup N] [Module R N]
    (m : ℕ) (hN : (I ^ m) • (⊤ : Submodule R N) = ⊥) :
    Tor1Vanishes R N M := by
  induction m generalizing N with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul] at hN
    have : Subsingleton N := ⟨fun a b ↦ by
      have ha : a ∈ (⊤ : Submodule R N) := Submodule.mem_top
      have hb : b ∈ (⊤ : Submodule R N) := Submodule.mem_top
      rw [hN, Submodule.mem_bot] at ha hb
      rw [ha, hb]⟩
    exact tor1_isZero_of_subsingleton N
  | succ k ih =>
    set P : Submodule R N := I • (⊤ : Submodule R N) with hPdef
    have hkP : I ^ k • P = ⊥ := by
      rw [hPdef, smul_smul, ← pow_succ]
      exact hN
    have hPtop : (I ^ k) • (⊤ : Submodule R P) = ⊥ := by
      have hmap : ((I ^ k) • (⊤ : Submodule R P)).map P.subtype = I ^ k • P := by
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
      have hinj : Function.Injective (Submodule.map P.subtype) :=
        Submodule.map_injective_of_injective Subtype.coe_injective
      apply hinj
      rw [Submodule.map_bot, hmap, hkP]
    have ha : Tor1Vanishes R P M := ih P hPtop
    have hQkill : I • (⊤ : Submodule R (N ⧸ P)) = ⊥ := by
      have hmap : I • (⊤ : Submodule R (N ⧸ P)) = (I • (⊤ : Submodule R N)).map P.mkQ := by
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
      rw [hmap, ← hPdef, Submodule.mkQ_map_self]
    have hb : Tor1Vanishes R (N ⧸ P) M := tor1_vanishes_of_smul_eq_bot I H1 H2 (N ⧸ P) hQkill
    exact tor1_vanishes_of_submodule N P ha hb

/-- If `M/IM` is flat over `R/I` and `Tor₁^R(R/I, M) = 0`, then for every `n ≥ 1` the
`R/Iⁿ`-module `M/IⁿM` is flat over `R/Iⁿ`. See also [SGA, 1 IV 5.5], [SGA, 3 VIB 12.7],
[EGA, 0 10.2.1], [EGA, 0 10.2.2], [SGA, 1 IV 5.6]. -/
@[stacks 051C "(1)"]
theorem flat_quotient_pow
    (H1 : Module.Flat (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M))))
    (H2 : Tor1Vanishes R (R ⧸ I) M) :
    ∀ n : ℕ, 1 ≤ n →
      Module.Flat (R ⧸ I ^ n) (M ⧸ ((I ^ n) • (⊤ : Submodule R M))) := by
  intro n hn
  exact flat_quotient_of_tor1_vanishes
    (fun N _ _ hN ↦ tor1_vanishes_of_annihilated I H1 H2 N n hN)
