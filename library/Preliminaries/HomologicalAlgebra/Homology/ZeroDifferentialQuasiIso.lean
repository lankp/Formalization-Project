/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/LocallyConcentratedFormality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Quasi-isomorphisms to complexes with zero differential

## Main results

* `CategoryTheory.ShortComplex.isIso_homologyMap_of_isLimit`: a morphism of short complexes which
  identifies the middle term of the source, whose second map is zero, with the cycles of the target
  induces an isomorphism on homology.
* `CochainComplex.quasiIso_of_iCycles_comp_eq`: a criterion for a map to a complex with zero
  differential to be a quasi-isomorphism. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

variable {C : Type*} [Category* C] [Abelian C]

/-- Let $\varphi : S_1 \to S_2$ be a morphism of short complexes.  If $\varphi_1$ is an epimorphism,
the second map of $S_1$ is zero and $\varphi_2$ is a kernel of the second map of $S_2$, then
$\varphi$ induces an isomorphism on homology. -/
theorem isIso_homologyMap_of_isLimit {S₁ S₂ : ShortComplex C} (φ : S₁ ⟶ S₂)
    (hφ₁ : Epi φ.τ₁) (hg₁ : S₁.g = 0)
    (hφ : IsLimit (KernelFork.ofι φ.τ₂ (by rw [φ.comm₂₃, hg₁, zero_comp] : φ.τ₂ ≫ S₂.g = 0))) :
    IsIso (ShortComplex.homologyMap φ) := by
  have := S₁.isIso_iCycles hg₁
  have : Mono φ.τ₂ := mono_of_isLimit_fork hφ
  have hmono : Mono (ShortComplex.cyclesMap φ) := by
    have : Mono (ShortComplex.cyclesMap φ ≫ S₂.iCycles) := by
      rw [ShortComplex.cyclesMap_i]
      infer_instance
    exact mono_of_mono _ S₂.iCycles
  obtain ⟨u, hu⟩ := KernelFork.IsLimit.lift' hφ S₂.iCycles S₂.iCycles_g
  have hepi : Epi (ShortComplex.cyclesMap φ) := by
    have h : (u ≫ inv S₁.iCycles) ≫ ShortComplex.cyclesMap φ = 𝟙 _ := by
      rw [← cancel_mono S₂.iCycles, Category.assoc, Category.assoc, ShortComplex.cyclesMap_i,
        IsIso.inv_hom_id_assoc, Category.id_comp]
      exact hu
    exact epi_of_epi_fac h
  exact ShortComplex.isIso_homologyMap_of_isIso_cyclesMap_of_epi (isIso_of_mono_of_epi _) hφ₁

end CategoryTheory.ShortComplex

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C]

/-- Let $\iota : L \to K$ be a quasi-isomorphism and $\pi : L \to Z$ a map to a complex with zero
differential.  If on the cycles of each degree $k$ the map $\pi$ is $\iota$ followed by the
projection to $H^k(K)$ and an isomorphism $H^k(K) \cong Z^k$, then $\pi$ is a quasi-isomorphism. -/
theorem quasiIso_of_iCycles_comp_eq {L K Z : CochainComplex C ℤ} (ι : L ⟶ K)
    [QuasiIso ι] (π : L ⟶ Z) (hZ : ∀ i j, Z.d i j = 0) (e : ∀ k, K.homology k ≅ Z.X k)
    (h : ∀ k, L.iCycles k ≫ π.f k =
      HomologicalComplex.cyclesMap ι k ≫ K.homologyπ k ≫ (e k).hom) :
    QuasiIso π := by
  rw [quasiIso_iff]
  intro k
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let θ : Z.homology k ⟶ Z.X k := (Z.isoHomologyπ (k - 1) k (by simp) (hZ _ _)).inv ≫
    (Z.iCyclesIso k (k + 1) (by simp) (hZ _ _)).hom
  have hθ : HomologicalComplex.homologyMap π k ≫ θ =
      HomologicalComplex.homologyMap ι k ≫ (e k).hom := by
    rw [← cancel_epi (L.homologyπ k), HomologicalComplex.homologyπ_naturality_assoc,
      HomologicalComplex.homologyπ_naturality_assoc]
    simp only [θ, HomologicalComplex.isoHomologyπ_hom_inv_id_assoc,
      HomologicalComplex.iCyclesIso_hom, HomologicalComplex.cyclesMap_i, h]
  have : IsIso (HomologicalComplex.homologyMap π k ≫ θ) := by
    rw [hθ]
    infer_instance
  exact IsIso.of_isIso_comp_right _ θ

end CochainComplex
