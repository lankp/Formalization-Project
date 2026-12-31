/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleAffineKernelBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmallEtaleAffineSectionBaseChange

/-!
# Flat base change of kernels on the small étale site

Every morphism of the small étale site of an algebraic space is étale, so it is flat on global
functions if the schemes are affine. Flat base change commutes with kernels. These are the steps of
the proof that the kernel of a morphism of quasi-coherent modules is quasi-coherent (Stacks 03M1).

## Main results

* `Module.BaseChange.bijective_liftBaseChange_ker`: flat base change commutes with kernels.
* `AlgebraicGeometry.Space.SmallEtale.flat_gamma_of_isAffine`: flatness on global functions.
* `AlgebraicGeometry.Space.SmallEtale.exists_hasSectionBaseChangeOn_pair_of_isQuasicoherentOnSite`:
  a covering over which the sections of two quasi-coherent modules are given by base change.

## References

* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03EC](https://stacks.math.columbia.edu/tag/03EC)
* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe m u

namespace Module.BaseChange

/-- Let `Bc` be a flat `A`-algebra and `g' : N₀ → N₁` a `Bc`-linear map that is the base change of
an `A`-linear map `g : M₀ → M₁`. Then the kernel of `g'` is the base change of the kernel of `g`. -/
@[ega "0 20.6.21" "partial"]
theorem bijective_liftBaseChange_ker (A Bc : Type*) [CommRing A] [CommRing Bc] [Algebra A Bc]
    [Module.Flat A Bc]
    {M₀ M₁ N₀ N₁ : Type*}
    [AddCommGroup M₀] [Module A M₀] [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup N₀] [Module A N₀] [Module Bc N₀] [IsScalarTower A Bc N₀]
    [AddCommGroup N₁] [Module A N₁] [Module Bc N₁] [IsScalarTower A Bc N₁]
    (g : M₀ →ₗ[A] M₁) (g' : N₀ →ₗ[Bc] N₁)
    (ρ₀ : M₀ →ₗ[A] N₀) (ρ₁ : M₁ →ₗ[A] N₁)
    (hcomm : ∀ x, ρ₁ (g x) = g' (ρ₀ x))
    (h₀ : Function.Bijective (ρ₀.liftBaseChange Bc))
    (h₁ : Function.Bijective (ρ₁.liftBaseChange Bc))
    (κ : LinearMap.ker g →ₗ[A] LinearMap.ker g')
    (hκ : ∀ x : LinearMap.ker g, ((κ x : N₀)) = ρ₀ (x : M₀)) :
    Function.Bijective (κ.liftBaseChange Bc) := by
  have hker : ∀ z : Bc ⊗[A] (LinearMap.ker g),
      ((κ.liftBaseChange Bc z : LinearMap.ker g') : N₀) =
        ρ₀.liftBaseChange Bc ((LinearMap.tensorKer Bc Bc g z : Bc ⊗[A] M₀)) := by
    intro z
    induction z <;> simp_all
  have hsq : ∀ z : Bc ⊗[A] M₀,
      ρ₁.liftBaseChange Bc (AlgebraTensorModule.lTensor Bc Bc g z) =
        g' (ρ₀.liftBaseChange Bc z) := by
    intro z
    induction z <;> simp_all
  refine ⟨fun z z' hzz' ↦ ?_, fun y ↦ ?_⟩
  · refine (LinearMap.tensorKerEquiv Bc Bc g).injective (Subtype.ext (h₀.1 ?_))
    rw [LinearMap.tensorKerEquiv_apply, LinearMap.tensorKerEquiv_apply, ← hker, ← hker,
      hzz']
  · obtain ⟨z, hz⟩ := h₀.2 (y : N₀)
    have hz0 : AlgebraTensorModule.lTensor Bc Bc g z = 0 := by
      refine h₁.1 ?_
      rw [hsq, hz, map_zero]
      exact y.2
    refine ⟨(LinearMap.tensorKerEquiv Bc Bc g).symm ⟨z, hz0⟩, Subtype.ext ?_⟩
    rw [hker, show (LinearMap.tensorKer Bc Bc g
      ((LinearMap.tensorKerEquiv Bc Bc g).symm ⟨z, hz0⟩) : Bc ⊗[A] M₀) = z from
      congrArg Subtype.val
        ((LinearMap.tensorKerEquiv Bc Bc g).apply_symm_apply ⟨z, hz0⟩), hz]

end Module.BaseChange

namespace AlgebraicGeometry.Space.SmallEtale

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- Let `h : U ⟶ W` be a morphism of étale charts with affine schemes. Then the global functions of
`U` are flat over those of `W`. -/
theorem flat_gamma_of_isAffine {U W : SmallEtale B S hS F} (h : U ⟶ W)
    (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj U)))
    (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj W)))
    [Algebra Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj W), ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj U), ⊤)]
    (halg : algebraMap
        Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj W), ⊤)
        Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj U), ⊤) =
      ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS F).map h)).appTop.hom) :
    Module.Flat
      Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj W), ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj U), ⊤) := by
  have := hU
  have := hW
  have : Etale ((BigFppfOver.toScheme B S hS).map
    ((SmallEtale.toOver B S hS F).map h)) := etale_toScheme_toOver_map B S hS F h
  rw [← RingHom.flat_algebraMap_iff, halg]
  exact ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map h)).flat_appTop

/-- Let `M` and `N` be quasi-coherent `𝒪_F`-modules and `V` an étale chart with affine scheme. There
is a finite covering of `V` by charts `Z i` with affine schemes such that, for every chart `W` with
affine scheme over some `Z i`, the sections of `M` and of `N` over `W` are the base changes of their
sections over `V`. -/
theorem exists_hasSectionBaseChangeOn_pair_of_isQuasicoherentOnSite
    (hF : IsAlgebraicSpace B S hS F)
    (M N : SheafOfModules.{m}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))
    (hM : M.IsQuasicoherentOnSite) (hN : N.IsQuasicoherentOnSite)
    (V : (smallEtaleRingedSite B S hS F hF).C)
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj V))) :
    ∃ (k : ℕ) (Z : Fin k → Over V) (gZ : ∀ i, Z i ⟶ Over.mk (𝟙 V)),
      Sieve.ofArrows Z gZ ∈ ((smallEtaleRingedSite B S hS F hF).J.over V) (Over.mk (𝟙 V)) ∧
        (∀ i, IsAffine ((BigFppfOver.toScheme B S hS).obj
          ((SmallEtale.toOver B S hS F).obj (Z i).left))) ∧
        HasSectionBaseChangeOn B S hS F hF
            (SheafOfModules.uliftForPresentation.{u + 1, u, u, m, u + 1} (M.over V))
            (fun W ↦ IsAffine ((BigFppfOver.toScheme B S hS).obj
              ((SmallEtale.toOver B S hS F).obj W.left)) ∧ ∃ i, Nonempty (W ⟶ Z i)) ∧
        HasSectionBaseChangeOn B S hS F hF
            (SheafOfModules.uliftForPresentation.{u + 1, u, u, m, u + 1} (N.over V))
            (fun W ↦ IsAffine ((BigFppfOver.toScheme B S hS).obj
              ((SmallEtale.toOver B S hS F).obj W.left)) ∧ ∃ i, Nonempty (W ⟶ Z i)) := by
  obtain ⟨k₁, Y₁, g₁, hcov₁, hbc₁⟩ :=
    exists_hasSectionBaseChangeOn_of_isQuasicoherentOnSite B S hS F hF M hM V hV
  obtain ⟨k₂, Y₂, g₂, hcov₂, hbc₂⟩ :=
    exists_hasSectionBaseChangeOn_of_isQuasicoherentOnSite B S hS F hF N hN V hV
  obtain ⟨k, Z, gZ, hZaff, hle, hcov, -⟩ :=
    exists_finite_affine_ofArrows_le_over B S hS F hF (Over.mk (𝟙 V)) hV
      (Sieve.ofArrows Y₁ g₁ ⊓ Sieve.ofArrows Y₂ g₂)
      (((smallEtaleRingedSite B S hS F hF).J.over V).intersection_covering hcov₁ hcov₂)
  refine ⟨k, Z, gZ, hcov, hZaff, fun W hW ↦ ?_, fun W hW ↦ ?_⟩
  · obtain ⟨hWaff, i, ⟨b⟩⟩ := hW
    obtain ⟨j, a, -⟩ := (Sieve.mem_ofArrows_iff Y₁ g₁ (b ≫ gZ i)).1
      ((Sieve.ofArrows Y₁ g₁).downward_closed (hle i).1 b)
    exact hbc₁ W ⟨hWaff, j, ⟨a⟩⟩
  · obtain ⟨hWaff, i, ⟨b⟩⟩ := hW
    obtain ⟨j, a, -⟩ := (Sieve.mem_ofArrows_iff Y₂ g₂ (b ≫ gZ i)).1
      ((Sieve.ofArrows Y₂ g₂).downward_closed (hle i).2 b)
    exact hbc₂ W ⟨hWaff, j, ⟨a⟩⟩

end AlgebraicGeometry.Space.SmallEtale
