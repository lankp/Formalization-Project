/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjMapDomain/MapDomain.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.TwistIso
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjMapDomain.Hom
public import SchemeTheory.ConstructionsOfSchemes.RelativeTwistRigidity.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The domains of definition over the affine opens of the base

Let `ψ : A ⟶ B` be a homomorphism of quasi-coherent graded `𝒪_S`-algebras. Over an affine open `U`
of `S` it induces a morphism to `Proj A(U)` on an open `U(ψ_U)` of `Proj B(U)`. For affine opens `U
⊆ V`, the inverse image of `U(ψ_V)` in `Proj B(U)` is `U(ψ_U)` [Stacks, Tag 07ZG].

## Main definitions

* `chartDomain`: the open `U(ψ_U)` of `Proj B(U)` on which `ψ` induces a morphism to `Proj A(U)`.

## Main results

* `mapDomain_comp_eq_of_generates`: if near every point each homogeneous element of `𝒜₂` is, up to
  an element of degree zero, in the image of `ρ : 𝒜₁ →+*ᵍ 𝒜₂`, then `U(ψ ∘ ρ) = U(ψ)` for every `ψ :
  𝒜₂ →+*ᵍ ℬ`.
* `projInclusionMap_preimage_chartDomain`: for affine opens `U ⊆ V`, the inverse image of `U(ψ_V)`
  under `Proj B(U) ⟶ Proj B(V)` is `U(ψ_U)`.

## References

* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01MZ](https://stacks.math.columbia.edu/tag/01MZ)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry HomogeneousIdeal
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.ProjTwistCompare
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeTwistRigidity

namespace DCAG.AlgebraicGeometry.RelativeProjMapDomain

attribute [local instance_reducible] ProjectiveSpectrum.top

universe u w w' w''

section Algebraic

variable {A₁ A₂ B : Type u} {σ₁ : Type w} {σ₂ : Type w'} {τ : Type w''}
  [CommRing A₁] [CommRing A₂] [CommRing B]
  [SetLike σ₁ A₁] [AddSubgroupClass σ₁ A₁]
  [SetLike σ₂ A₂] [AddSubgroupClass σ₂ A₂]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜₁ : ℕ → σ₁) (𝒜₂ : ℕ → σ₂) (ℬ : ℕ → τ)
  [GradedRing 𝒜₁] [GradedRing 𝒜₂] [GradedRing ℬ]

omit [AddSubgroupClass σ₁ A₁] [GradedRing 𝒜₁] in
/-- If near every point each homogeneous element of `𝒜₂` is, up to an element of degree zero, in the
image of `ρ : 𝒜₁ →+*ᵍ 𝒜₂`, then `U(ψ ∘ ρ) = U(ψ)` for every `ψ : 𝒜₂ →+*ᵍ ℬ`. -/
theorem mapDomain_comp_eq_of_generates (ρ : 𝒜₁ →+*ᵍ 𝒜₂) (ψ : 𝒜₂ →+*ᵍ ℬ)
    (hgen : Generates ρ) :
    mapDomain 𝒜₁ ℬ (ψ.comp ρ) = mapDomain 𝒜₂ ℬ ψ := by
  refine le_antisymm (mapDomain_comp_le 𝒜₁ 𝒜₂ ℬ ρ ψ) fun z hz ↦ ?_
  obtain ⟨k, a, hk, ha, haz⟩ := (mem_mapDomain_iff 𝒜₂ ℬ ψ z).mp hz
  obtain ⟨d, c, hd, hac⟩ :=
    hgen k ⟨a, ha⟩ ((mapHom 𝒜₂ ℬ ψ).base (⟨z, hz⟩ : (mapDomain 𝒜₂ ℬ ψ).toScheme))
  have hψd : ψ (ρ (d : A₁)) ∉ (z : ProjectiveSpectrum ℬ).asHomogeneousIdeal :=
    (notMem_mapHom_base_iff 𝒜₂ ℬ ψ (⟨z, hz⟩ : (mapDomain 𝒜₂ ℬ ψ).toScheme)
      (ρ.map_mem d.2)).mp hd
  refine (mem_mapDomain_iff 𝒜₁ ℬ (ψ.comp ρ) z).mpr ⟨k, (c : A₁), hk, c.2, ?_⟩
  have hprod : (ψ.comp ρ) (c : A₁) = ψ a * ψ (ρ (d : A₁)) := by
    change ψ (ρ (c : A₁)) = ψ a * ψ (ρ (d : A₁))
    rw [← map_mul, ← hac]
  rw [hprod]
  exact fun hmem ↦ ((z : ProjectiveSpectrum ℬ).isPrime.mem_or_mem hmem).elim haz hψd

end Algebraic

section Relative

variable {S : Scheme.{u}} {A B : SheafGradedAlgebra S}

namespace SheafGradedAlgebraHom

variable (ψ : SheafGradedAlgebraHom A B)

/-- The open `U(ψ_U)` of `Proj B(U)` on which `ψ` induces a morphism to `Proj A(U)`. -/
@[ega "II 3.5.1" "partial"]
def chartDomain (U : S.Opens) : (AlgebraicGeometry.Proj (B.grading U)).Opens :=
  mapDomain (A.grading U) (B.grading U) (ψ.sectionHom U)

/-- For affine opens `U ⊆ V`, the inverse image of `U(ψ_V)` under `Proj B(U) ⟶ Proj B(V)` is
`U(ψ_U)`. -/
@[ega "II 3.5.1" "partial"]
theorem projInclusionMap_preimage_chartDomain (U V : S.Opens) (h : U ≤ V)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    projInclusionMap B U V h hU hV ⁻¹ᵁ ψ.chartDomain V = ψ.chartDomain U := by
  have key : projInclusionMap B U V h hU hV ⁻¹ᵁ ψ.chartDomain V =
      mapDomain (A.grading V) (B.grading U) ((B.res h).comp (ψ.sectionHom V)) := by
    rw [← projInclusionMap_eq_comp B U V h hU hV, Scheme.Hom.comp_preimage,
      projMapData_hom, chartDomain,
      mapHom_preimage_mapDomain (A.grading V) (B.grading V) (B.grading U)
        (ψ.sectionHom V) (B.res h),
      ← Scheme.Hom.comp_preimage, projInclusionTopSection_ι B U V h hU hV]
    rfl
  rw [key, ψ.res_comp_sectionHom h,
    mapDomain_comp_eq_of_generates (A.grading V) (A.grading U) (B.grading U)
      (A.res h) (ψ.sectionHom U) (generates_res A U V h hU hV)]
  rfl

end SheafGradedAlgebraHom

end Relative

end DCAG.AlgebraicGeometry.RelativeProjMapDomain

end
