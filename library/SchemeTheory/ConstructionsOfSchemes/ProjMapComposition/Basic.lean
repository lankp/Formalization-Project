/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjMapComposition/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistChain.MY
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The morphism of homogeneous spectra induced by a composite

Let `φ : 𝒜 →+*ᵍ ℬ` and `ψ : ℬ →+*ᵍ 𝒞` be homomorphisms of nonnegatively graded rings. The domain of
the morphism induced by `ψ.comp φ` is isomorphic to `V = r_ψ⁻¹(U(φ))`, and on `V` the morphism is
`r_ψ` followed by `r_φ` [Stacks, Tag 01MZ].

## Main results

* `mapHom_comp`: the morphism induced by a composite of graded ring homomorphisms is the composite
  of the induced morphisms.
* `homOfLE_mapDomainCompIso_inv_morphismRestrict`: on the standard open `D₊((ψ ∘ φ) f)` of `U(ψ ∘
  φ)`, the isomorphism with `r_ψ⁻¹(U(φ))` followed by the restriction of `r_ψ` is the morphism
  `mapAwayHomRes` to `D₊(φ f)`.

## References

* [Stacks Project, Tag 01MZ](https://stacks.math.columbia.edu/tag/01MZ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open DCAG.AlgebraicGeometry.ProjShared

namespace DCAG.AlgebraicGeometry.ProjTwistChain

attribute [local implicit_reducible] GradedRingHom.comp

universe u w w' w''

variable {A B C : Type u} {σ : Type w} {τ : Type w'} {υ : Type w''}
  [CommRing A] [CommRing B] [CommRing C]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  [SetLike υ C] [AddSubgroupClass υ C]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) (𝒞 : ℕ → υ) [GradedRing 𝒜] [GradedRing ℬ] [GradedRing 𝒞]

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
/-- On the standard open `D₊((ψ ∘ φ) f)` of `U(ψ ∘ φ)`, the isomorphism with `r_ψ⁻¹(U(φ))` followed
by the restriction of `r_ψ` is the morphism `mapAwayHomRes` to `D₊(φ f)`. -/
theorem homOfLE_mapDomainCompIso_inv_morphismRestrict (φ : 𝒜 →+*ᵍ ℬ) (ψ : ℬ →+*ᵍ 𝒞)
    {d : ℕ} (hd : 0 < d) {f : A} (hf : f ∈ 𝒜 d) :
    ((AlgebraicGeometry.Proj 𝒞).homOfLE
          (basicOpen_le_mapDomain 𝒜 𝒞 (ψ.comp φ) hd hf) ≫
        ((mapDomain ℬ 𝒞 ψ).ι.isoImage (mapHom ℬ 𝒞 ψ ⁻¹ᵁ mapDomain 𝒜 ℬ φ) ≪≫
          (AlgebraicGeometry.Proj 𝒞).isoOfEq
            (mapDomain_comp 𝒜 ℬ 𝒞 φ ψ).symm).inv) ≫
        (mapHom ℬ 𝒞 ψ ∣_ mapDomain 𝒜 ℬ φ) =
      mapAwayHomRes 𝒜 ℬ 𝒞 φ ψ hd hf ≫
        (AlgebraicGeometry.Proj ℬ).homOfLE (basicOpen_le_mapDomain 𝒜 ℬ φ hd hf) := by
  have hmem : φ f ∈ ℬ d := mem_of_mem 𝒜 ℬ φ hf
  have hle : AlgebraicGeometry.Proj.basicOpen 𝒞 ((ψ.comp φ) f) ≤ mapDomain ℬ 𝒞 ψ :=
    basicOpen_le_mapDomain ℬ 𝒞 ψ hd hmem
  have hlocal : (AlgebraicGeometry.Proj 𝒞).homOfLE hle ≫ mapHom ℬ 𝒞 ψ =
      mapAwayHom ℬ 𝒞 ψ hd hmem := homOfLE_mapHom ℬ 𝒞 ψ hd hmem
  have hchain : ((AlgebraicGeometry.Proj 𝒞).homOfLE
          (basicOpen_le_mapDomain 𝒜 𝒞 (ψ.comp φ) hd hf) ≫
        ((mapDomain ℬ 𝒞 ψ).ι.isoImage (mapHom ℬ 𝒞 ψ ⁻¹ᵁ mapDomain 𝒜 ℬ φ) ≪≫
          (AlgebraicGeometry.Proj 𝒞).isoOfEq
            (mapDomain_comp 𝒜 ℬ 𝒞 φ ψ).symm).inv) ≫
        (mapHom ℬ 𝒞 ψ ⁻¹ᵁ mapDomain 𝒜 ℬ φ).ι =
      (AlgebraicGeometry.Proj 𝒞).homOfLE hle := by
    rw [← cancel_mono (mapDomain ℬ 𝒞 ψ).ι]
    simp only [Category.assoc, Iso.trans_inv, Scheme.Opens.isoImage_ι_inv_ι,
      Scheme.isoOfEq_inv_ι, Scheme.homOfLE_ι]
  rw [← cancel_mono (mapDomain 𝒜 ℬ φ).ι]
  simp only [Category.assoc]
  rw [morphismRestrict_ι, Scheme.homOfLE_ι, mapAwayHomRes_ι, ← hlocal]
  simp only [← Category.assoc]
  rw [hchain]

/-- [Stacks, Tag 01MZ] The morphism induced by a composite of graded ring homomorphisms is the
composite of the induced morphisms. Here `e` is the canonical isomorphism of `V = r_ψ⁻¹(U(φ))` with
`U(ψ ∘ φ)`. -/
@[stacks 01MZ "the composite of the morphisms", ega "II 2.8.4"]
theorem mapHom_comp (φ : 𝒜 →+*ᵍ ℬ) (ψ : ℬ →+*ᵍ 𝒞) :
    let V := mapHom ℬ 𝒞 ψ ⁻¹ᵁ mapDomain 𝒜 ℬ φ
    let e := ((mapDomain ℬ 𝒞 ψ).ι.isoImage V) ≪≫
      (AlgebraicGeometry.Proj 𝒞).isoOfEq (mapDomain_comp 𝒜 ℬ 𝒞 φ ψ).symm
    e.hom ≫ mapHom 𝒜 𝒞 (ψ.comp φ) =
      ((mapHom ℬ 𝒞 ψ) ∣_ mapDomain 𝒜 ℬ φ) ≫ mapHom 𝒜 ℬ φ := by
  intro V e
  rw [← Iso.eq_inv_comp]
  refine mapDomain_hom_ext 𝒜 𝒞 (ψ.comp φ) _ _ fun d hd g hg ↦ ?_
  rw [homOfLE_mapHom 𝒜 𝒞 (ψ.comp φ) hd hg, mapAwayHom_comp 𝒜 ℬ 𝒞 φ ψ hd hg,
    ← homOfLE_mapHom 𝒜 ℬ φ hd hg]
  simp only [e, V, ← Category.assoc]
  rw [homOfLE_mapDomainCompIso_inv_morphismRestrict 𝒜 ℬ 𝒞 φ ψ hd hg]

end DCAG.AlgebraicGeometry.ProjTwistChain

end
