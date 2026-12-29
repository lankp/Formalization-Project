/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjMapCard/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjMapData.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCompare.Twist

/-!
# Tag 01MY part (2), stated on the bundle rather than on the morphism alone

Tag 01MY is a statement about a triple: the open `U(ψ) ⊆ Proj ℬ` on which a graded ring
homomorphism `ψ : 𝒜 →+*ᵍ ℬ` induces a morphism, that morphism `r_ψ : U(ψ) ⟶ Proj 𝒜`, and the
degree-preserving maps `θ n` on the twists. Its clause (2) — the inverse image of a standard
open, the square of degree-zero homogeneous localizations over that standard open, and the
uniqueness of the morphism those two pin down — mentions only the morphism.

`DCAG.AlgebraicGeometry.ProjTwistChain.mapHom_preimage_basicOpen`,
`DCAG.AlgebraicGeometry.ProjTwistChain.awayToSection_comp_appLE_mapHom` and
`DCAG.AlgebraicGeometry.ProjTwistChain.eq_mapHom` prove those three assertions about
`DCAG.AlgebraicGeometry.ProjTwistChain.mapHom` directly, which is the seam the source itself
uses: its proof opens "Clearly condition (2) uniquely determines the morphism of schemes and
the open subset `U(ψ)`", and only then determines `θ`. That split was forced while the bundle
did not exist. It does exist now, as
`DCAG.AlgebraicGeometry.ProjTwistCompare.projMapData`, and its underlying morphism is
`mapHom` by `rfl`. So the three assertions can be stated the way the source states them, as
assertions about the `hom` field of the canonical bundle, and this file does that. Nothing is
reproved: each statement is the corresponding `mapHom` statement, accepted at the bundle's
type.

## Main results

* `DCAG.AlgebraicGeometry.ProjMapCard.projMapData_basicOpen`: the inverse image of a
  standard open under the bundle's morphism.
* `DCAG.AlgebraicGeometry.ProjMapCard.projMapData_awayToSection`: the square of degree-zero
  homogeneous localizations over a standard open, for the bundle's morphism.

## Implementation notes

The side conditions of the two `Scheme.Hom.appLE`s are proofs of an inequality of opens, and
so are irrelevant: the statement below writes the inequality's proof through
`projMapData_basicOpen` where the `mapHom` statement writes it through
`mapHom_preimage_basicOpen`, and the two terms are definitionally equal because the inequality
is a proposition.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.ProjTwistCompare

namespace DCAG.AlgebraicGeometry.ProjMapCard

universe u w w'

variable {A B : Type u} {σ : Type w} {τ : Type w'}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-- **Tag 01MY (2)**: the inverse image of a standard open of `Proj 𝒜` under the morphism of
the canonical bundle is the standard open of the image element. -/
public theorem projMapData_basicOpen (ψ : 𝒜 →+*ᵍ ℬ)
    (f : A) (d : ℕ) (hf : f ∈ 𝒜 d) (hd : 0 < d) :
    (projMapData 𝒜 ℬ ψ).hom ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 f =
      (mapDomain 𝒜 ℬ ψ).ι ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen ℬ (ψ f) :=
  mapHom_preimage_basicOpen 𝒜 ℬ ψ f d hf hd

/-- **Tag 01MY (2)**: on the standard open `D₊(ψ f)` of the domain of definition, the morphism
of the canonical bundle is the one induced by the map `𝒜_{(f)} → ℬ_{(ψ f)}` of degree-zero
homogeneous localizations. -/
public theorem projMapData_awayToSection (ψ : 𝒜 →+*ᵍ ℬ)
    (f : A) (d : ℕ) (hf : f ∈ 𝒜 d) (hd : 0 < d) :
    AlgebraicGeometry.Proj.awayToSection 𝒜 f ≫
      Scheme.Hom.appLE (projMapData 𝒜 ℬ ψ).hom
        (AlgebraicGeometry.Proj.basicOpen 𝒜 f)
        ((mapDomain 𝒜 ℬ ψ).ι ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen ℬ (ψ f))
        (by rw [projMapData_basicOpen 𝒜 ℬ ψ f d hf hd]) =
    CommRingCat.ofHom (HomogeneousLocalization.Away.map ψ f) ≫
      AlgebraicGeometry.Proj.awayToSection ℬ (ψ f) ≫
        Scheme.Hom.appLE (mapDomain 𝒜 ℬ ψ).ι
          (AlgebraicGeometry.Proj.basicOpen ℬ (ψ f))
          ((mapDomain 𝒜 ℬ ψ).ι ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen ℬ (ψ f))
          le_rfl :=
  awayToSection_comp_appLE_mapHom 𝒜 ℬ ψ f d hf hd

end DCAG.AlgebraicGeometry.ProjMapCard

end
