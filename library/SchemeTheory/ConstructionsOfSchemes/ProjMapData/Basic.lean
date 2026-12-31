/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjMapData/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjTwistChain.MY

/-!
# The morphism of projective spectra on standard opens, and its uniqueness

Let `ψ : 𝒜 →+*ᵍ ℬ` be a homomorphism of nonnegatively graded rings and `U(ψ) ⟶ Proj 𝒜` the induced
morphism. On each standard open `D₊(ψ f)` it is given by the map `𝒜_{(f)} → ℬ_{(ψ f)}`, and it is
the only morphism with this property and with the inverse images `D₊(ψ f)` of the `D₊(f)` ([Stacks,
Tag 01MY (2)]).

## Main results

* `DCAG.AlgebraicGeometry.ProjTwistChain.awayToSection_appLE_iff`: A morphism `p : U(ψ) ⟶ Proj 𝒜` is
  on `D₊(ψ f)` the morphism `mapAwayHom` given by `𝒜_{(f)} → ℬ_{(ψ f)}` if and only if it induces
  this map on the sections of fractions.
* `DCAG.AlgebraicGeometry.ProjTwistChain.awayToSection_comp_appLE_mapHom`: On the standard open
  `D₊(ψ f)` of the domain of definition, the morphism induced by `ψ` is the one induced by the map
  `𝒜_{(f)} → ℬ_{(ψ f)}` of degree-zero homogeneous localizations.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry HomogeneousLocalization TopologicalSpace CategoryTheory
open DCAG.AlgebraicGeometry.ProjShared

namespace DCAG.AlgebraicGeometry.ProjTwistChain

universe u w w'

variable {A B : Type u} {σ : Type w} {τ : Type w'}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
/-- The standard open `D₊(ψ f)`, as an open of the domain of definition `U(ψ)`, is affine. -/
theorem isAffineOpen_preimage_basicOpen (ψ : 𝒜 →+*ᵍ ℬ) {d : ℕ} (hd : 0 < d) {f : A}
    (hf : f ∈ 𝒜 d) :
    IsAffineOpen ((mapDomain 𝒜 ℬ ψ).ι ⁻¹ᵁ Proj.basicOpen ℬ (ψ f)) :=
  (Proj.isAffineOpen_basicOpen ℬ (ψ f) (mem_of_mem 𝒜 ℬ ψ hf) hd).preimage_of_isOpenImmersion
    _ (by rw [Scheme.Opens.opensRange_ι]; exact basicOpen_le_mapDomain 𝒜 ℬ ψ hd hf)

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
/-- The inclusion of `D₊(ψ f)` into `U(ψ)` restricted from the inclusion of `U(ψ)` into
`Proj ℬ`, followed by the comparison with `D₊(ψ f)` itself, is the inclusion of
`U(ψ).ι ⁻¹ᵁ D₊(ψ f)`. -/
theorem resLE_ι_comp_homOfLE (ψ : 𝒜 →+*ᵍ ℬ) {d : ℕ} (hd : 0 < d) {f : A}
    (hf : f ∈ 𝒜 d) :
    Scheme.Hom.resLE (mapDomain 𝒜 ℬ ψ).ι (Proj.basicOpen ℬ (ψ f))
        ((mapDomain 𝒜 ℬ ψ).ι ⁻¹ᵁ Proj.basicOpen ℬ (ψ f)) le_rfl ≫
      (AlgebraicGeometry.Proj ℬ).homOfLE (basicOpen_le_mapDomain 𝒜 ℬ ψ hd hf) =
      ((mapDomain 𝒜 ℬ ψ).ι ⁻¹ᵁ Proj.basicOpen ℬ (ψ f)).ι := by
  rw [← cancel_mono (mapDomain 𝒜 ℬ ψ).ι, Category.assoc, Scheme.homOfLE_ι,
    Scheme.Hom.resLE_comp_ι]

/-- Composing the comparison `Proj 𝒜 |_{D₊(f)} ⟶ Spec 𝒜_{(f)}` with the open immersion
`Spec 𝒜_{(f)} ⟶ Proj 𝒜` gives the inclusion of `D₊(f)`. -/
theorem basicOpenToSpec_comp_awayι {d : ℕ} (hd : 0 < d) {f : A} (hf : f ∈ 𝒜 d) :
    Proj.basicOpenToSpec 𝒜 f ≫ Proj.awayι 𝒜 f hf hd = (Proj.basicOpen 𝒜 f).ι := by
  rw [← Proj.basicOpenIsoSpec_hom 𝒜 f hf hd, Proj.awayι, Iso.hom_inv_id_assoc]

/-- A morphism `p : U(ψ) ⟶ Proj 𝒜` is on `D₊(ψ f)` the morphism `mapAwayHom` given by `𝒜_{(f)} →
ℬ_{(ψ f)}` if and only if it induces this map on the sections of fractions. -/
theorem awayToSection_appLE_iff (ψ : 𝒜 →+*ᵍ ℬ) {d : ℕ} (hd : 0 < d) {f : A}
    (hf : f ∈ 𝒜 d) (p : (mapDomain 𝒜 ℬ ψ).toScheme ⟶ AlgebraicGeometry.Proj 𝒜)
    (e : (mapDomain 𝒜 ℬ ψ).ι ⁻¹ᵁ Proj.basicOpen ℬ (ψ f) ≤ p ⁻¹ᵁ Proj.basicOpen 𝒜 f) :
    (Proj.awayToSection 𝒜 f ≫ Scheme.Hom.appLE p (Proj.basicOpen 𝒜 f)
        ((mapDomain 𝒜 ℬ ψ).ι ⁻¹ᵁ Proj.basicOpen ℬ (ψ f)) e =
      CommRingCat.ofHom (Away.map ψ f) ≫ Proj.awayToSection ℬ (ψ f) ≫
        Scheme.Hom.appLE (mapDomain 𝒜 ℬ ψ).ι (Proj.basicOpen ℬ (ψ f))
          ((mapDomain 𝒜 ℬ ψ).ι ⁻¹ᵁ Proj.basicOpen ℬ (ψ f)) le_rfl) ↔
    ((mapDomain 𝒜 ℬ ψ).ι ⁻¹ᵁ Proj.basicOpen ℬ (ψ f)).ι ≫ p =
      Scheme.Hom.resLE (mapDomain 𝒜 ℬ ψ).ι (Proj.basicOpen ℬ (ψ f))
        ((mapDomain 𝒜 ℬ ψ).ι ⁻¹ᵁ Proj.basicOpen ℬ (ψ f)) le_rfl ≫
          mapAwayHom 𝒜 ℬ ψ hd hf := by
  rw [← Spec.map_inj, ← cancel_epi
    (isAffineOpen_preimage_basicOpen 𝒜 ℬ ψ hd hf).isoSpec.hom, IsAffineOpen.isoSpec_hom]
  simp only [Spec.map_comp, Category.assoc, Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc]
  rw [show (Proj.basicOpen 𝒜 f).toSpecΓ ≫ Spec.map (Proj.awayToSection 𝒜 f) =
      Proj.basicOpenToSpec 𝒜 f from rfl,
    ← Category.assoc (Proj.basicOpen ℬ (ψ f)).toSpecΓ,
    show (Proj.basicOpen ℬ (ψ f)).toSpecΓ ≫ Spec.map (Proj.awayToSection ℬ (ψ f)) =
      Proj.basicOpenToSpec ℬ (ψ f) from rfl,
    ← cancel_mono (Proj.awayι 𝒜 f hf hd)]
  simp only [Category.assoc, basicOpenToSpec_comp_awayι 𝒜 hd hf,
    show Proj.basicOpenToSpec ℬ (ψ f) ≫ Spec.map (CommRingCat.ofHom (Away.map ψ f)) ≫
      Proj.awayι 𝒜 f hf hd = mapAwayHom 𝒜 ℬ ψ hd hf from rfl]
  rw [Scheme.Hom.resLE_comp_ι]

/-- On the standard open `D₊(ψ f)` of the domain of definition, the morphism
induced by `ψ` is the one induced by the map `𝒜_{(f)} → ℬ_{(ψ f)}` of degree-zero homogeneous
localizations. -/
@[stacks 01MY "part (2), localization map on standard opens"]
theorem awayToSection_comp_appLE_mapHom (ψ : 𝒜 →+*ᵍ ℬ) (f : A) (d : ℕ) (hf : f ∈ 𝒜 d)
    (hd : 0 < d) :
    Proj.awayToSection 𝒜 f ≫
      Scheme.Hom.appLE (mapHom 𝒜 ℬ ψ) (Proj.basicOpen 𝒜 f)
        ((mapDomain 𝒜 ℬ ψ).ι ⁻¹ᵁ Proj.basicOpen ℬ (ψ f))
        (by rw [mapHom_preimage_basicOpen 𝒜 ℬ ψ f d hf hd]) =
    CommRingCat.ofHom (Away.map ψ f) ≫
      Proj.awayToSection ℬ (ψ f) ≫
        Scheme.Hom.appLE (mapDomain 𝒜 ℬ ψ).ι (Proj.basicOpen ℬ (ψ f))
          ((mapDomain 𝒜 ℬ ψ).ι ⁻¹ᵁ Proj.basicOpen ℬ (ψ f)) le_rfl :=
  (awayToSection_appLE_iff 𝒜 ℬ ψ hd hf _ _).mpr (by
    rw [← resLE_ι_comp_homOfLE 𝒜 ℬ ψ hd hf, Category.assoc, homOfLE_mapHom])

end DCAG.AlgebraicGeometry.ProjTwistChain
