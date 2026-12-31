/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistBaseChange/Sections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCompare.Twist
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistEpi.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistBaseChange.Fibre

/-!
# Sections of the twists under localization at an element of degree zero

Let `ψ : 𝒜 →+*ᵍ ℬ` exhibit `B` as the localization of `A` at an element of degree zero, and let
`U(ψ) ⟶ Proj 𝒜` be the induced morphism. The comparison map on sections of the `n`-th twists is
injective over opens in its image, and it is surjective near every point of the image.

## Main definitions

* `FractionLift`: at every point of `U(ψ)`, a homogeneous fraction `b / s` of a twist over `ℬ` whose
  denominator does not vanish there is the image of a homogeneous fraction `β / c` of the same
  degree over `𝒜` whose denominator does not vanish there.

## Main results

* `exists_fractionSection_eq`: let fractions lift along `ψ` and let `U(ψ) ⟶ Proj 𝒜` be inducing.
  Near the image of every point of `U(ψ)`, a section of the `n`-th twist on `Proj ℬ` is the image of
  a section of the `n`-th twist on `Proj 𝒜`.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry HomogeneousIdeal HomogeneousLocalization TopologicalSpace CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.ProjTwistCompare DCAG.AlgebraicGeometry.ProjTwistEpi
open DCAG.AlgebraicGeometry.RelativeProj

namespace DCAG.AlgebraicGeometry.TwistBaseChange

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj
attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top

universe u w w'

variable {A B : Type u} {σ : Type w} {τ : Type w'}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-! ### Local surjectivity on sections -/

/-- At every point of `U(ψ)`, a homogeneous fraction `b / s` of a twist over `ℬ` whose denominator
does not vanish there is the image of a homogeneous fraction `β / c` of the same degree over `𝒜`
whose denominator does not vanish there. -/
def FractionLift (ψ : 𝒜 →+*ᵍ ℬ) : Prop :=
  ∀ (y : (mapDomain 𝒜 ℬ ψ).toScheme) (m : ℤ) (K : ℕ) (b s : B),
    b ∈ twistGrading (S := B) ℬ m (K : ℤ) → s ∈ ℬ K →
    s ∉ (ambientPoint 𝒜 ℬ ψ y).asHomogeneousIdeal →
    ∃ β c : A, β ∈ twistGrading (S := A) 𝒜 m (K : ℤ) ∧ c ∈ 𝒜 K ∧
      ψ c ∉ (ambientPoint 𝒜 ℬ ψ y).asHomogeneousIdeal ∧ s * ψ β = ψ c * b

/-- Let fractions lift along `ψ` and let `U(ψ) ⟶ Proj 𝒜` be inducing. Near the image of every point
of `U(ψ)`, a section of the `n`-th twist on `Proj ℬ` is the image of a section of the `n`-th twist
on `Proj 𝒜`. -/
theorem exists_fractionSection_eq (ψ : 𝒜 →+*ᵍ ℬ) (hlift : FractionLift 𝒜 ℬ ψ)
    (hind : Topology.IsInducing (mapHom 𝒜 ℬ ψ).base) (n : ℤ)
    (U : Opens (ProjectiveSpectrum.top 𝒜))
    (t : (twistingSheaf ℬ n).val.obj
      (.op ((mapDomain 𝒜 ℬ ψ).ι ''ᵁ (mapHom 𝒜 ℬ ψ ⁻¹ᵁ U))))
    (y : (mapDomain 𝒜 ℬ ψ).toScheme) (hyU : y ∈ mapHom 𝒜 ℬ ψ ⁻¹ᵁ U) :
    ∃ V : Opens (ProjectiveSpectrum.top 𝒜), V ≤ U ∧ (mapHom 𝒜 ℬ ψ).base y ∈ V ∧
      ∃ s : (twistingSheaf 𝒜 n).val.obj (.op V),
        ∀ (z : ↑((mapDomain 𝒜 ℬ ψ).ι ''ᵁ (mapHom 𝒜 ℬ ψ ⁻¹ᵁ V)))
          (hz : (z.1 : AlgebraicGeometry.Proj ℬ) ∈
            (mapDomain 𝒜 ℬ ψ).ι ''ᵁ (mapHom 𝒜 ℬ ψ ⁻¹ᵁ U)),
          twistFibreMap 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z)
              (s.1 ⟨basePoint 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z), liftPt_mem 𝒜 ℬ ψ z⟩) =
            t.1 ⟨(z.1 : AlgebraicGeometry.Proj ℬ), hz⟩ := by
  obtain ⟨V₀, hz₀V₀, i₀, k, b, s₀, hb, hs₀, hns₀, heq⟩ :=
    t.2 ⟨(y.1 : AlgebraicGeometry.Proj ℬ), mem_image_of_mem 𝒜 ℬ ψ y hyU⟩
  have hs₀y : s₀ ∉ (ambientPoint 𝒜 ℬ ψ y).asHomogeneousIdeal :=
    hns₀ ⟨(y.1 : AlgebraicGeometry.Proj ℬ), hz₀V₀⟩
  obtain ⟨β, c, hβ, hc, hψc, hfrac⟩ := hlift y n k b s₀ hb hs₀ hs₀y
  have hcnm : c ∉ ((mapHom 𝒜 ℬ ψ).base y).asHomogeneousIdeal :=
    notMem_base_of_notMem 𝒜 ℬ ψ hc y hψc
  obtain ⟨W₀, hW₀⟩ := exists_preimage_opens_of_isInducing (mapHom 𝒜 ℬ ψ) hind
    ((mapDomain 𝒜 ℬ ψ).ι ⁻¹ᵁ V₀)
  have hyW₀ : y ∈ mapHom 𝒜 ℬ ψ ⁻¹ᵁ W₀ := by rw [hW₀]; exact hz₀V₀
  have hnv : ∀ w : (W₀ ⊓ U ⊓ Proj.basicOpen 𝒜 c : Opens (ProjectiveSpectrum.top 𝒜)),
      c ∉ w.1.asHomogeneousIdeal := fun w ↦ (Proj.mem_basicOpen 𝒜 c w.1).mp w.2.2
  refine ⟨W₀ ⊓ U ⊓ Proj.basicOpen 𝒜 c, inf_le_left.trans inf_le_right,
    ⟨⟨hyW₀, hyU⟩, (Proj.mem_basicOpen 𝒜 c _).mpr hcnm⟩,
    fractionSection 𝒜 n hβ hc hnv, fun z hz ↦ ?_⟩
  have hzV₀ : (z.1 : AlgebraicGeometry.Proj ℬ) ∈ V₀ := by
    obtain ⟨wz, hwz, hwe⟩ := z.2
    have hw : wz ∈ (mapDomain 𝒜 ℬ ψ).ι ⁻¹ᵁ V₀ := by rw [← hW₀]; exact hwz.1.1
    exact hwe ▸ hw
  have hψcz : ψ c ∉ (ambientPoint 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z)).asHomogeneousIdeal :=
    notMem_of_notMem 𝒜 ℬ ψ hc (liftPt 𝒜 ℬ ψ z)
      (hnv ⟨basePoint 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z), liftPt_mem 𝒜 ℬ ψ z⟩)
  rw [fractionSection_val, twistFibreMap_mk 𝒜 ℬ ψ _ β c _ hψcz]
  refine Eq.trans ?_ (heq ⟨(z.1 : AlgebraicGeometry.Proj ℬ), hzV₀⟩).symm
  refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
  simp only [one_smul]
  change s₀ • ψ β = ψ c • b
  rw [smul_eq_mul, smul_eq_mul]
  exact hfrac

end DCAG.AlgebraicGeometry.TwistBaseChange

end
