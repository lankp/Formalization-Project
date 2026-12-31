/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjTriplePullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.Categories.Monoidal.TensorPow
public import SchemeTheory.ConstructionsOfSchemes.Constructions.MorphismToProjUniversal
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartPullbackCotensorator

/-!
# The pullback of a triple along a morphism of schemes

Let `A = ⨁_{n ≥ 0} 𝒜 n` be a graded ring and let `(d, L, ψ)` be a triple over a scheme `Y`: an
integer `d ≥ 1`, an invertible `𝒪_Y`-module `L` and a graded ring map `ψ : A^{(d)} ⟶ Γ_*(Y, L)`
whose values in degree `d` generate `L`. Its pullback along `h : Y' ⟶ Y` is `(d, h^*L, h^* ∘ ψ)`.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjTriplePullback.pullSectionHom`: Pulling a global section of `L ^⊗ n`
  back along `h`, as an additive map.
* `DCAG.AlgebraicGeometry.ProjTriplePullback.pullbackSections`: The pullback `h^* ∘ ψ` of the graded
  map of a triple along a morphism of schemes `h : Y' ⟶ Y`, a graded map `A^{(d)} ⟶ Γ_*(Y', h^*L)`:
  in degree `n` it is the degree-`n` component of `ψ` followed by the pullback of a global section
  of `L ^⊗ n`.

## Main results

* `DCAG.AlgebraicGeometry.ProjTriplePullback.nonvanishingOpen_psiSection_pullbackSections`: The
  nonvanishing open of a degree-`d` value of the pulled-back map is the inverse image of the
  nonvanishing open of the corresponding value of `ψ`.
* `DCAG.AlgebraicGeometry.ProjTriplePullback.iSup_nonvanishingOpen_pullbackSections`: If the
  nonvanishing opens of the degree-`d` values of `ψ` cover `Y`, then those of `h^* ∘ ψ` cover `Y'`.

## References

* [Stacks Project, Tag 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Tag 01N9](https://stacks.math.columbia.edu/tag/01N9)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open CategoryTheory.MonoidalCategory (tensorPow)
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.MorphismToProjUniversal (psiSection nonvanishingOpen_psiSection)
open DCAG.AlgebraicGeometry.ProjChartFromRatios (VeroneseSections mulSections)
open DCAG.AlgebraicGeometry.ProjChartPullbackCotensorator (pullSection_mulSections)
open DCAG.AlgebraicGeometry.ProjChartRatioPullback (pullSection pullbackNatTensorPowIso
  nonvanishingOpen_pullSection top_le_preimage_top)
open DCAG.Ample (IsInvertibleModule)
open DCAG.NonvanishingOpen (nonvanishingOpen)

universe u w

namespace DCAG.AlgebraicGeometry.ProjTriplePullback

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-! ### Pulling a global section of a tensor power back, additively -/

section Sections

variable {Y Y' : Scheme.{u}} (L : Y.Modules) [IsInvertibleModule Y L] (h : Y' ⟶ Y)

/-- Pulling a global section of `L ^⊗ n` back along `h`, as an additive map. -/
def pullSectionHom (n : ℕ) :
    Γ(tensorPow L n, ⊤) →+ Γ(tensorPow ((Scheme.Modules.pullback h).obj L) n, ⊤) :=
  AddMonoidHom.mk' (pullSection h L n) fun x y ↦ by
    simp only [pullSection, map_add]

/-- `pullSectionHom` is `pullSection`. -/
@[simp] theorem pullSectionHom_apply (n : ℕ) (x : Γ(tensorPow L n, ⊤)) :
    pullSectionHom L h n x = pullSection h L n x := rfl

end Sections

/-! ### The pullback of the graded map -/

section Pullback

variable {Y Y' : Scheme.{u}} {d : ℕ} {L : Y.Modules} [IsInvertibleModule Y L]

/-- The pullback `h^* ∘ ψ` of the graded map of a triple along a morphism of schemes
`h : Y' ⟶ Y`, a graded map `A^{(d)} ⟶ Γ_*(Y', h^*L)`: in degree `n` it is the degree-`n`
component of `ψ` followed by the pullback of a global section of `L ^⊗ n`. -/
def pullbackSections (ψ : VeroneseSections 𝒜 d L) (h : Y' ⟶ Y) :
    VeroneseSections 𝒜 d ((Scheme.Modules.pullback h).obj L) where
  toFun n := (pullSectionHom L h n).comp (ψ.toFun n)
  map_mul n m a b ab hab := by
    change pullSection h L (n + m) (ψ.toFun (n + m) ab)
      = mulSections ((Scheme.Modules.pullback h).obj L)
          (pullSection h L n (ψ.toFun n a)) (pullSection h L m (ψ.toFun m b))
    rw [ψ.map_mul n m a b ab hab, pullSection_mulSections]

/-- The degree-`n` component of `pullbackSections 𝒜 ψ h` is that of `ψ` followed by
`pullSection`. -/
@[simp] theorem pullbackSections_toFun (ψ : VeroneseSections 𝒜 d L) (h : Y' ⟶ Y) (n : ℕ)
    (a : 𝒜 (n * d)) :
    (pullbackSections 𝒜 ψ h).toFun n a = pullSection h L n (ψ.toFun n a) := rfl

/-- The powers of the trivializing section of the pulled-back map are the pullbacks of those of
`ψ`. -/
theorem pullbackSections_pow (ψ : VeroneseSections 𝒜 d L) (h : Y' ⟶ Y) {f : A}
    (hf : f ∈ 𝒜 d) (n : ℕ) :
    (pullbackSections 𝒜 ψ h).pow hf n = pullSection h L n (ψ.pow hf n) := rfl

/-- The nonvanishing open of a degree-`d` value of the pulled-back map is the inverse image of the
nonvanishing open of the corresponding value of `ψ`. -/
theorem nonvanishingOpen_psiSection_pullbackSections (ψ : VeroneseSections 𝒜 d L) (h : Y' ⟶ Y)
    (f : 𝒜 d) :
    nonvanishingOpen Y' ((Scheme.Modules.pullback h).obj L)
        (psiSection 𝒜 (pullbackSections 𝒜 ψ h) f)
      = h ⁻¹ᵁ nonvanishingOpen Y L (psiSection 𝒜 ψ f) := by
  rw [nonvanishingOpen_psiSection 𝒜 (pullbackSections 𝒜 ψ h) f, nonvanishingOpen_psiSection 𝒜 ψ f,
    pullbackSections_pow 𝒜 ψ h f.2 1, nonvanishingOpen_pullSection h L 1 (ψ.pow f.2 1)]

/-- If the nonvanishing opens of the degree-`d` values of `ψ` cover `Y`, then those of
`h^* ∘ ψ` cover `Y'`. -/
theorem iSup_nonvanishingOpen_pullbackSections (ψ : VeroneseSections 𝒜 d L) (h : Y' ⟶ Y)
    (hgen : ⨆ f : 𝒜 d, nonvanishingOpen Y L (psiSection 𝒜 ψ f) = ⊤) :
    (⨆ f : 𝒜 d, nonvanishingOpen Y' ((Scheme.Modules.pullback h).obj L)
      (psiSection 𝒜 (pullbackSections 𝒜 ψ h) f)) = ⊤ := by
  calc (⨆ f : 𝒜 d, nonvanishingOpen Y' ((Scheme.Modules.pullback h).obj L)
        (psiSection 𝒜 (pullbackSections 𝒜 ψ h) f))
      = ⨆ f : 𝒜 d, h ⁻¹ᵁ nonvanishingOpen Y L (psiSection 𝒜 ψ f) :=
        iSup_congr fun f ↦ nonvanishingOpen_psiSection_pullbackSections 𝒜 ψ h f
    _ = h ⁻¹ᵁ ⨆ f : 𝒜 d, nonvanishingOpen Y L (psiSection 𝒜 ψ f) :=
        (Scheme.Hom.preimage_iSup h _).symm
    _ = ⊤ := by rw [hgen, Scheme.Hom.preimage_top]

end Pullback

end DCAG.AlgebraicGeometry.ProjTriplePullback
