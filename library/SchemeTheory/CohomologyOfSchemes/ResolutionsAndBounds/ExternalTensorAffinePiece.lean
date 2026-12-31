/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/ExternalTensorAffinePiece.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import SchemeTheory.CohomologyOfSchemes.Coherent.HomColimit.GlobalSections
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.IdealPowPullback

/-!
# Sections over a product of opens

Let `X` and `Y` be locally Noetherian schemes over `S` with the resolution property, `X ×_S Y`
Noetherian, and `F` a quasi-coherent module on `X ×_S Y`.  For opens `U ⊆ X` and `V ⊆ Y` let
`𝓙 = pr₁^* 𝓘 · pr₂^* 𝓘'` be the product of the ideals of their complements.  A section of `F` over
`U ×_S V` extends to a homomorphism `𝓙ⁿ ⟶ F`, and `𝓙ⁿ` is a quotient of `𝓔 ⊠ 𝓖` for finite locally
free modules `𝓔` and `𝓖`.

## Main results

* `exists_epi_externalTensorProduct_hom_app_eq_of_opens`: this statement.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0FZ0
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.AlgebraicGeometry.IdealPower
open DCAG.AlgebraicGeometry.IdealPowerColimit
open DCAG.AlgebraicGeometry.IdealPullback

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- The complement of the support of `𝓙` is `U ×_S V`. -/
theorem support_compl_externalProduct_complementIdeal {X Y S : Scheme.{u}} (f : X ⟶ S)
    (g : Y ⟶ S) (U : X.Opens) (V : Y.Opens) :
    ((externalProduct f g (complementIdeal U) (complementIdeal V)).support.compl :
        (pullback f g).Opens) =
      pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V :=
  support_externalProduct_compl f g (coe_support_complementIdeal U)
    (coe_support_complementIdeal V)

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry

variable {X Y S : Scheme.{u}}

/-- Every section `s` of `F` over the complement of the support of `𝓙 = pr₁^* 𝓘 · pr₂^* 𝓘'` is
`ψ(1)` for a homomorphism `ψ : 𝓙ⁿ ⟶ F`, where `𝓙ⁿ` is a quotient of `𝓔 ⊠ 𝓖` for finite locally free
modules `𝓔` and `𝓖`. -/
theorem exists_epi_externalTensorProduct_hom_app_oneSection (f : X ⟶ S) (g : Y ⟶ S)
    [IsLocallyNoetherian X] [HasResolutionProperty X]
    [IsLocallyNoetherian Y] [HasResolutionProperty Y] [IsNoetherian (pullback f g)]
    (I : X.IdealSheafData) (I' : Y.IdealSheafData) (F : (pullback f g).Modules)
    [F.IsQuasicoherent]
    (s : Γ(F, ((Scheme.IdealSheafData.externalProduct f g I I').support.compl :
      (pullback f g).Opens))) :
    ∃ (n : ℕ) (E : X.Modules) (G : Y.Modules)
      (_ : SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) E)
      (_ : SheafOfModules.IsFiniteLocallyFree (R := Y.ringCatSheaf) G)
      (ε : externalTensorProduct f g E G ⟶
        idealPow (Scheme.IdealSheafData.externalProduct f g I I') n) (_ : Epi ε)
      (ψ : idealPow (Scheme.IdealSheafData.externalProduct f g I I') n ⟶ F),
      ψ.app _ (oneSection (Scheme.IdealSheafData.externalProduct f g I I') n) = s := by
  obtain ⟨n, ψ, hψ⟩ := exists_hom_idealPow_app_oneSection_eq_of_isQuasicoherent
    (Scheme.IdealSheafData.externalProduct f g I I') F s
  obtain ⟨E, hE, e, he⟩ := exists_isFiniteLocallyFree_epi_idealPow I n
  obtain ⟨G, hG, e', he'⟩ := exists_isFiniteLocallyFree_epi_idealPow I' n
  have := he
  have := he'
  have hmap : Epi (externalTensorProductMap f g e e') := externalTensorProductMap_epi f g e e'
  refine ⟨n, E, G, hE, hG,
    externalTensorProductMap f g e e' ≫ externalTensorIdealPowMul f g I I' n, ?_, ψ, hψ⟩
  exact @epi_comp _ _ _ _ _ _ hmap _ (epi_externalTensorIdealPowMul f g I I' n)

/-- The same statement for a section over an open that is equal to the complement of the support of
`𝓙`. -/
theorem exists_epi_externalTensorProduct_hom_app_eq (f : X ⟶ S) (g : Y ⟶ S)
    [IsLocallyNoetherian X] [HasResolutionProperty X]
    [IsLocallyNoetherian Y] [HasResolutionProperty Y] [IsNoetherian (pullback f g)]
    (I : X.IdealSheafData) (I' : Y.IdealSheafData) (F : (pullback f g).Modules)
    [F.IsQuasicoherent] {W : (pullback f g).Opens}
    (hW : ((Scheme.IdealSheafData.externalProduct f g I I').support.compl :
      (pullback f g).Opens) = W) (s : Γ(F, W)) :
    ∃ (n : ℕ) (E : X.Modules) (G : Y.Modules)
      (_ : SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) E)
      (_ : SheafOfModules.IsFiniteLocallyFree (R := Y.ringCatSheaf) G)
      (ε : externalTensorProduct f g E G ⟶
        idealPow (Scheme.IdealSheafData.externalProduct f g I I') n) (_ : Epi ε)
      (ψ : idealPow (Scheme.IdealSheafData.externalProduct f g I I') n ⟶ F)
      (w : Γ(idealPow (Scheme.IdealSheafData.externalProduct f g I I') n, W)),
      ψ.app W w = s := by
  subst hW
  obtain ⟨n, E, G, hE, hG, ε, hε, ψ, hψ⟩ :=
    exists_epi_externalTensorProduct_hom_app_oneSection f g I I' F s
  exact ⟨n, E, G, hE, hG, ε, hε, ψ, oneSection _ n, hψ⟩

/-- Every section of `F` over `U ×_S V` is the image of a section of `𝓙ⁿ` under a homomorphism
`𝓙ⁿ ⟶ F`, where `𝓙ⁿ` is a quotient of `𝓔 ⊠ 𝓖` for finite locally free modules `𝓔` and `𝓖`. -/
theorem exists_epi_externalTensorProduct_hom_app_eq_of_opens (f : X ⟶ S) (g : Y ⟶ S)
    [IsLocallyNoetherian X] [HasResolutionProperty X]
    [IsLocallyNoetherian Y] [HasResolutionProperty Y] [IsNoetherian (pullback f g)]
    (U : X.Opens) (V : Y.Opens) (F : (pullback f g).Modules) [F.IsQuasicoherent]
    (s : Γ(F, pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V)) :
    ∃ (n : ℕ) (E : X.Modules) (G : Y.Modules)
      (_ : SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) E)
      (_ : SheafOfModules.IsFiniteLocallyFree (R := Y.ringCatSheaf) G)
      (ε : externalTensorProduct f g E G ⟶
        idealPow (Scheme.IdealSheafData.externalProduct f g
          (Scheme.IdealSheafData.complementIdeal U)
          (Scheme.IdealSheafData.complementIdeal V)) n) (_ : Epi ε)
      (ψ : idealPow (Scheme.IdealSheafData.externalProduct f g
        (Scheme.IdealSheafData.complementIdeal U)
        (Scheme.IdealSheafData.complementIdeal V)) n ⟶ F)
      (w : Γ(idealPow (Scheme.IdealSheafData.externalProduct f g
        (Scheme.IdealSheafData.complementIdeal U)
        (Scheme.IdealSheafData.complementIdeal V)) n,
        pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V)),
      ψ.app (pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V) w = s :=
  exists_epi_externalTensorProduct_hom_app_eq f g _ _ F
    (Scheme.IdealSheafData.support_compl_externalProduct_complementIdeal f g U V) s

end AlgebraicGeometry

end
