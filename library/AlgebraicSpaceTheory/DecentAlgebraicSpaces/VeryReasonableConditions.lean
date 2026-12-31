/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/VeryReasonableConditions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.EtaleLocal.FromLocalAtSource
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ZariskiCover
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FinitenessConditions
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms

/-!
# Very reasonable algebraic spaces are defined Zariski locally

An algebraic space `X` is very reasonable if it has a jointly surjective family of étale morphisms
`U_i ⟶ X` from schemes such that both projections `U_i ×_X U_i ⟶ U_i` are quasi-compact. A space
with a Zariski cover by very reasonable open subspaces is very reasonable.

## Main results

* `AlgebraicGeometry.Space.isVeryReasonableSpace_of_isZariskiCover`: being very reasonable is
  Zariski local
* `AlgebraicGeometry.Space.isQuasiCompact_pullback_comp_mono_iff`: the projections of `U ×_F U` and
  of `U ×_G U` agree for a monomorphism `F ⟶ G`

## References

* [Stacks Project, Tag 03JX](https://stacks.math.columbia.edu/tag/03JX)
* [Stacks Project, Tag 03KE](https://stacks.math.columbia.edu/tag/03KE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Quasi-compactness of a morphism is invariant under an isomorphism of its source. -/
theorem isQuasiCompact_of_domainIso {A A' T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : A ⟶ T} {g : A' ⟶ T} (e : A ≅ A') (he : e.hom ≫ g = f)
    (hf : IsQuasiCompact B S hS f) :
    IsQuasiCompact B S hS g :=
  isQuasiCompact_of_isPullback B S hS
    (IsPullback.of_horiz_isIso (fst := e.inv) (g := 𝟙 T)
      ⟨by rw [Category.comp_id, ← he, Iso.inv_hom_id_assoc]⟩) hf

/-- Let `g : U ⟶ F` be a morphism of presheaves and `i : F ⟶ G` a monomorphism. The two projections
of `U ×_G U` are quasi-compact if and only if the two projections of `U ×_F U` are. -/
theorem isQuasiCompact_pullback_comp_mono_iff {U F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (g : U ⟶ F)
    (i : F ⟶ G)
    [Mono i] :
    IsQuasiCompact B S hS (pullback.fst (g ≫ i) (g ≫ i)) ∧
        IsQuasiCompact B S hS (pullback.snd (g ≫ i) (g ≫ i)) ↔
      IsQuasiCompact B S hS (pullback.fst g g) ∧ IsQuasiCompact B S hS (pullback.snd g g) := by
  have h := IsPullback.of_isLimit (pullbackIsPullbackOfCompMono g g i)
  exact and_congr
    ⟨isQuasiCompact_of_domainIso B S hS h.isoPullback.symm h.isoPullback_inv_fst,
      isQuasiCompact_of_domainIso B S hS h.isoPullback h.isoPullback_hom_fst⟩
    ⟨isQuasiCompact_of_domainIso B S hS h.isoPullback.symm h.isoPullback_inv_snd,
      isQuasiCompact_of_domainIso B S hS h.isoPullback h.isoPullback_hom_snd⟩

/-- A presheaf with a Zariski cover by very reasonable open subspaces is very reasonable: the case
`(ε)` of [Stacks, Tag 03KE]. -/
@[stacks 03KE "the case (epsilon)"]
theorem isVeryReasonableSpace_of_isZariskiCover
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (I : Type u) (Xᵢ : I → Subfunctor X)
    (hcover : IsZariskiCover B S hS I Xᵢ)
    (hε : ∀ i : I, IsVeryReasonableSpace B S hS (Xᵢ i).toFunctor) :
    IsVeryReasonableSpace B S hS X := by
  choose A U φ hsurj hφ using hε
  exact ⟨Σ i, A i, fun k ↦ U k.1 k.2, fun k ↦ φ k.1 k.2 ≫ (Xᵢ k.1).ι,
    Presheaf.isLocallySurjective_sigmaDesc_comp _ _ _ hcover.2 hsurj, fun k ↦
      ⟨isEtale_comp B S hS (hφ k.1 k.2).1 (isEtale_of_isOpenImmersion B S hS (hcover.1 k.1).2),
        (isQuasiCompact_pullback_comp_mono_iff B S hS _ _).2 (hφ k.1 k.2).2⟩⟩

end AlgebraicGeometry.Space

end
