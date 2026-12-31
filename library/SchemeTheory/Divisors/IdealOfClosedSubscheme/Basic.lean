/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/IdealOfClosedSubscheme/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.Functoriality
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections
public import SchemeTheory.Divisors.ProjIdealOfClosedSubscheme

/-!
# The homogeneous ideal of a closed subscheme of `Proj`

## Main results

* `DCAG.AlgebraicGeometry.IdealOfClosedSubscheme.idealOfClosedSubscheme_isHomogeneous`: it is
  homogeneous.

## References

* [Stacks Project, Tag 0BXK](https://stacks.math.columbia.edu/tag/0BXK)
* [Stacks Project, Tag 01M7](https://stacks.math.columbia.edu/tag/01M7)
* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite DirectSum
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjStalkGlobalSections
open DCAG.AlgebraicGeometry.ProjSheafFunctoriality
open DCAG.AlgebraicGeometry.ProjTwistSections
open DCAG.GradedLocalization

namespace DCAG.AlgebraicGeometry.IdealOfClosedSubscheme

universe u w

attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-! ### Naturality of the pullback on global sections -/

/-- The two naturality squares that make up `pullbackGlobalSections` paste: that of the unit of the
adjunction of pullback and pushforward, and that of the restriction along `f ⁻¹ᵁ ⊤ = ⊤`. -/
private theorem pullbackGlobalSections_paste {X Y : Scheme.{u}} (f : X ⟶ Y)
    {F G : Y.Modules} (φ : F ⟶ G) {A : X.Opens}
    (uF : Γ(F, ⊤) ⟶ Γ((Scheme.Modules.pullback f).obj F, A))
    (uG : Γ(G, ⊤) ⟶ Γ((Scheme.Modules.pullback f).obj G, A))
    (rF : Γ((Scheme.Modules.pullback f).obj F, A) ⟶ Γ((Scheme.Modules.pullback f).obj F, ⊤))
    (rG : Γ((Scheme.Modules.pullback f).obj G, A) ⟶ Γ((Scheme.Modules.pullback f).obj G, ⊤))
    (hA : uF ≫ ((Scheme.Modules.pullback f).map φ).app A = φ.app ⊤ ≫ uG)
    (hB : rF ≫ ((Scheme.Modules.pullback f).map φ).app ⊤ =
      ((Scheme.Modules.pullback f).map φ).app A ≫ rG) :
    (uF ≫ rF) ≫ ((Scheme.Modules.pullback f).map φ).app ⊤ = φ.app ⊤ ≫ (uG ≫ rG) := by
  rw [Category.assoc, hB, ← Category.assoc, hA, Category.assoc]

/-- Pulling back global sections is natural in the module, as a square of maps on sections. -/
theorem pullbackGlobalSections_naturality_app {X Y : Scheme.{u}} (f : X ⟶ Y)
    {F G : Y.Modules} (φ : F ⟶ G) :
    pullbackGlobalSections f F ≫ ((Scheme.Modules.pullback f).map φ).app ⊤ =
      φ.app ⊤ ≫ pullbackGlobalSections f G :=
  pullbackGlobalSections_paste f φ _ _ _ _
    (congrArg (fun q ↦ Scheme.Modules.Hom.app q (⊤ : Y.Opens))
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit_naturality φ))
    ((((Scheme.Modules.pullback f).map φ).mapPresheaf).naturality _)

/-- Pulling back global sections commutes with a morphism of modules on the target. -/
theorem pullbackGlobalSections_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    {F G : Y.Modules} (φ : F ⟶ G) (s : Γ(F, ⊤)) :
    pullbackGlobalSections f G (φ.app ⊤ s) =
      ((Scheme.Modules.pullback f).map φ).app ⊤ (pullbackGlobalSections f F s) :=
  (ConcreteCategory.comp_apply (φ.app ⊤) (pullbackGlobalSections f G) s).symm.trans
    ((ConcreteCategory.congr_hom (pullbackGlobalSections_naturality_app f φ) s).symm.trans
      (ConcreteCategory.comp_apply (pullbackGlobalSections f F)
        (((Scheme.Modules.pullback f).map φ).app ⊤) s))

/-! ### The ideal of a closed subscheme -/

/-- The ideal of a closed subscheme is homogeneous. -/
@[stacks 0BXK "ideal_of_a_closed_subscheme", stacks 03GL "the ideal is graded"]
theorem idealOfClosedSubscheme_isHomogeneous {Z : Scheme.{u}} (i : Z ⟶ Proj 𝒮)
    [IsClosedImmersion i] :
    (ProjectiveSpectrum.Proj.idealOfClosedSubscheme 𝒮 i).IsHomogeneous 𝒮 := by
  rw [ProjectiveSpectrum.Proj.idealOfClosedSubscheme]
  refine Ideal.homogeneous_span 𝒮 _ ?_
  rintro a ⟨n, b, rfl, -⟩
  exact ⟨n, b.2⟩

end DCAG.AlgebraicGeometry.IdealOfClosedSubscheme

end
