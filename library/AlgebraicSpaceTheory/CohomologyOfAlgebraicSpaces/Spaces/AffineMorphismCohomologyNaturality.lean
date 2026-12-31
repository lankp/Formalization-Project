/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineMorphismCohomologyCollapseUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# The cohomology along an affine morphism is natural

## References

* [Stacks Project, Tag 0D2U](https://stacks.math.columbia.edu/tag/0D2U)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.SiteModules

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- For an affine `f`, the isomorphism of the Leray spectral sequence of `f` is natural in the
quasi-coherent module. -/
theorem cohomologyCollapseIsoOfIsAffineHom_hom_naturality (f : X ⟶ Y)
    (hf : IsAffineHom B S hS f.hom) {F F' : Modules.{u, u} B S hS X.1 X.2} (e : F ⟶ F')
    (hF : F.IsQuasicoherentOnSite) (hF' : F'.IsQuasicoherentOnSite) (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    have := enoughInjectives_modules B S hS Y.1 Y.2
    ((modulePushforward B S hS f ⋙ globalSectionsFunctor.{u + 1, u, u, u}
          ((DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS Y.1 Y.2).O))).rightDerived i).map e ≫
        (cohomologyCollapseIsoOfIsAffineHom B S hS f hf F' hF' i).hom =
      (cohomologyCollapseIsoOfIsAffineHom B S hS f hf F hF i).hom ≫
        ((globalSectionsFunctor.{u + 1, u, u, u}
          ((DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS Y.1 Y.2).O))).rightDerived i).map
            ((modulePushforward B S hS f).map e) :=
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  have := enoughInjectives_modules B S hS Y.1 Y.2
  have := preservesFiniteLimits_globalSectionsFunctor_structureRingSheaf B S hS Y.1 Y.2
  DCAG.RightDerivedComp.objIsoOfAcyclicImage_hom_naturality _ _ e
    (fun n hn ↦ isZero_rightDerived_modulePushforward_of_isAffineHom_of_isQuasicoherentOnSite
      B S hS f hf F hF n hn)
    (fun n hn ↦ isZero_rightDerived_modulePushforward_of_isAffineHom_of_isQuasicoherentOnSite
      B S hS f hf F' hF' n hn)
    (acyclicPushforwardOfInjective B S hS f) i

private theorem comp_four_eq {C : Type*} [Category C] {P₀ P₁ P₂ P₃ P₄ Q₀ Q₁ Q₂ Q₃ Q₄ : C}
    {a : P₀ ⟶ Q₀} {b' : Q₀ ⟶ Q₁} {c' : Q₁ ⟶ Q₂} {d' : Q₂ ⟶ Q₃} {k' : Q₃ ⟶ Q₄}
    {b : P₀ ⟶ P₁} {x : P₁ ⟶ Q₁} {c : P₁ ⟶ P₂} {y : P₂ ⟶ Q₂} {d : P₂ ⟶ P₃} {z : P₃ ⟶ Q₃}
    {k : P₃ ⟶ P₄} {m : P₄ ⟶ Q₄}
    (h1 : a ≫ b' = b ≫ x) (h2 : x ≫ c' = c ≫ y) (h3 : y ≫ d' = d ≫ z)
    (h4 : z ≫ k' = k ≫ m) :
    a ≫ b' ≫ c' ≫ d' ≫ k' = b ≫ c ≫ d ≫ k ≫ m := by
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]

/-- For an affine `f : X ⟶ Y`, the isomorphism `Hⁱ(X, 𝓕) ≅ Hⁱ(Y, f_* 𝓕)` is natural in the
quasi-coherent module `𝓕`. -/
theorem cohomologyIsoOfIsAffineHom_hom_naturality (f : X ⟶ Y)
    (hf : IsAffineHom B S hS f.hom) {F F' : Modules.{u, u} B S hS X.1 X.2} (e : F ⟶ F')
    (hF : F.IsQuasicoherentOnSite) (hF' : F'.IsQuasicoherentOnSite) (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    have := hasInjectiveResolutions_modules B S hS Y.1 Y.2
    (forget₂ _ AddCommGrpCat.{u + 1}).map (((globalSectionsFunctor.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS X.1 X.2).O))).rightDerived i).map e) ≫
        (cohomologyIsoOfIsAffineHom B S hS f hf F' hF' i).hom =
      (cohomologyIsoOfIsAffineHom B S hS f hf F hF i).hom ≫
        (forget₂ _ AddCommGrpCat.{u + 1}).map (((globalSectionsFunctor.{u + 1, u, u, u}
          ((DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS Y.1 Y.2).O))).rightDerived i).map
            ((modulePushforward B S hS f).map e)) := by
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  have := hasInjectiveResolutions_modules B S hS Y.1 Y.2
  have := modulePushforward_additive B S hS f
  have h4 := congrArg (forget₂ _ AddCommGrpCat.{u + 1}).map
    (cohomologyCollapseIsoOfIsAffineHom_hom_naturality B S hS f hf e hF hF' i)
  simp only [Functor.map_comp] at h4
  have h1 := ((Functor.rightDerivedCompIso (globalSectionsFunctor.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)))
      (forget₂ _ AddCommGrpCat.{u + 1}) i).inv.naturality e)
  have h2 := ((Functor.rightDerivedIsoOfNatIso
    (globalSectionsModulePushforwardIso B S hS f).symm i).hom.naturality e)
  have h3 := ((Functor.rightDerivedCompIso (modulePushforward B S hS f ⋙
      globalSectionsFunctor.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)))
      (forget₂ _ AddCommGrpCat.{u + 1}) i).hom.naturality e)
  simp only [Functor.comp_map] at h1 h3
  simp only [cohomologyIsoOfIsAffineHom, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    Functor.mapIso_hom, Category.assoc]
  exact comp_four_eq h1 h2 h3 h4

end AlgebraicGeometry.Space

add_to_stacks 0D2U AlgebraicGeometry.Space.cohomologyIsoOfIsAffineHom
