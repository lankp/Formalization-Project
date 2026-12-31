/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/InvertibleCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Stacks.PresheafRepresentability
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FiniteLocallyFreeCoherent
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothSourceLocalityTransfer
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineRefinement
public import AlgebraicSpaceTheory.SimplicialSpaces.Sites.FlatIsomorphism
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Preliminaries.Categories.FiberedCategory.CategoryOfElements
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.Categories.FiberedInGroupoids.Split
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedTopoi
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposLowerShriekUnit
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp
public import Preliminaries.ModulesOnSites.Stacks.CoherentLocallyNoetherian
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.Presheaf.Functoriality.StructuredArrowCompletion
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeFiniteFree
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandNoSliceSheafify

/-!
# Invertible modules are of finite presentation

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w t

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- A direct summand of a finite free sheaf of modules has a finite global presentation. -/
theorem hasFiniteGlobalPresentation_of_isSplitMono_cofan {n : ℕ} {M N : SheafOfModules.{w} R}
    (ι : ∀ _ : Fin n, SheafOfModules.unit R ⟶ N) (hN : IsColimit (Cofan.mk N ι))
    (s : M ⟶ N) (r : N ⟶ M) (hsr : s ≫ r = 𝟙 M) :
    M.HasFiniteGlobalPresentation := by
  let L : SheafOfModules.{w} R ⥤ SheafOfModules.{max u v w} R :=
    SheafOfModules.uliftForPresentationFunctor.{u, v, w, w, max u v w} (R := R)
  have hpb : PreservesBiproduct (fun _ : Fin n ↦ SheafOfModules.unit R) L :=
    preservesBiproduct_of_preservesProduct L
  have hpc : PreservesColimit
      (Discrete.functor (fun _ : Fin n ↦ SheafOfModules.unit R)) L :=
    preservesCoproduct_of_preservesBiproduct L
  have hcol : IsColimit (Cofan.mk (L.obj N) (fun i ↦ L.map (ι i))) :=
    Cofan.isColimitMapCoconeEquiv _ _ (Cofan.mk N ι) (isColimitOfPreserves _ hN)
  have h : Retract (L.obj M) (L.obj N) :=
    ⟨L.map s, L.map r, by rw [← L.map_comp, hsr, L.map_id]⟩
  have hzero : (𝟙 (L.obj N) - h.r ≫ h.i) ≫ h.r = 0 := by simp [h.retract]
  exact ⟨n, n, L.obj N, L.obj N, fun i ↦ L.map (ι i), fun i ↦ L.map (ι i), ⟨hcol⟩, ⟨hcol⟩,
    𝟙 (L.obj N) - h.r ≫ h.i, h.r, hzero, ⟨h.isColimitCokernelCofork⟩⟩

/-- A direct summand of a finite power of the structure sheaf has a finite global presentation. -/
theorem hasFiniteGlobalPresentation_of_isSplitMono_pi
    [HasFiniteProducts (SheafOfModules.{w} R)] {M : SheafOfModules.{w} R} {n : ℕ}
    (s : M ⟶ ∏ᶜ (fun _ : Fin n ↦ SheafOfModules.unit R)) (hs : IsSplitMono s) :
    M.HasFiniteGlobalPresentation := by
  have hbp : HasFiniteBiproducts (SheafOfModules.{w} R) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  let e : (∏ᶜ fun _ : Fin n ↦ SheafOfModules.unit R) ≅
      (∐ fun _ : Fin n ↦ SheafOfModules.unit R) :=
    (biproduct.isoProduct _).symm ≪≫ biproduct.isoCoproduct _
  refine hasFiniteGlobalPresentation_of_isSplitMono_cofan
    (Sigma.ι (fun _ : Fin n ↦ SheafOfModules.unit R))
    (coproductIsCoproduct (fun _ : Fin n ↦ SheafOfModules.unit R))
    (s ≫ e.hom) (e.inv ≫ retraction s) ?_
  rw [Category.assoc, ← Category.assoc e.hom, e.hom_inv_id, Category.id_comp]
  exact IsSplitMono.id s

/-- A sheaf of modules that is locally a direct summand of a finite power of the structure sheaf is
of finite presentation. -/
theorem isFinitePresentationOnSite_of_cover_isSplitMono_pi
    [∀ V : C, HasFiniteProducts (SheafOfModules.{w} (R.over V))] (M : SheafOfModules.{w} R)
    (h : ∀ U : C, ∃ (I : Type (max u v)) (V : I → C) (f : ∀ i, V i ⟶ U),
      Sieve.ofArrows V f ∈ J U ∧
        ∀ i : I, ∃ n : ℕ,
          ∃ s : M.over (V i) ⟶ ∏ᶜ (fun _ : Fin n ↦ SheafOfModules.unit (R.over (V i))),
            IsSplitMono s) :
    M.IsFinitePresentationOnSite where
  locally_hasFiniteGlobalPresentation U := by
    obtain ⟨I, V, f, hcov, hsplit⟩ := h U
    refine ⟨I, V, f, hcov, fun i ↦ ?_⟩
    obtain ⟨n, s, hs⟩ := hsplit i
    exact hasFiniteGlobalPresentation_of_isSplitMono_pi s hs

end SheafOfModules

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {O : Cᵒᵖ ⥤ CommRingCat.{w}}

/-- An invertible sheaf of modules is of finite presentation. -/
theorem isFinitePresentationOnSite_of_isInvertible
    (hO : Presheaf.IsSheaf J (ringPresheaf O))
    (L : _root_.SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    (hL : IsInvertible O hO L) :
    L.IsFinitePresentationOnSite := by
  have := hL
  exact _root_.SheafOfModules.isFinitePresentationOnSite_of_cover_isSplitMono_pi L fun U ↦
    exists_cover_isDirectSummand_finiteFree hO L U

end DCAG.SheafOfModules
