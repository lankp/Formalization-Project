/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/Leray/GrothendieckSequenceAbuts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.Leray.FunctorialSpectralObject
public import Preliminaries.HomologicalAlgebra.AbutsTo
public import Preliminaries.HomologicalAlgebra.AbutsToTransport
public import Preliminaries.HomologicalAlgebra.Convergence
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Canonical
public import Preliminaries.HomologicalAlgebra.SpectralObjectConvergence
public import Preliminaries.HomologicalAlgebra.SpectralObjectFunctor

/-!
# Convergence of the spectral sequence of the truncations of an object

Let `G` be an additive functor whose source has enough injectives, and `K` in the bounded below
derived category. The spectral sequence given by the canonical truncations of `K` abuts to
`H^n(RG(K))`. For `G = Γ(Y, -)` and `Rf_* K` in place of `K` this is the convergence of the Leray
spectral sequence.

## Main results

* `DCAG.Cohomology.LerayTruncation.abutsTo_spectralSequence_cohomologySpectralObjectFunctor_obj`:
  the statement for `G`.
* `DCAG.Cohomology.LerayModules.abutsTo_lerayCohomologySpectralObject`: the statement for a morphism
  of ringed spaces.

## References

* [Stacks Project, Tag 01F2](https://stacks.math.columbia.edu/tag/01F2)
-/

@[expose] public section

universe w w' w'' v v' v'' u u' u''

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.Abelian.SpectralObject

variable {D : Type u} [Category.{v} D] [Abelian D]

/-- The `E₂` spectral sequence of a bounded spectral object abuts to its value on `⊥ ≤ ⊤`. -/
theorem abutsTo_spectralSequenceFunctor_obj (X : SpectralObject D EInt) [X.IsBounded] :
    SpectralSequence.AbutsTo
      ((E₂SpectralSequenceFunctor D).obj X) X.abutment :=
  X.abutsTo_spectralSequence

end CategoryTheory.Abelian.SpectralObject

namespace DCAG.Cohomology.LerayTruncation

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] commShiftRightDerivedFunctorPlus isTriangulatedRightDerivedFunctorPlus

section Generic

variable {B : Type u} {C : Type u'} [Category.{v} B] [Category.{v'} C] [Abelian B] [Abelian C]
  [HasDerivedCategory.{w} B] [HasDerivedCategory.{w'} C]

/-- Let the triangulated functor `Φ : D⁺(B) ⥤ D⁺(C)` send objects with cohomology in degrees `≥ m`
to such objects, for all `m`. Then the spectral object given by `Φ` and the truncations of `K` is
bounded. -/
lemma isBounded_cohomologySpectralObjectFunctor_obj
    (Φ : DerivedCategory.Plus B ⥤ DerivedCategory.Plus C) [Φ.CommShift ℤ] [Φ.IsTriangulated]
    (hΦ : ∀ (Y : DerivedCategory.Plus B) (m : ℤ), DerivedCategory.Plus.IsGE Y m →
      DerivedCategory.Plus.IsGE (Φ.obj Y) m)
    (K : DerivedCategory.Plus B) :
    ((cohomologySpectralObjectFunctor Φ).obj K).IsBounded where
  exists_isZero_of_le n := by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, DerivedCategory.Plus.IsGE K m :=
      ⟨K.2.choose, (DerivedCategory.Plus.isGE_ι_obj_iff _ _).1 K.2.choose_spec⟩
    refine ⟨m, fun i j hij hj ↦ ?_⟩
    change IsZero ((DerivedCategory.Plus.homologyFunctor C n).obj
      (Φ.obj ((DerivedCategory.Plus.TStructure.t.eTruncGE.obj i).obj
        ((DerivedCategory.Plus.TStructure.t.eTruncLT.obj j).obj K))))
    exact Functor.map_isZero _ (Functor.map_isZero _ (Functor.map_isZero _
      (DerivedCategory.Plus.TStructure.t.isZero_eTruncLT_obj_obj K m j hj)))
  exists_isZero_of_ge n := by
    refine ⟨n + 1, fun i j hij hi ↦ ?_⟩
    change IsZero ((DerivedCategory.Plus.homologyFunctor C n).obj
      (Φ.obj ((DerivedCategory.Plus.TStructure.t.eTruncGE.obj i).obj
        ((DerivedCategory.Plus.TStructure.t.eTruncLT.obj j).obj K))))
    have h₁ : DerivedCategory.Plus.IsGE
        ((DerivedCategory.Plus.TStructure.t.eTruncGE.obj i).obj
          ((DerivedCategory.Plus.TStructure.t.eTruncLT.obj j).obj K)) (n + 1) :=
      DerivedCategory.Plus.TStructure.t.isGE_eTruncGE_obj_obj (n + 1) i hi _
    have := hΦ _ _ h₁
    exact DerivedCategory.Plus.isZero_homology_of_isGE _ (n + 1) n (by lia)

/-- The spectral object given by a right derived functor and the truncations of `K` is bounded. -/
lemma isBounded_cohomologySpectralObjectFunctor_rightDerivedFunctorPlus_obj
    (G : B ⥤ C) [G.Additive] [EnoughInjectives B] (K : DerivedCategory.Plus B) :
    ((cohomologySpectralObjectFunctor G.rightDerivedFunctorPlus).obj K).IsBounded :=
  isBounded_cohomologySpectralObjectFunctor_obj _
    (fun Y m hm ↦ have := hm; Functor.isGE_rightDerivedFunctorPlus_obj G Y m) K

/-- The spectral sequence given by a right derived functor `RG` and the truncations of `K` abuts to
`H^n(RG(K))`. -/
theorem abutsTo_spectralSequence_cohomologySpectralObjectFunctor_obj
    (G : B ⥤ C) [G.Additive] [EnoughInjectives B] (K : DerivedCategory.Plus B) :
    SpectralSequence.AbutsTo
      ((Abelian.SpectralObject.E₂SpectralSequenceFunctor C).obj
        ((cohomologySpectralObjectFunctor G.rightDerivedFunctorPlus).obj K))
      (fun n : ℤ ↦ (DerivedCategory.Plus.homologyFunctor C n).obj
        (G.rightDerivedFunctorPlus.obj K)) :=
  have := isBounded_cohomologySpectralObjectFunctor_rightDerivedFunctorPlus_obj G K
  Abelian.SpectralObject.abutsTo_spectralSequenceFunctor_obj _

end Generic

end DCAG.Cohomology.LerayTruncation

namespace DCAG.Cohomology.LerayModules

open AlgebraicGeometry TopologicalSpace RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedPushforwardSections

attribute [local instance] HasDerivedCategory.standard

-- Otherwise instance search tries to prove that the terms of an unknown complex are injective.
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

attribute [local instance] DCAG.Cohomology.PushforwardAcyclic.sheafOfModules_abelian
  evaluationAdditive RingedSpaceModuleAdjunction.modulePushforward_additive

/-- The spectral sequence of the Leray spectral object of `f : X ⟶ Y` at `K` abuts to
`H^n(Y, Rf_* K)`. -/
theorem abutsTo_lerayCohomologySpectralObject {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (K : DerivedCategory.Plus (SheafOfModules.{u} (structureSheafRing X))) :
    SpectralSequence.AbutsTo
      ((Abelian.SpectralObject.E₂SpectralSequenceFunctor
          (ModuleCat.{u} ((structureSheafRing Y).obj.obj (op (⊤ : Opens Y.carrier))))).obj
        ((DCAG.Cohomology.LerayTruncation.lerayCohomologySpectralObject f).obj K))
      (fun n : ℤ ↦ (DerivedCategory.Plus.homologyFunctor _ n).obj
        ((SheafOfModules.evaluation (structureSheafRing Y)
            (op (⊤ : Opens Y.carrier))).rightDerivedFunctorPlus.obj
          ((modulePushforward f).rightDerivedFunctorPlus.obj K))) :=
  DCAG.Cohomology.LerayTruncation.abutsTo_spectralSequence_cohomologySpectralObjectFunctor_obj
    _ _

end DCAG.Cohomology.LerayModules

end
