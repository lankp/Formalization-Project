/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PseudoCoherence/DerivedPullback.lean and
StacksFrontier/Topology/Sheaves/Cohomology/PseudoCoherence/DerivedPullbackReduction.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/TransportAlongIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionUnconditional
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs
import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.DerivedPullbackOfKFlat
import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.RestrictionIsPullback
import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.PullbackOnRingedSpaces
import Preliminaries.Tags.StacksAttribute

/-!
# Derived pullback of pseudo-coherent objects

Let `f : X ⟶ Y` be a morphism of ringed spaces. The derived pullback of an `m`-pseudo-coherent
object of the derived category of `Y` is `m`-pseudo-coherent.

## Main results

* `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.kFlat_restrictComplex`: the restriction of a
  K-flat complex to an open subspace is K-flat.
* `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.isPseudoCoherentFrom_derivedPullback` and
  `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.isPseudoCoherent_derivedPullback`: derived
  pullback preserves pseudo-coherence.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open StrictlyPerfect RingedSpaceModuleAdjunction DCAG.Cohomology.HigherDirectImage
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

namespace AlgebraicGeometry.RingedSpace.KFlatDerivedPullback

universe u

attribute [local instance] HasDerivedCategory.standard

/-- A complex isomorphic to a K-flat complex is K-flat. -/
theorem kFlat_of_iso {Z : RingedSpace.{u, u}} {K K' : CochainComplex (Modules Z) ℤ}
    (hK : KFlat Z K) (e : K ≅ K') : KFlat Z K' :=
  CochainComplex.KFlatBifunctor.KFlat.of_iso (DCAG.SheafOfModules.Tensor.sheafTensor Z.sheaf) hK e

/-- The restriction of a K-flat complex to an open subspace is K-flat. -/
theorem kFlat_restrictComplex {Y : RingedSpace.{u, u}} (V : Opens Y.carrier)
    (P : CochainComplex (Modules Y) ℤ) (hP : KFlat Y P) :
    KFlat (restrictToOpen Y V) (restrictComplex P V) :=
  let F : OXMod.{u, u} Y ⥤ OXMod.{u, u} (Y.restrict V.isOpenEmbedding) :=
    modulePullback (openSubspaceInclusion Y V)
  have : F.Additive := modulePullback_additive _
  let e : restrictModules.{u, u, u} Y V ≅ F := restrictModulesIsoPullback Y V
  kFlat_of_iso (Z := restrictToOpen Y V)
    (DCAG.SheafOfModules.KFlatPullback.kFlat_modulePullback (openSubspaceInclusion Y V) P hP)
    ((NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)).symm.app P)

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The pullback of an `m`-pseudo-coherent K-flat complex is `m`-pseudo-coherent. -/
theorem isPseudoCoherentComplexFrom_modulePullback (P : CochainComplex (Modules Y) ℤ) (m : ℤ)
    (hP : KFlat Y P) (hpc : IsPseudoCoherentComplexFrom (X := Y) P m) :
    IsPseudoCoherentComplexFrom (X := X)
      (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) m := by
  intro x
  obtain ⟨V, hxV, Q, hQ, α, hiso, hepi⟩ := hpc (f.hom.base x)
  obtain ⟨h₁, h₂⟩ := homologyBounds_modulePullback (restrictedMorphism f V)
    α m (kFlat_of_isStrictlyPerfect Q hQ) (kFlat_restrictComplex V P hP) hiso hepi
  let e := (restrictComplexPullbackIso f V P).symm
  exact ⟨preimageOpen f V, hxV, _, isStrictlyPerfect_modulePullback (restrictedMorphism f V) Q hQ,
    ((modulePullback (restrictedMorphism f V)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map α ≫ e.hom,
    fun j hj ↦ isIso_homologyMap_comp _ _ j (h₁ j hj) (isIso_homologyMap_of_iso e j),
    epi_homologyMap_comp _ _ m h₂ (epi_homologyMap_of_iso e m)⟩

variable (E : DerivedCategory (OXMod.{u, u} Y))

/-- The derived pullback of an `m`-pseudo-coherent object is `m`-pseudo-coherent. -/
@[stacks 09U7]
theorem isPseudoCoherentFrom_derivedPullback (m : ℤ) (hE : IsPseudoCoherentFrom (X := Y) E m) :
    IsPseudoCoherentFrom (X := X) ((derivedPullback f).obj E) m := by
  obtain ⟨P, p, hP, _, hp, _⟩ := exists_kFlatResolution Y (DerivedCategory.Q.objPreimage E)
  have : IsIso (DerivedCategory.Q.map p) :=
    Localization.inverts DerivedCategory.Q
      (HomologicalComplex.quasiIso (OXMod.{u, u} Y) (ComplexShape.up ℤ)) p
      ((HomologicalComplex.mem_quasiIso_iff p).2 hp)
  let e : DerivedCategory.Q.obj P ≅ E :=
    asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso E
  have e' : DerivedCategory.Q.obj
      (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≅
        (derivedPullback f).obj E :=
    (DCAG.Cohomology.derivedPullbackIsoPullbackOfKFlat f P hP).symm ≪≫
      (derivedPullback f).mapIso e
  exact ⟨_, isPseudoCoherentComplexFrom_modulePullback f P m hP
    (isPseudoCoherentComplexFrom_of_iso E m hE P e), ⟨e'⟩⟩

/-- The derived pullback of a pseudo-coherent object is pseudo-coherent. -/
theorem isPseudoCoherent_derivedPullback (hE : IsPseudoCoherent (X := Y) E) :
    IsPseudoCoherent (X := X) ((derivedPullback f).obj E) :=
  (isPseudoCoherent_iff_forall (X := X) _).2 fun m ↦
    isPseudoCoherentFrom_derivedPullback f E m ((isPseudoCoherent_iff_forall E).1 hE m)

end AlgebraicGeometry.RingedSpace.KFlatDerivedPullback

end
