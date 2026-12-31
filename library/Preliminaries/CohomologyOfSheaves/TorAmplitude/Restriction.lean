/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/Restriction.lean and
StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/LocalTorAmplitude.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.OnARingedSpace
import Preliminaries.CohomologyOfSheaves.DerivedPullback.RestrictionToAnOpen
import Preliminaries.CohomologyOfSheaves.KFlat.Representative
import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictZero
import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
import Preliminaries.ModulesOnSites.Sheaf.FlatOpenRestriction

/-!
# Tor amplitude and open subspaces

Let `X` be a ringed space. The restriction of an object of Tor amplitude in `[a, b]` to an open
subspace has Tor amplitude in `[a, b]`, and Tor amplitude in `[a, b]` may be tested on an open
covering.

## Main results

* `DCAG.Cohomology.TorAmplitude.hasTorAmplitude_restrictModules` and
  `DCAG.Cohomology.TorAmplitude.hasFiniteTorDimension_restrictModules`: restriction to an open
  subspace.
* `DCAG.Cohomology.TorAmplitude.hasTorAmplitude_of_iSup_eq_top`: locality.
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry RingedSpace StrictlyPerfect

namespace DCAG.Cohomology.TorAmplitude

universe u d d'

/-- The restriction of a flat module to an open subspace is flat. -/
theorem isFlat_restrictModules (X : RingedSpace.{u, u}) (U : Opens X.carrier) (M : OXMod.{u, u} X)
    (hM : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.sheaf) M) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := (X.restrict U.isOpenEmbedding).sheaf)
      ((RingedSpace.restrictModules.{u, u, u} X U).obj M) :=
  AlgebraicGeometry.SheafOfModules.isFlat_restrictMod U X.sheaf M hM

variable {X : RingedSpace.{u, u}} [HasDerivedCategory.{d} (OXMod.{u, u} X)]
  [∀ U : Opens X.carrier, HasDerivedCategory.{d'} (OXMod.{u, u} (X.restrict U.isOpenEmbedding))]

/-- The restriction of an object of Tor amplitude in `[a, b]` to an open subspace
has Tor amplitude in `[a, b]`. -/
theorem hasTorAmplitude_restrictModules (U : Opens X.carrier)
    (E : DerivedCategory (OXMod.{u, u} X)) (a b : ℤ)
    (hamp : HasTorAmplitude X E a b) :
    HasTorAmplitude (X.restrict U.isOpenEmbedding) ((derivedRestrictModules X U).obj E) a b := by
  obtain ⟨K, hflat, hzero, ⟨e⟩⟩ := (hasTorAmplitude_iff_exists_flat_representative E a b).1 hamp
  exact hasTorAmplitude_of_flat_representative _ a b (RingedSpace.restrictComplex K U)
    (fun i ↦ isFlat_restrictModules X U (K.X i) (hflat i))
    (fun i hi ↦ (RingedSpace.restrictModules.{u, u, u} X U).map_isZero (hzero i hi))
    ((derivedRestrictModulesObjQIso X U K).symm ≪≫ (derivedRestrictModules X U).mapIso e)

/-- The restriction of an object of finite Tor dimension to an open subspace has finite Tor
dimension. -/
theorem hasFiniteTorDimension_restrictModules (U : Opens X.carrier)
    (E : DerivedCategory (OXMod.{u, u} X)) (h : HasFiniteTorDimension X E) :
    HasFiniteTorDimension (X.restrict U.isOpenEmbedding) ((derivedRestrictModules X U).obj E) := by
  obtain ⟨a, b, hamp⟩ := h
  exact ⟨a, b, hasTorAmplitude_restrictModules U E a b hamp⟩

attribute [local instance] hasDerivedCategoryModules

/-- Let `K` be K-flat. The restriction of `K ⊗^L L` to an open subspace is the derived tensor
product of the restrictions. -/
private noncomputable def derivedTensorRestrictIsoOfKFlatLeft (U : Opens X.carrier)
    (K L : CochainComplex (OXMod.{u, u} X) ℤ) (hK : KFlatDerivedPullback.KFlat X K) :
    (derivedRestrictModules X U).obj
        (((derTensor X).tensor.obj (DerivedCategory.Q.obj K)).obj (DerivedCategory.Q.obj L)) ≅
      ((derTensor (X.restrict U.isOpenEmbedding)).tensor.obj
          (DerivedCategory.Q.obj (RingedSpace.restrictComplex K U))).obj
        (DerivedCategory.Q.obj (RingedSpace.restrictComplex L U)) :=
  (derivedRestrictModules X U).mapIso ((derTensor X).comparisonLeft K L hK) ≪≫
    derivedRestrictModulesObjQIso X U _ ≪≫
    DerivedCategory.Q.mapIso (RestrictionTensor.restrictComplexTensorIso X U K L) ≪≫
    ((derTensor (X.restrict U.isOpenEmbedding)).comparisonLeft _ _
      (KFlatDerivedPullback.kFlat_restrictComplex U K hK)).symm

/-- The restriction of `E ⊗^L F[0]` to an open subspace is the derived tensor product of the
restrictions. -/
private theorem nonempty_derivedTensorRestrictIso (U : Opens X.carrier)
    (E : DerivedCategory (OXMod.{u, u} X)) (F : OXMod.{u, u} X) :
    Nonempty ((derivedRestrictModules X U).obj (((derTensor X).tensor.obj E).obj
        ((DerivedCategory.singleFunctor (OXMod.{u, u} X) 0).obj F)) ≅
      ((derTensor (X.restrict U.isOpenEmbedding)).tensor.obj
          ((derivedRestrictModules X U).obj E)).obj
        ((DerivedCategory.singleFunctor (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) 0).obj
          ((RingedSpace.restrictModules X U).obj F))) := by
  obtain ⟨K, hK, ⟨e⟩⟩ : ∃ K : CochainComplex (OXMod.{u, u} X) ℤ,
      KFlatDerivedPullback.KFlat X K ∧ Nonempty (DerivedCategory.Q.obj K ≅ E) :=
    DCAG.SheafOfModules.exists_kFlat_representative X.sheaf E
  let L := (HomologicalComplex.single (OXMod.{u, u} X) (ComplexShape.up ℤ) 0).obj F
  let T := (derTensor (X.restrict U.isOpenEmbedding)).tensor
  exact ⟨(derivedRestrictModules X U).mapIso (((derTensor X).tensor.mapIso e.symm).app _) ≪≫
    derivedTensorRestrictIsoOfKFlatLeft U K L hK ≪≫
    (T.mapIso ((derivedRestrictModulesObjQIso X U K).symm ≪≫
      (derivedRestrictModules X U).mapIso e)).app _ ≪≫
    (T.obj _).mapIso ((derivedRestrictModulesObjQIso X U L).symm ≪≫
      derivedRestrictSingleFunctorIso U 0 F)⟩

/-- An object of `D(O_X)` whose restrictions to the members of an open covering have Tor amplitude
in `[a, b]` has Tor amplitude in `[a, b]`. -/
theorem hasTorAmplitude_of_iSup_eq_top (E : DerivedCategory (OXMod.{u, u} X)) (a b : ℤ)
    {ι : Type*} (V : ι → Opens X.carrier) (hV : iSup V = ⊤)
    (h : ∀ i : ι, HasTorAmplitude (X.restrict (V i).isOpenEmbedding)
      ((derivedRestrictModules X (V i)).obj E) a b) :
    HasTorAmplitude X E a b := by
  intro F n hn
  refine isZero_of_restrictModules X _ V (fun x ↦ Opens.mem_iSup.1 (hV ▸ Opens.mem_top x))
    fun i ↦ ?_
  obtain ⟨e⟩ := nonempty_derivedTensorRestrictIso (V i) E F
  exact (h i ((RingedSpace.restrictModules X (V i)).obj F) n hn).of_iso
    ((derivedRestrictHomologyIso (V i) n _).symm ≪≫
      (DerivedCategory.homologyFunctor _ n).mapIso e)

end DCAG.Cohomology.TorAmplitude

end
