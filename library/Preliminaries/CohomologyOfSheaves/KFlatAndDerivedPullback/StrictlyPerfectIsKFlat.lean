/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/KFlatAndDerivedPullback/StrictlyPerfectIsKFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Preliminaries.CohomologyOfSheaves.KFlat.OnARingedSpace
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.ModulesOnSites.Presheaf.ObjectwiseFlat
public import Preliminaries.ModulesOnSites.Sheaf.FlatCoproduct
public import Preliminaries.ModulesOnSites.Sheaf.FlatSheafification
public import Preliminaries.ModulesOnSites.Tensor

/-!
# Strictly perfect complexes on a ringed space are K-flat

A strictly perfect complex of `𝒪_X`-modules is bounded, and its terms are direct summands of finite
free modules ([Stacks, Tag 08C4]). Such terms are flat, and a bounded above complex of flat modules
is K-flat ([Stacks, Tag 06YQ]).

## Main results

* `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.isFlat_of_isDirectSummandOfFiniteFree`: a
  direct summand of a finite free module is flat.
* `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.kFlat_of_isStrictlyPerfect`: a strictly
  perfect complex is K-flat.

## References

* [Stacks Project, Tag 03ES](https://stacks.math.columbia.edu/tag/03ES)
* [Stacks Project, Tag 03ET](https://stacks.math.columbia.edu/tag/03ET)
* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
* [Stacks Project, Tag 08C4](https://stacks.math.columbia.edu/tag/08C4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open StrictlyPerfect

namespace AlgebraicGeometry.RingedSpace.KFlatDerivedPullback

universe u

/-- A direct summand of a finite free `𝒪_X`-module is flat as a presheaf of modules. -/
theorem presheafIsFlat_of_isDirectSummandOfFiniteFree {X : RingedSpace.{u, u}}
    (M : OXMod.{u, u} X) (hM : IsDirectSummandOfFiniteFree M) :
    AlgebraicGeometry.SheafOfModules.PresheafOfModules.IsFlat (O := X.presheaf) M.val := by
  obtain ⟨n, ⟨ρ⟩⟩ := (isDirectSummandOfFiniteFree_iff_retract M).mp hM
  apply AlgebraicGeometry.SheafOfModules.PresheafOfModules.isFlat_of_objectwise_flat
  intro U
  let G := SheafOfModules.forget (structureSheafOfRings X) ⋙
    PresheafOfModules.evaluation (structureSheafOfRings X).obj U
  let F : OXMod.{u, u} X ⥤ ModuleCat.{u}
      ((AlgebraicGeometry.SheafOfModules.ringPresheaf X.presheaf).obj U) := G
  have hadd : F.Additive := inferInstanceAs G.Additive
  let e : F.obj (finiteFree X n) ≅
      ModuleCat.of ((AlgebraicGeometry.SheafOfModules.ringPresheaf X.presheaf).obj U)
        (Fin n → ((AlgebraicGeometry.SheafOfModules.ringPresheaf X.presheaf).obj U)) :=
    F.mapBiproduct (fun _ : Fin n ↦ structureModule X) ≪≫ ModuleCat.biproductIsoPi _
  have hfree : Module.Flat ((AlgebraicGeometry.SheafOfModules.ringPresheaf X.presheaf).obj U)
      (F.obj (finiteFree X n)) := Module.Flat.of_linearEquiv e.toLinearEquiv
  exact Module.Flat.of_retract (F.map ρ.i).hom (F.map ρ.r).hom
    (congrArg ModuleCat.Hom.hom (ρ.map F).retract)

/-- A direct summand of a finite free `𝒪_X`-module is flat. -/
theorem isFlat_of_isDirectSummandOfFiniteFree {X : RingedSpace.{u, u}}
    (M : OXMod.{u, u} X) (hM : IsDirectSummandOfFiniteFree M) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.sheaf) M := by
  let α := AlgebraicGeometry.SheafOfModules.associatedRingMap
    (Opens.grothendieckTopology X.carrier) (𝟙 X.sheaf.obj)
  have hinj : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X.carrier) α :=
    Presheaf.isLocallyInjective_of_injective _ α fun _ _ _ h ↦ h
  have hsurj : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X.carrier) α :=
    Presheaf.isLocallySurjective_of_surjective _ α fun _ x ↦ ⟨x, rfl⟩
  let F' := (SheafOfModules.forget
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.sheaf) ⋙
    PresheafOfModules.restrictScalars α).obj M
  have hsheaf := DCAG.SheafOfModules.FlatSheafification.isFlat_sheafification
    (Opens.grothendieckTopology X.carrier) (O := X.sheaf.obj) (Osharp := X.sheaf)
    α F' (presheafIsFlat_of_isDirectSummandOfFiniteFree M hM)
  let ε : (PresheafOfModules.sheafification
      (R := DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.sheaf)
      α).obj F' ≅ M :=
    (asIso (PresheafOfModules.sheafificationAdjunction α).counit).app M
  have hiff := DCAG.SheafOfModules.FlatCoproduct.isFlat_iff_exactFunctor_sheafTensor.{u, u}
    X.sheaf
  exact (hiff M).2 ((exactFunctor _ _).prop_of_iso
    ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).flip.mapIso ε)
    ((hiff _).1 hsheaf))

/-- A strictly perfect complex of `𝒪_X`-modules is K-flat. -/
theorem kFlat_of_isStrictlyPerfect {X : RingedSpace.{u, u}}
    (K : CochainComplex (Modules X) ℤ) (hK : IsStrictlyPerfect K) : KFlat X K := by
  obtain ⟨n, hn⟩ := hK.bounded.bddAbove
  refine kFlat_of_boundedAbove_of_flat X K ⟨n, ?_⟩
    (fun i ↦ isFlat_of_isDirectSummandOfFiniteFree (K.X i) (hK.directSummand i))
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  by_contra hz
  exact absurd (hn hz) (by lia)

end AlgebraicGeometry.RingedSpace.KFlatDerivedPullback

end
