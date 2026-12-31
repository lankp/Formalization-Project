/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/RingedSitePerfectnessFromTheSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectnessFromTheRingedSite
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOnSites.Perfect.LocalModels
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite

/-!
# Perfect complexes on a ringed space are perfect on the site of opens

This is the converse of `DCAG.Cohomology.PerfectComplexes.isPerfect_of_ringedSite`.

## Main results

* `DCAG.Cohomology.PerfectComplexes.isStrictlyPerfect_of_subspace`: a strictly perfect complex on
  the open subspace `V` is strictly perfect on the slice of the site of opens over `V`.
* `DCAG.Cohomology.PerfectComplexes.isPerfect_ringedSite_of_isPerfect`: an object of `D(O_X)` that
  is perfect on the ringed space `X` is perfect on its ringed site of opens.

## References

* [Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
* [Stacks Project, Tag 08G6](https://stacks.math.columbia.edu/tag/08G6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open StrictlyPerfect

namespace DCAG.Cohomology.PerfectComplexes

universe u d

variable (X : RingedSpace.{u, u})

/-- The slice-to-subspace equivalence of the site of opens over an open. -/
local notation "sliceEquiv" =>
  AlgebraicGeometry.RingedSpace.sheafOfModulesEquivRestrict

/-- The equivalence from modules on the open subspace `V` to modules on the slice over `V` sends the
structure sheaf to the structure sheaf. -/
def sliceEquivInverseUnitIso (V : Opens X.carrier) :
    (sliceEquiv X V).inverse.obj
        (SheafOfModules.unit (structureSheafOfRings (X.restrict V.isOpenEmbedding))) ≅
      SheafOfModules.unit ((structureSheafOfRings X).over V) :=
  (sliceEquiv X V).inverse.mapIso
      (V.sheafOfModulesEquivOverUnit (structureSheafOfRings X)).symm ≪≫
    ((sliceEquiv X V).unitIso.app
      (SheafOfModules.unit ((structureSheafOfRings X).over V))).symm

/-- The equivalence from modules on the open subspace `V` to modules on the slice over `V` sends
strictly perfect complexes to strictly perfect complexes. -/
theorem isStrictlyPerfect_of_subspace (V : Opens X.carrier)
    (P : CochainComplex (OXMod.{u, u} (X.restrict V.isOpenEmbedding)) ℤ)
    (hP : StrictlyPerfect.IsStrictlyPerfect P) :
    _root_.IsStrictlyPerfect ((structureSheafOfRings X).over V)
      ((Functor.mapHomologicalComplex (sliceEquiv X V).inverse (ComplexShape.up ℤ)).obj P) := by
  have hP' : _root_.IsStrictlyPerfect
      (structureSheafOfRings (X.restrict V.isOpenEmbedding)) P := by
    refine ⟨hP.bounded, fun i ↦ ?_⟩
    rw [_root_.isDirectSummandOfFiniteFree_iff_free]
    obtain ⟨n, ⟨⟨j, r, hjr⟩⟩⟩ :=
      (StrictlyPerfect.isDirectSummandOfFiniteFree_iff_retract (P.X i)).1 (hP.directSummand i)
    refine ⟨n, j ≫ (StrictlyPerfect.finiteFreeIsoFree _ n).hom,
      (StrictlyPerfect.finiteFreeIsoFree _ n).inv ≫ r, ?_⟩
    rw [Category.assoc, ← Category.assoc (StrictlyPerfect.finiteFreeIsoFree _ n).hom,
      Iso.hom_inv_id, Category.id_comp, hjr]
  exact SheafOfModules.isStrictlyPerfect_map _ (sliceEquivInverseUnitIso X V) hP'

/-- A complex on the slice over `V` is recovered from its image on the open subspace `V`. -/
def sliceEquivInverseFunctorComplexIso (V : Opens X.carrier)
    (Y : CochainComplex (SheafOfModules.{u} ((structureSheafOfRings X).over V)) ℤ) :
    (Functor.mapHomologicalComplex (sliceEquiv X V).inverse (ComplexShape.up ℤ)).obj
        ((Functor.mapHomologicalComplex (sliceEquiv X V).functor (ComplexShape.up ℤ)).obj Y) ≅
      Y :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ ((sliceEquiv X V).unitIso.app (Y.X i)).symm)
    (fun i j _ ↦ ((sliceEquiv X V).unitIso.symm.hom.naturality (Y.d i j)).symm)

/-- The whole space is a terminal object of the site of opens. -/
def isTerminalTop : IsTerminal (⊤ : Opens X.carrier) :=
  IsTerminal.ofUniqueHom (fun _ ↦ homOfLE le_top) fun _ _ ↦ Subsingleton.elim _ _

/-- An open covering of the space generates a covering sieve of `⊤`. -/
private theorem generate_mem_of_iSup_eq_top {I : Type*} (U : I → Opens X.carrier)
    (hU : iSup U = ⊤) :
    Sieve.generate (fun V (_ : V ⟶ (⊤ : Opens X.carrier)) ↦ ∃ i, U i = V) ∈
      Opens.grothendieckTopology X.carrier ⊤ := by
  refine (Opens.mem_grothendieckTopology X.carrier).2 fun x _ ↦ ?_
  obtain ⟨i, hxi⟩ := TopologicalSpace.Opens.mem_iSup.1 (hU ▸ Set.mem_univ x : x ∈ iSup U)
  exact ⟨U i, homOfLE le_top, ⟨U i, 𝟙 _, homOfLE le_top, ⟨i, rfl⟩, by simp⟩, hxi⟩

section Site

variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : Opens X.carrier,
    HasSheafify ((Opens.grothendieckTopology X.carrier).over V) AddCommGrpCat.{u}]
  [∀ V : Opens X.carrier,
    ((Opens.grothendieckTopology X.carrier).over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (OXMod.{u, u} X)]
  [hDer : ∀ V : Opens X.carrier,
    HasDerivedCategory.{d} (SheafOfModules.{u} ((structureSheafOfRings X).over V))]

/-- The derived category of modules on a ringed space as that of the ringed site of opens. The two
categories agree only by unfolding. -/
local instance hasDerivedCategoryRingedSiteModules' :
    HasDerivedCategory.{d}
      (SheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.RingedSpace.toRingedSite X).O)) :=
  inferInstanceAs (HasDerivedCategory.{d} (OXMod.{u, u} X))

/-- The derived category of modules on a slice as that of the slice of the ringed site of opens. The
two categories agree only by unfolding. -/
local instance hasDerivedCategoryRingedSiteSliceModules
    (V : (AlgebraicGeometry.RingedSpace.toRingedSite X).C) :
    HasDerivedCategory.{d}
      (SheafOfModules.{u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf
          (AlgebraicGeometry.RingedSpace.toRingedSite X).O).over V)) :=
  hDer V

/-- An object of `D(O_X)` that is perfect on the ringed space `X` is perfect on the ringed site of
opens of `X`. -/
theorem isPerfect_ringedSite_of_isPerfect (K : DerivedCategory (OXMod.{u, u} X))
    (h : IsPerfect K) :
    (AlgebraicGeometry.RingedSpace.toRingedSite X).IsPerfect K := by
  classical
  obtain ⟨E, ⟨I, U, hU, hdata⟩, ⟨eEK⟩⟩ := h
  refine AlgebraicGeometry.RingedSite.isPerfect_of_coveringFamily_strictlyPerfect
    (AlgebraicGeometry.RingedSpace.toRingedSite X) ⊤ (isTerminalTop X) K
    ⟨fun V _ ↦ ∃ i, U i = V, generate_mem_of_iSup_eq_top X U hU, ?_⟩
  · rintro V f ⟨i, rfl⟩
    obtain ⟨P, hP, q, hq⟩ := hdata i
    have := hq
    refine ⟨_, isStrictlyPerfect_of_subspace X (U i) P hP, ?_⟩
    have hq' : QuasiIso
        ((Functor.mapHomologicalComplex (sliceEquiv X (U i)).inverse
          (ComplexShape.up ℤ)).map q) :=
      HomologicalComplex.quasiIso_map_of_preservesHomology q (sliceEquiv X (U i)).inverse
    have hiso : IsIso (DerivedCategory.Q.map
        ((Functor.mapHomologicalComplex (sliceEquiv X (U i)).inverse
          (ComplexShape.up ℤ)).map q)) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hq'
    exact ⟨@asIso _ _ _ _ _ hiso ≪≫
      DerivedCategory.Q.mapIso (sliceEquivInverseFunctorComplexIso X (U i)
        ((Functor.mapHomologicalComplex
          (SheafOfModules.overFunctor (structureSheafOfRings X) (U i))
          (ComplexShape.up ℤ)).obj E)) ≪≫
      ((SheafOfModules.overFunctor
          (DCAG.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.RingedSpace.toRingedSite X).O)
          (U i)).mapDerivedCategoryFactors.app E).symm ≪≫
      (SheafOfModules.overFunctor
          (DCAG.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.RingedSpace.toRingedSite X).O)
          (U i)).mapDerivedCategory.mapIso eEK⟩

end Site

end DCAG.Cohomology.PerfectComplexes

end
