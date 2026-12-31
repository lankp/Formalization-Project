/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/FlatDegreewise.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.SheavesOnSpaces.RingedSpace.FlatModulePullback

/-!
# The derived pullback along a flat morphism is the degreewise pullback

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a flat morphism of ringed spaces. Then `f^*` is exact, and the
derived pullback `Lf^*` is the functor that `f^*` induces on derived categories.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackIsoMapDerivedCategory`: the isomorphism
  `Lf^* ≅ D(f^*)`.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.isIso_derivedPullbackComparison_app_of_isFlat`: the
  comparison `Lf^* K ⟶ f^* K` is an isomorphism for each complex `K`.

## References

* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u

namespace DCAG.Cohomology.DerivedPullbackTensor

attribute [local instance] HasDerivedCategory.standard

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- For a flat morphism `f`, the functor `f^*` carries a quasi-isomorphism of `K(O_Y)` to a
quasi-isomorphism of `K(O_X)`. -/
theorem quasiIso_mapHomotopyCategory_map_of_isFlat (hf : AlgebraicGeometry.IsFlat f)
    {K M : HomotopyCategory (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ)}
    (s : K ⟶ M)
    (hs : HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y))
      (ComplexShape.up ℤ) s) :
    HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ)
      (((modulePullback f).mapHomotopyCategory (ComplexShape.up ℤ)).map s) := by
  have := preservesHomology_modulePullback_of_isFlat f hf
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing Y))
    (ComplexShape.up ℤ)).map_surjective s
  have hg : QuasiIso g := (HomotopyCategory.quotient_map_mem_quasiIso_iff g).1 hs
  exact (HomotopyCategory.quotient_map_mem_quasiIso_iff
    (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map g)).2
      (HomologicalComplex.quasiIso_map_of_preservesHomology g (modulePullback f))

/-- For a flat morphism `f`, the canonical morphism `Lf^* K ⟶ f^* K` is an isomorphism for every
object `K` of `K(O_Y)`. -/
theorem isIso_derivedPullbackComparison_app_of_isFlat (hf : AlgebraicGeometry.IsFlat f)
    (M : HomotopyCategory (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ)) :
    IsIso ((derivedPullbackComparison f).app M) := by
  obtain ⟨N, rfl⟩ := HomotopyCategory.quotient_obj_surjective M
  obtain ⟨P, p, hP, -, hp, -⟩ :=
    DCAG.Cohomology.KFlatDerivedPullback.exists_kFlatResolution Y N
  set s := (HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing Y))
    (ComplexShape.up ℤ)).map p
  have hs : HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y))
      (ComplexShape.up ℤ) s :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff p).2 hp
  have h1 : IsIso (DerivedCategory.Qh.map s) :=
    Localization.inverts DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ))
      s hs
  have h1' : IsIso ((DerivedCategory.Qh ⋙ derivedPullback f).map s) :=
    inferInstanceAs (IsIso ((derivedPullback f).map (DerivedCategory.Qh.map s)))
  have h2 : IsIso ((derivedPullbackComparison f).app
      ((HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing Y))
        (ComplexShape.up ℤ)).obj P)) :=
    DCAG.Cohomology.KFlatDerivedPullback.isIso_derivedPullbackComparison_app_of_kFlat f P hP
  have h3 : IsIso ((pullbackOnHomotopy f).map s) :=
    Localization.inverts DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ)) _
      (quasiIso_mapHomotopyCategory_map_of_isFlat f hf s hs)
  have h4 : IsIso ((DerivedCategory.Qh ⋙ derivedPullback f).map s ≫
      (derivedPullbackComparison f).app
        ((HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing Y))
          (ComplexShape.up ℤ)).obj N)) := by
    rw [(derivedPullbackComparison f).naturality s]
    infer_instance
  exact IsIso.of_isIso_comp_left ((DerivedCategory.Qh ⋙ derivedPullback f).map s) _

/-- For a flat morphism, the canonical comparison `Qh ⋙ Lf^* ⟶ K(f^*) ⋙ Qh` as a natural
isomorphism. -/
def derivedPullbackComparisonIsoOfIsFlat (hf : AlgebraicGeometry.IsFlat f) :
    DerivedCategory.Qh ⋙ derivedPullback f ≅ pullbackOnHomotopy f :=
  haveI := isIso_derivedPullbackComparison_app_of_isFlat f hf
  haveI := NatIso.isIso_of_isIso_app (derivedPullbackComparison f)
  asIso (derivedPullbackComparison f)

section MapDerivedCategory

variable [PreservesFiniteLimits (modulePullback f)] [PreservesFiniteColimits (modulePullback f)]

/-- For a flat morphism, `Lf^*` is a lifting of `K(f^*) ⋙ Qh` through the localization `Qh`. -/
@[instance_reducible]
def liftingDerivedPullbackOfIsFlat (hf : AlgebraicGeometry.IsFlat f) :
    Localization.Lifting DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ))
      ((modulePullback f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (derivedPullback f) :=
  ⟨derivedPullbackComparisonIsoOfIsFlat f hf⟩

/-- For a flat morphism `f`, the derived pullback `Lf^*` is isomorphic to the functor that the exact
functor `f^*` induces on derived categories. -/
def derivedPullbackIsoMapDerivedCategory (hf : AlgebraicGeometry.IsFlat f) :
    derivedPullback f ≅ (modulePullback f).mapDerivedCategory :=
  haveI := liftingDerivedPullbackOfIsFlat f hf
  Localization.liftNatIso DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ))
    ((modulePullback f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    ((modulePullback f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (derivedPullback f) ((modulePullback f).mapDerivedCategory) (Iso.refl _)

end MapDerivedCategory

end DCAG.Cohomology.DerivedPullbackTensor

end
