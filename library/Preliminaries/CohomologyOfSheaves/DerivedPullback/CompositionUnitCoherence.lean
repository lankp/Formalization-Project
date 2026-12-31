/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/CompositionUnitCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionOnComplexes
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorAlongAComposite
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionUnconditional
public import Preliminaries.CohomologyOfSheaves.DerivedQCoh.StructureSheafAsADerivedUnit
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftUnitorNaturality
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensorDegrees
public import Preliminaries.SheavesOfModules.ClosedImmersion.Defs
public import Preliminaries.SheavesOfModules.ClosedPushforward.Basic
public import Preliminaries.SheavesOfModules.TensorAndDuals.FlatPullback
public import Preliminaries.SheavesOfModules.TensorExactness
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModuleFunctors
public import Preliminaries.SheavesOnSpaces.RingedSpace.Thickening
public import Preliminaries.SitesAndSheaves.GlobalSections

/-!
# The composition isomorphism of derived pullbacks commutes with the shift

Let `f : X ⟶ Y` and `g : Y ⟶ W` be morphisms of ringed spaces. The comparison
`Lg^* ⋙ Lf^* ⟶ L(f ≫ g)^*` is determined by the comparisons of the three derived pullbacks with the
degreewise ones. These commute with the shift, and the one for `L(f ≫ g)^*` is an isomorphism at
each K-flat complex.

## Main results

* `DCAG.UnitPullbackComposition.commShift_of_isIso_comp`: a criterion for a natural transformation
  to commute with the shift.
* `DCAG.UnitPullbackComposition.commShift_derivedPullbackCompComparisonCanonical`: the comparison
  commutes with the shift.

## References

* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.DerivedPullback.Composition (derivedPullbackCompIsoCanonical
  derivedPullbackCompComparisonCanonical pullbackOnHomotopyCompIso)
open DCAG.RingedSpace (derivedPullbackSingleUnitIso)

universe u

namespace DCAG.UnitPullbackComposition

attribute [local instance] HasDerivedCategory.standard

/-! ### A criterion for commutation with the shift -/

section Detect

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

variable {V : Type u₁} [Category.{v₁} V] {C : Type u₂} [Category.{v₂} C] {H : Type u₃}
  [Category.{v₃} H] {E : Type u₄} [Category.{v₄} E] {M : Type*} [AddMonoid M]
  [HasShift C M] [HasShift H M] [HasShift E M]

/-- Let `η : F ⟶ G` be a natural transformation of functors on `H` and `r : C ⥤ H` a functor that
commutes with the shift. Suppose `η_{r(K)} ≫ β_K = γ_K` for transformations `β` and `γ` that commute
with the shift. If `β` is an isomorphism at each `p(Z)`, for a functor `p : V ⥤ C` with `p ⋙ r`
essentially surjective, then `η` commutes with the shift. -/
theorem commShift_of_isIso_comp (p : V ⥤ C) (r : C ⥤ H) [r.CommShift M] [(p ⋙ r).EssSurj]
    {F G : H ⥤ E} [F.CommShift M] [G.CommShift M] (η : F ⟶ G) {P : C ⥤ E} [P.CommShift M]
    (β : r ⋙ G ⟶ P) (γ : r ⋙ F ⟶ P)
    (hβc : NatTrans.CommShift β M) (hγc : NatTrans.CommShift γ M)
    (hc : ∀ K : C, η.app (r.obj K) ≫ β.app K = γ.app K)
    (hβ : ∀ Z : V, IsIso (β.app (p.obj Z))) :
    NatTrans.CommShift η M := by
  have := hβc
  have := hγc
  apply NatTrans.CommShift.of_core
  intro a
  constructor
  refine NatTrans.ext_of_essSurj (p ⋙ r) fun Z ↦ ?_
  have hβZ : IsIso (β.app (p.obj Z)) := hβ Z
  have hγ := NatTrans.shift_app_comm γ a (p.obj Z)
  have hβ' := NatTrans.shift_app_comm β a (p.obj Z)
  have hn := η.naturality ((r.commShiftIso a).hom.app (p.obj Z))
  rw [Functor.commShiftIso_comp_hom_app] at hγ hβ'
  simp only [Category.assoc] at hγ hβ'
  dsimp at hn ⊢
  rw [← cancel_mono ((shiftFunctor E a).map (β.app (p.obj Z))), Category.assoc, Category.assoc,
    ← Functor.map_comp, hc (p.obj Z),
    ← cancel_epi (F.map ((r.commShiftIso a).hom.app (p.obj Z))), hγ,
    ← Category.assoc (F.map ((r.commShiftIso a).hom.app (p.obj Z))), hn, Category.assoc, hβ',
    ← Category.assoc, hc ((shiftFunctor C a).obj (p.obj Z))]

end Detect

/-! ### The comparison commutes with the shift -/

open DCAG.Cohomology.KFlatDerivedPullback (IsKFlat hasResolutions_isKFlat
  isIso_derivedPullbackComparison_app_of_isKFlat)

section CommShift

variable {X Y W : RingedSpace.{u, u}} (f : X ⟶ Y) (g : Y ⟶ W)

/-- Every object of `D(O_W)` is isomorphic to the image of a K-flat complex. -/
theorem essSurj_kFlat_comp_Qh (W : RingedSpace.{u, u}) :
    ((IsKFlat W).ι ⋙ DerivedCategory.Qh).EssSurj where
  mem_essImage Z := by
    obtain ⟨N, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := DerivedCategory.Qh) Z
    obtain ⟨K, hK, s, hs⟩ := hasResolutions_isKFlat W N
    have : IsIso (DerivedCategory.Qh.map s) :=
      Localization.inverts DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing W))
          (ComplexShape.up ℤ)) s hs
    exact ⟨⟨K, hK⟩, ⟨asIso (DerivedCategory.Qh.map s) ≪≫ e⟩⟩

/-- The transformation `derivedPullbackCompCounit`, written with the associators of the composites
of functors. The two bracketings of a composite of three functors commute with the shift in
different ways. It is reducible, so that instances for composites of transformations apply to it. -/
abbrev derivedPullbackCompCounitComposite :
    DerivedCategory.Qh ⋙ (derivedPullback g ⋙ derivedPullback f) ⟶
      pullbackOnHomotopy (f ≫ g) :=
  (Functor.associator DerivedCategory.Qh (derivedPullback g) (derivedPullback f)).inv ≫
    Functor.whiskerRight (derivedPullbackComparison g) (derivedPullback f) ≫
    (Functor.associator ((modulePullback g).mapHomotopyCategory (ComplexShape.up ℤ))
      DerivedCategory.Qh (derivedPullback f)).hom ≫
    Functor.whiskerLeft ((modulePullback g).mapHomotopyCategory (ComplexShape.up ℤ))
      (derivedPullbackComparison f) ≫
    (Functor.associator ((modulePullback g).mapHomotopyCategory (ComplexShape.up ℤ))
      ((modulePullback f).mapHomotopyCategory (ComplexShape.up ℤ)) DerivedCategory.Qh).inv ≫
    Functor.whiskerRight (pullbackOnHomotopyCompIso f g).hom DerivedCategory.Qh

/-- The equation that characterizes the comparison `Lg^* ⋙ Lf^* ⟶ L(f ≫ g)^*`, with
`derivedPullbackCompCounitComposite` on the right. -/
theorem comparison_comp_eq_compCounitComposite
    (K : HomotopyCategory (SheafOfModules.{u} (structureSheafRing W)) (ComplexShape.up ℤ)) :
    (derivedPullbackCompComparisonCanonical f g).app (DerivedCategory.Qh.obj K) ≫
        (derivedPullbackComparison (f ≫ g)).app K =
      (derivedPullbackCompCounitComposite f g).app K :=
  (open DCAG.Cohomology.DerivedPushforwardComposition in
    derivedPullbackCompIsoCanonical_hom_app_comp_comparison f g K).trans (by simp)

/-- The comparison `Lg^* ⋙ Lf^* ⟶ L(f ≫ g)^*` commutes with the shift. -/
instance commShift_derivedPullbackCompComparisonCanonical :
    NatTrans.CommShift (derivedPullbackCompComparisonCanonical f g) ℤ := by
  have := essSurj_kFlat_comp_Qh W
  exact commShift_of_isIso_comp (IsKFlat W).ι DerivedCategory.Qh
    (derivedPullbackCompComparisonCanonical f g) (derivedPullbackComparison (f ≫ g))
    (derivedPullbackCompCounitComposite f g) inferInstance inferInstance
    (comparison_comp_eq_compCounitComposite f g)
    fun Z ↦ isIso_derivedPullbackComparison_app_of_isKFlat (f ≫ g) Z.obj Z.property

/-- The isomorphism `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` commutes with the shift. -/
instance commShift_derivedPullbackCompIsoCanonical_hom :
    NatTrans.CommShift (derivedPullbackCompIsoCanonical f g).hom ℤ :=
  commShift_derivedPullbackCompComparisonCanonical f g

end CommShift

end DCAG.UnitPullbackComposition

end
