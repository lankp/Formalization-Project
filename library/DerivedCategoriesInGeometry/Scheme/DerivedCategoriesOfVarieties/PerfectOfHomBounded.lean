/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Perfect.HomClosedPoints
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.CoherentCharacterization
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.CompactlySupportedCohomology.ProperPushforwardCoherent
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ExtensionZeroCoherent.BoundedCoherentTriangulated
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverField.Duality
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverField.WeakSerreDegreeZero
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SingleQuasiCoherent
public import Preliminaries.Categories.Monoidal.InternalHomTransfer
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomLocalization
public import Preliminaries.CohomologyOnSites.InternalHom.StrictlyPerfectInduction
public import Preliminaries.CohomologyOnSites.KFlat.ChosenResolution
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.ExtensionByZeroTensorEssentiallySmall
public import Preliminaries.ModulesOnSites.Localization.FlatRestriction
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomSections
public import Preliminaries.ModulesOnSites.Sites.OverMapComp
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Bridge.Basic
public import SchemeTheory.Descent.AssociatedModule.GlobalGenerators
public import SchemeTheory.Descent.AssociatedModule.ObjectRestriction
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentSiteEquivalence

/-!
# Perfect complexes among bounded coherent complexes, by vanishing of morphisms

Let `X` be a scheme proper over a field.  An object `E` of `D^b_coh(X)` is perfect if and only if
for every `G ∈ D^b_coh(X)` one has `Hom(E, G[n]) = 0` for all large `n`.  Hence a left adjoint of a
functor `D^b_coh(X) ⥤ D^b_coh(Y)` that commutes with shifts preserves perfect complexes, and an
equivalence preserves and reflects them.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isPerfect_iff_forall_hom_shift`: the criterion.
* `AlgebraicGeometry.Scheme.Modules.isPerfect_obj_of_adjunction`: left adjoints preserve perfect
  complexes.
* `AlgebraicGeometry.Scheme.Modules.isPerfect_obj_iff_of_isEquivalence`: equivalences preserve and
  reflect perfect complexes.

## References

* [Bal09] M. R. Ballard, *Equivalences of derived categories of sheaves on quasi-projective
  schemes*, Section 2 and Lemma 3.14.
* [Stacks Project, Tag 0FYD](https://stacks.math.columbia.edu/tag/0FYD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open DCAG.AlgebraicGeometry.DerivedVarieties.CoherentCharacterization

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

/-- On a scheme proper over a field, `Hom(E, G[n]) = 0` for `E` perfect, `G ∈ D^b_coh(X)` and all
large `n` (`hasFiniteTotalExt_of_derivedCategoryBBounded`, [Stacks, Tag 0FYD]). -/
theorem exists_forall_subsingleton_hom_shift_of_isPerfect (f : X ⟶ Spec (.of k)) [IsProper f]
    {E G : DerivedCategory X.Modules} (hE : RingedSpace.IsPerfect (X := X.toRingedSpace) E)
    (hG : boundedCoherentDerived X G) : ∃ n₀ : ℤ, ∀ n, n₀ ≤ n → Subsingleton (E ⟶ G⟦n⟧) := by
  have : IsProper (Over.mk f).hom := inferInstanceAs (IsProper f)
  obtain ⟨b, hb⟩ :=
    (hasFiniteTotalExt_of_derivedCategoryBBounded (Over.mk f) G hG E hE).2.bddAbove
  exact ⟨b + 1, fun n hn ↦ by_contra fun h ↦ absurd (hb h) (by lia)⟩

/-- **Perfect complexes among bounded coherent ones.**  Let `X` be proper over a field and
`E ∈ D^b_coh(X)`.  Then `E` is perfect if and only if for every `G ∈ D^b_coh(X)` one has
`Hom(E, G[n]) = 0` for all large `n` ([Bal09, Section 2], with the argument of
[Bal09, Lemma 3.14]). -/
theorem isPerfect_iff_forall_hom_shift (f : X ⟶ Spec (.of k)) [IsProper f]
    {E : DerivedCategory X.Modules} (hE : boundedCoherentDerived X E) :
    RingedSpace.IsPerfect (X := X.toRingedSpace) E ↔ ∀ G, boundedCoherentDerived X G →
      ∃ n₀ : ℤ, ∀ n, n₀ ≤ n → Subsingleton (E ⟶ G⟦n⟧) := by
  refine ⟨fun h G hG ↦ exists_forall_subsingleton_hom_shift_of_isPerfect f h hG, fun h ↦ ?_⟩
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  refine isPerfect_of_forall_hom_pushforward_residueField_shift X E hE fun x hx ↦ h _ ?_
  have : IsClosedImmersion (X.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.1 hx
  exact mem_boundedCoherentDerived_derivedPushforward (X.fromSpecResidueField x) _
    (DerivedCategoryB.derivedCategoryBBounded_singleFunctor_obj _
      (DCAG.AlgebraicGeometry.ProperSupportCoherent.isCoherent_isWeakSerre _) _
      (DCAG.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent _))

/-- Morphisms `E ⟶ G[n]` in `D^b_coh(X)` are those in `D(X)`. -/
def boundedCoherentHomShiftEquiv (E G : BoundedCoherentDerived X) (n : ℤ) :
    (E ⟶ G⟦n⟧) ≃ (E.obj ⟶ G.obj⟦n⟧) :=
  (boundedCoherentDerived X).fullyFaithfulι.homEquiv.trans
    (((boundedCoherentDerived X).ι.commShiftIso n).app G).homToEquiv

/-- **A left adjoint preserves perfect complexes.**  Let `X` and `Y` be proper over a field and
`L ⊣ F` with `F : D^b_coh(X) ⥤ D^b_coh(Y)` commuting with shifts.  If `P` is perfect, so is `L P`:
`Hom(L P, G[n]) = Hom(P, (F G)[n])` vanishes for all large `n`. -/
theorem isPerfect_obj_of_adjunction (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k)) [IsProper f]
    [IsProper g] {L : BoundedCoherentDerived Y ⥤ BoundedCoherentDerived X}
    {F : BoundedCoherentDerived X ⥤ BoundedCoherentDerived Y} [F.CommShift ℤ] (adj : L ⊣ F)
    (P : BoundedCoherentDerived Y) (hP : RingedSpace.IsPerfect (X := Y.toRingedSpace) P.obj) :
    RingedSpace.IsPerfect (X := X.toRingedSpace) (L.obj P).obj := by
  refine (isPerfect_iff_forall_hom_shift f (L.obj P).property).2 fun G hG ↦ ?_
  let G' : BoundedCoherentDerived X := ⟨G, hG⟩
  obtain ⟨n₀, hn₀⟩ := exists_forall_subsingleton_hom_shift_of_isPerfect g hP (F.obj G').property
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have := hn₀ n hn
  exact ((boundedCoherentHomShiftEquiv (L.obj P) G' n).symm.trans ((adj.homEquiv P _).trans
    (((F.commShiftIso n).app G').homToEquiv.trans
      (boundedCoherentHomShiftEquiv P (F.obj G') n)))).subsingleton

/-- **Equivalences preserve and reflect perfect complexes**: for `X` and `Y` proper over a field and
an equivalence `D^b_coh(X) ≌ D^b_coh(Y)` commuting with shifts, `E` is perfect if and only if its
image is. -/
theorem isPerfect_obj_iff_of_isEquivalence (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [IsProper f] [IsProper g] (e : BoundedCoherentDerived X ≌ BoundedCoherentDerived Y)
    [e.functor.CommShift ℤ] (E : BoundedCoherentDerived X) :
    RingedSpace.IsPerfect (X := Y.toRingedSpace) (e.functor.obj E).obj ↔
      RingedSpace.IsPerfect (X := X.toRingedSpace) E.obj := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := isPerfect_obj_of_adjunction f g e.symm.toAdjunction (e.functor.obj E) h
    exact @DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso X.toRingedSpace
      (HasDerivedCategory.standard _) (e.inverse.obj (e.functor.obj E)).obj E.obj
      ((boundedCoherentDerived X).ι.mapIso (e.unitIso.app E).symm) h'
  · have := e.commShiftInverse ℤ
    exact isPerfect_obj_of_adjunction g f e.toAdjunction E h

end AlgebraicGeometry.Scheme.Modules
