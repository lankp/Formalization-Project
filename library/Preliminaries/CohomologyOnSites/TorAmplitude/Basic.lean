/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TorAmplitude/DirectSummands.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/TorAmplitude/DistinguishedTriangles.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/TorAmplitude/IndependenceOfDerivedTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; three files in one; the triangle
for the tor-amplitude in `[a, ∞)`; docstrings.
-/
module

public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.OnARingedSpace
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.CohomologyOnSites.TorAmplitude.Defs
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
import Preliminaries.Tags.StacksAttribute

/-!
# Tor-amplitude of direct summands and in triangles

Let `(C, O)` be a ringed site. A direct summand of an object of `D(O)` with tor-amplitude in
`[a, b]` has it too, and the tor-amplitudes of two objects of a distinguished triangle bound that of
the third. The tor-amplitude does not depend on the choice of the derived tensor product.

## Main results

* `DCAG.SheafOfModules.DerivedTensorProduct.hasTorAmplitude_of_retract`
* `DCAG.SheafOfModules.DerivedTensorProduct.hasTorAmplitude_obj₁`: the tor-amplitude of the first
  term of a distinguished triangle, from those of the other two ([Stacks, Tag 08G2], part (3)).
* `DCAG.SheafOfModules.DerivedTensorProduct.hasTorAmplitude_congr`: the choice of the derived tensor
  product.

## References

* [Stacks Project, Tag 08G2](https://stacks.math.columbia.edu/tag/08G2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

universe u v w d c

namespace DCAG.Cohomology.TorAmplitude

/-- If a functor maps `B` to a zero object, then it maps every retract of `B` to a zero object. -/
theorem isZero_obj_of_retract {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms D]
    (F : C ⥤ D) {A B : C} (i : A ⟶ B) (r : B ⟶ A) (hir : i ≫ r = 𝟙 A) (hB : IsZero (F.obj B)) :
    IsZero (F.obj A) := by
  rw [IsZero.iff_id_eq_zero, ← F.map_id, ← hir, F.map_comp, hB.eq_zero_of_tgt (F.map i), zero_comp]

end DCAG.Cohomology.TorAmplitude

namespace DCAG.SheafOfModules.DerivedTensorProduct

section

variable {X : RingedSite.{u, v, w}} [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasDerivedCategory.{d} (RingedSite.Modules.{u, v, w} X)]
  [(sheafTensor.{u, v, w, w, w} X.O).Additive]
  [∀ M, ((sheafTensor.{u, v, w, w, w} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor X.O) (ComplexShape.up ℤ)]

variable (T : DerivedTensorProduct.{u, v, w, d} X)

/-- A direct summand of an object with tor-amplitude in `[a, b]` has tor-amplitude in `[a, b]`. -/
theorem hasTorAmplitude_of_retract {M K : RingedSite.DerivedModules.{u, v, w, d} X}
    (i : M ⟶ K) (r : K ⟶ M) (hir : i ≫ r = 𝟙 M) (a b : ℤ)
    (h : HasTorAmplitude T K a b) : HasTorAmplitude T M a b := fun F j hj ↦
  DCAG.Cohomology.TorAmplitude.isZero_obj_of_retract
    (T.tensorModule F ⋙ DerivedCategory.homologyFunctor (RingedSite.Modules.{u, v, w} X) j)
    i r hir (h F j hj)

/-- **Tag 08G2, part (3).** Let `K ⟶ L ⟶ M ⟶ K[1]` be a distinguished triangle. If the tor-amplitude
of `L` lies in `[a + 1, b + 1]` and that of `M` in `[a, b]`, then that of `K` lies in
`[a + 1, b + 1]`. -/
@[stacks 08G2 "(3)"]
theorem hasTorAmplitude_obj₁
    (tri : Triangle (RingedSite.DerivedModules.{u, v, w, d} X))
    (htri : tri ∈ distinguishedTriangles) (a b : ℤ)
    (hL : HasTorAmplitude T tri.obj₂ (a + 1) (b + 1)) (hM : HasTorAmplitude T tri.obj₃ a b) :
    HasTorAmplitude T tri.obj₁ (a + 1) (b + 1) := by
  rw [hasTorAmplitude_iff_lt_or_lt] at hL hM ⊢
  exact fun F i hi ↦ ((DerivedCategory.homologyFunctor (RingedSite.Modules.{u, v, w} X)
    0).homologySequence_exact₁ _ ((T.tensorModule F).map_distinguished tri htri) (i - 1) i
      (by lia)).isZero_X₂ ((hM F (i - 1) (by lia)).eq_of_src _ _) ((hL F i hi).eq_of_tgt _ _)

/-- Let `K ⟶ L ⟶ M ⟶ K[1]` be a distinguished triangle. If the tor-amplitude of `K` lies in
`[a + 1, ∞)` and that of `L` in `[a, ∞)`, then that of `M` lies in `[a, ∞)`. -/
theorem hasTorAmplitudeGE_obj₃
    (tri : Triangle (RingedSite.DerivedModules.{u, v, w, d} X))
    (htri : tri ∈ distinguishedTriangles) (a : ℤ)
    (hK : HasTorAmplitudeGE T tri.obj₁ (a + 1)) (hL : HasTorAmplitudeGE T tri.obj₂ a) :
    HasTorAmplitudeGE T tri.obj₃ a := fun F i hi ↦
  ((DerivedCategory.homologyFunctor (RingedSite.Modules.{u, v, w} X)
    0).homologySequence_exact₃ _ ((T.tensorModule F).map_distinguished tri htri) i (i + 1)
      rfl).isZero_X₂ ((hL F i hi).eq_of_src _ _) ((hK F (i + 1) (by lia)).eq_of_tgt _ _)

end

section

variable {X : RingedSite.{c, u, u}} [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (RingedSite.Modules.{c, u, u} X)]
  [(sheafTensor.{c, u, u, u, u} X.O).Additive]
  [∀ M, ((sheafTensor.{c, u, u, u, u} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{c, u, u} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor X.O) (ComplexShape.up ℤ)]

/-- Two derived tensor products agree on `E ⊗^L F` for a module `F`. -/
theorem nonempty_tensorSingleIso (T T' : DerivedTensorProduct.{c, u, u, d} X)
    (E : RingedSite.DerivedModules.{c, u, u, d} X) (F : RingedSite.Modules.{c, u, u} X) :
    Nonempty ((T.tensor.obj E).obj
        ((DerivedCategory.singleFunctor (RingedSite.Modules.{c, u, u} X) 0).obj F) ≅
      (T'.tensor.obj E).obj
        ((DerivedCategory.singleFunctor (RingedSite.Modules.{c, u, u} X) 0).obj F)) := by
  obtain ⟨P, p, hP, hp⟩ := exists_kFlat_quasiIso X (DerivedCategory.Q.objPreimage E)
  have : IsIso (DerivedCategory.Q.map p) := (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := p)).2 hp
  let e : DerivedCategory.Q.obj P ≅ E :=
    asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso E
  let s := (DerivedCategory.singleFunctorIsoCompQ (RingedSite.Modules.{c, u, u} X) 0).app F
  exact ⟨(T.tensor.mapIso e.symm).app _ ≪≫ (T.tensor.obj _).mapIso s ≪≫
    T.comparisonLeft _ _ hP ≪≫ (T'.comparisonLeft _ _ hP).symm ≪≫
    (T'.tensor.obj _).mapIso s.symm ≪≫ (T'.tensor.mapIso e).app _⟩

/-- The tor-amplitude does not depend on the choice of the derived tensor product. -/
theorem hasTorAmplitude_congr (T T' : DerivedTensorProduct.{c, u, u, d} X)
    (E : RingedSite.DerivedModules.{c, u, u, d} X) (a b : ℤ) :
    HasTorAmplitude T E a b ↔ HasTorAmplitude T' E a b := by
  suffices key : ∀ T T' : DerivedTensorProduct.{c, u, u, d} X,
      HasTorAmplitude T E a b → HasTorAmplitude T' E a b from ⟨key T T', key T' T⟩
  intro T T' h F i hi
  obtain ⟨e⟩ := nonempty_tensorSingleIso T T' E F
  exact (h F i hi).of_iso
    ((DerivedCategory.homologyFunctor (RingedSite.Modules.{c, u, u} X) i).mapIso e).symm

end

end DCAG.SheafOfModules.DerivedTensorProduct

end
