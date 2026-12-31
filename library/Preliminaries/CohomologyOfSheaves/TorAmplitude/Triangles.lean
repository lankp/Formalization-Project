/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/Triangles.lean and
StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/FlatOpcycles.lean and
StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/MiddleTwoOutOfThree.lean and
StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/DirectSummands.lean and
StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/BiproductSum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.OnARingedSpace
public import Preliminaries.CohomologyOnSites.TorAmplitude.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Tor amplitude in distinguished triangles and of direct sums

Let `K ⟶ L ⟶ M ⟶ K[1]` be a distinguished triangle of `D(O_X)` on a ringed space `X`. Bounds for the
Tor amplitude of two of the objects give one for the third. A direct sum has Tor amplitude in
`[a, b]` if and only if the summands have.

## Main results

* `DCAG.Cohomology.TorAmplitude.hasTorAmplitude_obj₁` and
  `DCAG.Cohomology.TorAmplitude.hasTorAmplitude_obj₂`: the first and the second object of a
  triangle.
* `DCAG.Cohomology.TorAmplitude.hasTorAmplitude_of_retract` and
  `DCAG.Cohomology.TorAmplitude.hasTorAmplitude_biprod`: retracts and direct sums.

## References

* [Stacks Project, Tag 08CJ](https://stacks.math.columbia.edu/tag/08CJ)
* [Stacks Project, Tag 08CK](https://stacks.math.columbia.edu/tag/08CK)
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open AlgebraicGeometry StrictlyPerfect

namespace DCAG.Cohomology.TorAmplitude

/-- A triangulated functor `G` which maps the first and the third object of a distinguished triangle
to objects without cohomology in degree `i` does the same with the second. -/
private theorem isZero_homology_obj₂ {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (G : DerivedCategory C ⥤ DerivedCategory C) (hG : G.CommShift ℤ) (hG' : G.IsTriangulated)
    (T : Triangle (DerivedCategory C)) (hT : T ∈ distinguishedTriangles) (i : ℤ)
    (h₁ : IsZero ((DerivedCategory.homologyFunctor C i).obj (G.obj T.obj₁)))
    (h₃ : IsZero ((DerivedCategory.homologyFunctor C i).obj (G.obj T.obj₃))) :
    IsZero ((DerivedCategory.homologyFunctor C i).obj (G.obj T.obj₂)) :=
  ((DerivedCategory.homologyFunctor C 0).homologySequence_exact₂ (G.mapTriangle.obj T)
    (G.map_distinguished T hT) i).isZero_X₂ (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)

universe u d d'

variable {X : RingedSpace.{u, u}} [HasDerivedCategory.{d} (OXMod.{u, u} X)]

attribute [local instance] hasDerivedCategoryModules

section Triangle

variable (T : Triangle (DerivedCategory (OXMod.{u, u} X))) (hT : T ∈ distinguishedTriangles)
  (a b : ℤ)

include hT

/-- If the second object of a distinguished triangle has Tor amplitude in `[a + 1, b + 1]` and the
third in `[a, b]`, then the first has Tor amplitude in `[a + 1, b + 1]`. -/
@[stacks 08CJ "(3)", sga "6 I 5.3" "partial", sga "6 III 3.2" "Triangulatedness clause"]
theorem hasTorAmplitude_obj₁ (hL : HasTorAmplitude X T.obj₂ (a + 1) (b + 1))
    (hM : HasTorAmplitude X T.obj₃ a b) : HasTorAmplitude X T.obj₁ (a + 1) (b + 1) :=
  DCAG.SheafOfModules.DerivedTensorProduct.hasTorAmplitude_obj₁ (derTensorSite X) T hT a b hL hM

/-- If the first and the third object of a distinguished triangle have Tor amplitude in `[a, b]`,
then so has the second. -/
@[stacks 08CJ "(2)", sga "6 I 5.3" "partial", sga "6 III 3.2" "Triangulatedness clause"]
theorem hasTorAmplitude_obj₂ (hK : HasTorAmplitude X T.obj₁ a b)
    (hM : HasTorAmplitude X T.obj₃ a b) : HasTorAmplitude X T.obj₂ a b := fun F i hi ↦
  isZero_homology_obj₂ (C := RingedSpace.KFlatDerivedPullback.Modules X) _
    ((derTensor X).commShift_left _) ((derTensor X).exact_left _) T hT i (hK F i hi) (hM F i hi)

end Triangle

section Retract

variable {A B : DerivedCategory (OXMod.{u, u} X)} (i : A ⟶ B) (r : B ⟶ A) (hir : i ≫ r = 𝟙 A)

include hir

/-- A retract of an object of Tor amplitude in `[a, b]` has Tor amplitude in `[a, b]`. -/
theorem hasTorAmplitude_of_retract (a b : ℤ) (h : HasTorAmplitude X B a b) :
    HasTorAmplitude X A a b := fun F j hj ↦
  isZero_obj_of_retract ((derTensorSite X).tensorModule F ⋙
    DerivedCategory.homologyFunctor (OXMod.{u, u} X) j) i r hir (h F j hj)

/-- A retract of an object which locally has finite Tor dimension locally has finite Tor
dimension. -/
theorem locallyHasFiniteTorDimension_of_retract
    [∀ U : Opens X.carrier, HasDerivedCategory.{d'} (OXMod.{u, u} (X.restrict U.isOpenEmbedding))]
    (h : LocallyHasFiniteTorDimension X B) : LocallyHasFiniteTorDimension X A := by
  obtain ⟨I, U, hsup, hfin⟩ := h
  refine ⟨I, U, hsup, fun k ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := hfin k
  let F := RingedSpace.derivedRestrictModules X (U k)
  exact ⟨a, b, hasTorAmplitude_of_retract (F.map i) (F.map r)
    (by rw [← F.map_comp, hir, F.map_id]) a b hab⟩

end Retract

/-- The direct sum of two objects of Tor amplitude in `[a, b]` has Tor amplitude in `[a, b]`. -/
@[stacks 08CK "from the summands to the sum"]
theorem hasTorAmplitude_biprod (a b : ℤ) (K L : DerivedCategory (OXMod.{u, u} X))
    (hK : HasTorAmplitude X K a b) (hL : HasTorAmplitude X L a b) :
    HasTorAmplitude X (K ⊞ L) a b :=
  hasTorAmplitude_obj₂ _ (binaryBiproductTriangle_distinguished K L) a b hK hL

/-- The direct sum of two objects of finite Tor dimension has finite Tor dimension. -/
theorem hasFiniteTorDimension_biprod (K L : DerivedCategory (OXMod.{u, u} X))
    (hK : HasFiniteTorDimension X K) (hL : HasFiniteTorDimension X L) :
    HasFiniteTorDimension X (K ⊞ L) := by
  obtain ⟨a, b, hab⟩ := hK
  obtain ⟨c, e, hce⟩ := hL
  exact ⟨min a c, max b e, hasTorAmplitude_biprod _ _ K L
    (hab.mono (min_le_left a c) (le_max_left b e)) (hce.mono (min_le_right a c) (le_max_right b e))⟩

/-- If a direct sum locally has finite Tor dimension, then so have both summands. -/
theorem locallyHasFiniteTorDimension_of_biprod
    [∀ U : Opens X.carrier, HasDerivedCategory.{d'} (OXMod.{u, u} (X.restrict U.isOpenEmbedding))]
    (K L : DerivedCategory (OXMod.{u, u} X)) (h : LocallyHasFiniteTorDimension X (K ⊞ L)) :
    LocallyHasFiniteTorDimension X K ∧ LocallyHasFiniteTorDimension X L :=
  ⟨locallyHasFiniteTorDimension_of_retract biprod.inl biprod.fst biprod.inl_fst h,
    locallyHasFiniteTorDimension_of_retract biprod.inr biprod.snd biprod.inr_snd h⟩

end DCAG.Cohomology.TorAmplitude

end
