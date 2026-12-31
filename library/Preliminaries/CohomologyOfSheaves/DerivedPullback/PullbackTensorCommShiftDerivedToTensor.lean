/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/
PullbackTensorCommShiftDerivedToTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorCommShiftComplexBifunctors

/-!
# K-flat resolutions and the derived tensor product of complexes

Let `(Z, O_Z)` be a ringed space. Every complex of `O_Z`-modules has a K-flat resolution, and the
derived tensor product inverts it in each variable.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackTensor.kFlatComplexesOn`: the K-flat complexes of `O_Z`-modules.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.exists_kFlatComplex_resolution`: the existence of K-flat
  resolutions.
* `DCAG.Cohomology.DerivedPullbackTensor.exists_resolution_isIso_map`,
  `DCAG.Cohomology.DerivedPullbackTensor.exists_resolution_isIso_flip_map`: the derived tensor
  product inverts a K-flat resolution and its shifts.

## References

* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.DerivedPullbackTensor

universe u

attribute [local instance] HasDerivedCategory.standard

open AlgebraicGeometry.RingedSpace.KFlatDerivedPullback (Modules)

attribute [local implicit_reducible] structureSheafRing
  DCAG.KFlat.modulePullback

variable (Z : RingedSpace.{u, u})
  [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-! ### The K-flat cochain complexes of `O_Z`-modules -/

/-- The K-flat complexes of `O_Z`-modules. It is reducible since it only abbreviates
`kFlatComplexes` for the tensor product. -/
abbrev kFlatComplexesOn : ObjectProperty (CochainComplex (Modules Z) ℤ) :=
  CochainComplex.KFlatBifunctor.kFlatComplexes
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)

/-- Every complex of `O_Z`-modules is the target of a quasi-isomorphism from a K-flat complex. -/
theorem exists_kFlatComplex_resolution (G : CochainComplex (Modules Z) ℤ) :
    ∃ (P : (kFlatComplexesOn Z).FullSubcategory) (p : (kFlatComplexesOn Z).ι.obj P ⟶ G),
      IsIso (DerivedCategory.Q.map p) := by
  obtain ⟨P, p, hP, hp⟩ := DCAG.DerivedTensor.RingedSite.exists_kFlat_quasiIso Z.sheaf G
  refine ⟨⟨P, hP⟩, p, ?_⟩
  rwa [DerivedCategory.isIso_Q_map_iff_quasiIso]

/-! ### The source bifunctor inverts the resolutions -/

/-- The derived tensor product, as a bifunctor on complexes, inverts the quasi-isomorphisms of the
first variable. -/
theorem isIso_curryComplexesDerivedTensor_map
    {K K' : CochainComplex (Modules Z) ℤ} (p : K ⟶ K') (hp : IsIso (DerivedCategory.Q.map p)) :
    IsIso ((Functor.curry.obj (DerivedCategory.Q.prod DerivedCategory.Q ⋙ Functor.uncurry.obj
      (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf))).map p) := by
  refine (NatIso.isIso_map_iff (curryComplexesDerivedTensorIso Z) p).1 ?_
  exact inferInstanceAs (IsIso
    ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf ⋙
      (Functor.whiskeringLeft _ (DerivedCategory (Modules Z))
        (DerivedCategory (Modules Z))).obj DerivedCategory.Q).map (DerivedCategory.Q.map p)))

/-- The derived tensor product, as a bifunctor on complexes, inverts the quasi-isomorphisms of the
second variable. -/
theorem isIso_curryComplexesDerivedTensor_flip_map
    {L L' : CochainComplex (Modules Z) ℤ} (p : L ⟶ L') (hp : IsIso (DerivedCategory.Q.map p)) :
    IsIso ((Functor.curry.obj (DerivedCategory.Q.prod DerivedCategory.Q ⋙ Functor.uncurry.obj
      (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf))).flip.map p) := by
  refine (NatIso.isIso_map_iff
    ((flipFunctor _ _ _).mapIso (curryComplexesDerivedTensorIso Z)) p).1 ?_
  have : ∀ K : CochainComplex (Modules Z) ℤ,
      IsIso ((((flipFunctor (CochainComplex (Modules Z) ℤ) (CochainComplex (Modules Z) ℤ)
        (DerivedCategory (Modules Z))).obj
          (curriedComplexesDerivedTensor Z)).map p).app K) := fun K ↦
    inferInstanceAs (IsIso
      (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf).obj
        (DerivedCategory.Q.obj K)).map (DerivedCategory.Q.map p)))
  exact NatIso.isIso_of_isIso_app _

/-! ### K-flat resolutions that the derived tensor product inverts -/

/-- A functor inverting the morphisms inverted by `DerivedCategory.Q` inverts, for each complex,
a K-flat resolution and its shift by `a`. -/
private theorem exists_resolution_isIso_map_of_inverts {D : Type*} [Category D]
    (F : CochainComplex (Modules Z) ℤ ⥤ D)
    (hF : ∀ {K K' : CochainComplex (Modules Z) ℤ} (p : K ⟶ K'),
      IsIso (DerivedCategory.Q.map p) → IsIso (F.map p))
    (a : ℤ) (X : CochainComplex (Modules Z) ℤ) :
    ∃ (P : (kFlatComplexesOn Z).FullSubcategory) (p : (kFlatComplexesOn Z).ι.obj P ⟶ X),
      IsIso (F.map p) ∧ IsIso (F.map ((shiftFunctor (CochainComplex (Modules Z) ℤ) a).map p)) := by
  obtain ⟨P, p, hp⟩ := exists_kFlatComplex_resolution Z X
  exact ⟨P, p, hF p hp, hF _ (NatTrans.isIso_map_shiftFunctor_map (F := DerivedCategory.Q) p a)⟩

/-- Every cochain complex `X₁` receives a morphism `p` from a K-flat complex such that the
source bifunctor of `derivedToTensorNatTrans Z`, curried, inverts `p` and its shift by `a` in the
first variable. -/
theorem exists_resolution_isIso_map (a : ℤ) (X₁ : CochainComplex (Modules Z) ℤ) :
    ∃ (P : (kFlatComplexesOn Z).FullSubcategory) (p : (kFlatComplexesOn Z).ι.obj P ⟶ X₁),
      IsIso ((Functor.curry.obj (DerivedCategory.Q.prod DerivedCategory.Q ⋙ Functor.uncurry.obj
          (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf))).map p) ∧
        IsIso ((Functor.curry.obj (DerivedCategory.Q.prod DerivedCategory.Q ⋙ Functor.uncurry.obj
          (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf))).map
            ((shiftFunctor (CochainComplex (Modules Z) ℤ) a).map p)) := by
  exact exists_resolution_isIso_map_of_inverts Z _
    (isIso_curryComplexesDerivedTensor_map Z) a X₁

/-- Every cochain complex `X₂` receives a morphism `p` from a K-flat complex such that the
source bifunctor of `derivedToTensorNatTrans Z`, curried, inverts `p` and its shift by `a` in the
second variable. -/
theorem exists_resolution_isIso_flip_map (a : ℤ) (X₂ : CochainComplex (Modules Z) ℤ) :
    ∃ (P : (kFlatComplexesOn Z).FullSubcategory) (p : (kFlatComplexesOn Z).ι.obj P ⟶ X₂),
      IsIso ((Functor.curry.obj (DerivedCategory.Q.prod DerivedCategory.Q ⋙ Functor.uncurry.obj
          (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf))).flip.map p) ∧
        IsIso ((Functor.curry.obj (DerivedCategory.Q.prod DerivedCategory.Q ⋙ Functor.uncurry.obj
          (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf))).flip.map
            ((shiftFunctor (CochainComplex (Modules Z) ℤ) a).map p)) := by
  exact exists_resolution_isIso_map_of_inverts Z _
    (isIso_curryComplexesDerivedTensor_flip_map Z) a X₂

end DCAG.Cohomology.DerivedPullbackTensor

end
