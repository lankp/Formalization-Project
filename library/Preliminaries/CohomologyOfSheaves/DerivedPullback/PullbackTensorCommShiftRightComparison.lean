/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackTensorCommShiftRightComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Shift.CommShiftTwoDataTransport
public import Preliminaries.Categories.Shift.CommShiftTwoInv
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorCommShiftAssemblyFlip
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TotalComplexTransportShift

/-!
# The second comparison commutes with the shifts

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. The morphism
`Lf^* K ⊗^L Lf^* L ⟶ f^* Tot(K ⊗ L)`, for complexes `K` and `L` of `O_Y`-modules, commutes with the
shifts in both variables. It is a composite of the comparisons of `Lf^*` with `f^*`, the morphism
`f^* K ⊗^L f^* L ⟶ Tot(f^* K ⊗ f^* L)` and the isomorphism `Tot(f^* K ⊗ f^* L) ≅ f^* Tot(K ⊗ L)`.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackTensor.pullbackTensorComplexBifunctorIso`: the isomorphism
  `f^* Tot(K ⊗ L) ≅ Tot(f^* K ⊗ f^* L)` of bifunctors.
* `DCAG.Cohomology.DerivedPullbackTensor.rightComparisonPinnedApp`,
  `DCAG.Cohomology.DerivedPullbackTensor.rightComparisonPinnedFlipApp`: the comparison, natural in
  the second and in the first variable, as a composite.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.rightComparisonCommShift₂`: the commutation with the
  shifts.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.DerivedPullbackTensor

universe u

attribute [local instance] HasDerivedCategory.standard

open AlgebraicGeometry.RingedSpace.KFlatDerivedPullback (Modules)
open DCAG.Cohomology.KFlatDerivedPullback (derivedPullback_commShift)
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

attribute [local implicit_reducible] structureSheafRing
  DCAG.KFlat.modulePullback TopCat.Sheaf CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf DCAG.SheafOfModules.Tensor.ringSheaf

attribute [local instance] modulePullback_preservesAntidiagonalCoproducts

/-- A composite of three morphisms with identities in between, for equal second and third
morphisms. -/
theorem id_paste₄ {D : Type*} [Category D] {A B C E : D} (g : A ⟶ B) {d d' : B ⟶ C}
    {r r' : C ⟶ E} (hd : d = d') (hr : r = r') :
    𝟙 A ≫ g ≫ 𝟙 B ≫ d ≫ 𝟙 C ≫ r ≫ 𝟙 E = g ≫ d' ≫ r' := by
  rw [hd, hr]
  simp

/-- A morphism is its composite with the identities of its source and target. -/
theorem id_wrap {D : Type*} [Category D] {A B : D} (x : A ⟶ B) : x = 𝟙 A ≫ x ≫ 𝟙 B := by
  simp

/-- A transformation whose conjugate by two isomorphisms is shift-compatible is shift-compatible,
for the shift data transported along the isomorphisms. -/
private theorem commShift_of_eq_inv_comp_comp_hom {C D : Type*} [Category C] [Category D]
    [HasShift C ℤ] [HasShift D ℤ] {F G F' G' : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ]
    (e : F ≅ F') (e' : G ≅ G') {θ : F ⟶ G} {η : F' ⟶ G'} [NatTrans.CommShift θ ℤ]
    (h : θ = e.hom ≫ η ≫ e'.inv) :
    letI := Functor.CommShift.ofIso e ℤ
    letI := Functor.CommShift.ofIso e' ℤ
    NatTrans.CommShift η ℤ := by
  let := Functor.CommShift.ofIso e ℤ
  let := Functor.CommShift.ofIso e' ℤ
  let := Functor.CommShift.ofIso_compatibility e ℤ
  let := Functor.CommShift.ofIso_compatibility e' ℤ
  exact NatTrans.commShift_of_eq (eq_inv_comp_comp_hom e e' h)

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-! ### The comparison of total tensor products as an isomorphism of bifunctors -/

/-- The isomorphism `f^* Tot(K ⊗ L) ≅ Tot(f^* K ⊗ f^* L)` of bifunctors on complexes of
`O_Y`-modules. -/
def pullbackTensorComplexBifunctorIso :
    tensorComplexBifunctorOn Y ⋙
        (Functor.whiskeringRight _ _ _).obj (pullbackComplex f) ≅
      pullbackComplex f ⋙ (tensorComplexBifunctorOn X ⋙
        (Functor.whiskeringLeft _ _ _).obj (pullbackComplex f)) :=
  Functor.mapBifunctorTotalBifunctorIso
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf)
    (DCAG.KFlat.modulePullback f) (DCAG.KFlat.modulePullback f)
    (DCAG.KFlat.modulePullback f) (comparisonAppIso f)
    (fun {_ _} w B ↦ comparisonAppIso_naturality_left f w B)
    (fun A {_ _} w ↦ comparisonAppIso_naturality_right f A w)

/-- The components of `pullbackTensorComplexBifunctorIso` are those of
`pullbackTensorComplexNatIso`. -/
theorem pullbackTensorComplexBifunctorIso_inv_app_app
    (K L : CochainComplex (Modules Y) ℤ) :
    ((pullbackTensorComplexBifunctorIso f).inv.app K).app L =
      (pullbackTensorComplexNatIso f).inv.app (K, L) :=
  Functor.mapBifunctorTotalBifunctorIso_inv_app_app
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf)
    (DCAG.KFlat.modulePullback f) (DCAG.KFlat.modulePullback f)
    (DCAG.KFlat.modulePullback f) (comparisonAppIso f)
    (fun {_ _} w B ↦ comparisonAppIso_naturality_left f w B)
    (fun A {_ _} w ↦ comparisonAppIso_naturality_right f A w) K L

/-- The inverse of `pullbackTensorComplexBifunctorIso` commutes with the shifts in both
variables. -/
theorem pullbackTensorComplexBifunctorIso_inv_commShift₂ :
    NatTrans.CommShift₂Int (pullbackTensorComplexBifunctorIso f).inv := by
  unfold pullbackTensorComplexBifunctorIso
  exact NatTrans.CommShift₂.of_iso_invInt _

/-! ### The second comparison in the second variable -/

section SecondVariable

variable (K : CochainComplex (Modules Y) ℤ)

/-- The morphism `Lf^* K ⊗^L Lf^* L ⟶ f^* Tot(K ⊗ L)`, natural in the complex `L`, as a composite of
transformations. -/
def rightComparisonPinnedApp :
    (curriedComplexesTensorOfPullbacks f).obj K ⟶ (curriedComplexesTotalPullback f).obj K :=
  (Functor.associator DerivedCategory.Q (derivedPullback f)
      ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).obj
        ((derivedPullback f).obj (DerivedCategory.Q.obj K)))).inv ≫
    (Functor.whiskerLeft (DerivedCategory.Q ⋙ derivedPullback f)
        ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).map
          ((derivedPullbackNatTrans f).app K)) ≫
      Functor.whiskerRight (derivedPullbackNatTrans f)
        ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).obj
          (DerivedCategory.Q.obj ((pullbackComplex f).obj K)))) ≫
    (Functor.associator (pullbackComplex f) DerivedCategory.Q
        ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).obj
          (DerivedCategory.Q.obj ((pullbackComplex f).obj K)))).hom ≫
    Functor.whiskerLeft (pullbackComplex f)
        (derivedToTensorPinnedApp X ((pullbackComplex f).obj K)) ≫
    (Functor.associator (pullbackComplex f)
        ((tensorComplexBifunctorOn X).obj ((pullbackComplex f).obj K)) DerivedCategory.Q).inv ≫
    Functor.whiskerRight ((pullbackTensorComplexBifunctorIso f).inv.app K) DerivedCategory.Q ≫
    (Functor.associator ((tensorComplexBifunctorOn Y).obj K) (pullbackComplex f)
        DerivedCategory.Q).hom

/-- The transformation `rightComparisonPinnedApp` commutes with the shift. -/
theorem rightComparisonPinnedApp_commShift :
    (letI := curriedComplexesTensorOfPullbacksCommShift₂Int f
    letI := curriedComplexesTotalPullbackCommShift₂Int f
    NatTrans.CommShift (rightComparisonPinnedApp f K) ℤ) := by
  let := derivedPullback_commShift f
  let : ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).obj
      ((derivedPullback f).obj (DerivedCategory.Q.obj K))).CommShift ℤ :=
    (derivedTensorCommShift₂Int X).commShiftObj _
  let : ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).obj
      (DerivedCategory.Q.obj ((pullbackComplex f).obj K))).CommShift ℤ :=
    (derivedTensorCommShift₂Int X).commShiftObj _
  let : ((tensorComplexBifunctorOn X).obj ((pullbackComplex f).obj K)).CommShift ℤ :=
    (inferInstance : (tensorComplexBifunctorOn X).CommShift₂Int).commShiftObj _
  let : ((tensorComplexBifunctorOn Y).obj K).CommShift ℤ :=
    (inferInstance : (tensorComplexBifunctorOn Y).CommShift₂Int).commShiftObj K
  let := curriedComplexesDerivedTensorCommShift₂Int X
  let := curriedComplexesTotalCommShift₂Int X
  exact NatTrans.commShift_assocChain₄ DerivedCategory.Q (derivedPullback f)
    ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).obj
      ((derivedPullback f).obj (DerivedCategory.Q.obj K)))
    ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).obj
      (DerivedCategory.Q.obj ((pullbackComplex f).obj K)))
    (pullbackComplex f) DerivedCategory.Q
    ((tensorComplexBifunctorOn X).obj ((pullbackComplex f).obj K))
    ((tensorComplexBifunctorOn Y).obj K)
    ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).map
      ((derivedPullbackNatTrans f).app K))
    (derivedPullbackNatTrans f)
    (derivedToTensorPinnedApp X ((pullbackComplex f).obj K))
    ((pullbackTensorComplexBifunctorIso f).inv.app K)
    ((derivedTensorCommShift₂Int X).commShift_map ((derivedPullbackNatTrans f).app K))
    (derivedPullbackNatTrans_commShift f)
    (derivedToTensorPinnedApp_commShift X ((pullbackComplex f).obj K))
    ((pullbackTensorComplexBifunctorIso_inv_commShift₂ f).commShift_app K)

/-- The components of `rightComparisonPinnedApp` are those of `rightComparison`. -/
theorem rightComparisonPinnedApp_app (L : CochainComplex (Modules Y) ℤ) :
    (rightComparisonPinnedApp f K).app L = (rightComparison f).app (K, L) :=
  id_paste₄ _
    (derivedToTensorPinnedApp_app X ((pullbackComplex f).obj K) ((pullbackComplex f).obj L))
    (congrArg (fun v ↦ DerivedCategory.Q.map v)
      (pullbackTensorComplexBifunctorIso_inv_app_app f K L))

/-- The transformation `rightComparisonPinnedApp` is the comparison `rightComparison`, natural in
the second variable, under the isomorphisms of curried forms. -/
theorem rightComparisonPinnedApp_eq_curryApp :
    rightComparisonPinnedApp f K =
      ((curryComplexesTensorOfPullbacksIso f).app K).hom ≫
        (Functor.curry.map (rightComparison f)).app K ≫
          ((curryComplexesTotalPullbackIso f).app K).inv := by
  ext L
  exact (rightComparisonPinnedApp_app f K L).trans
    (id_wrap ((rightComparison f).app (K, L)))

/-- For each complex `K`, the morphism `Lf^* K ⊗^L Lf^* L ⟶ f^* Tot(K ⊗ L)`, natural in `L`,
commutes with the shift. -/
theorem rightComparisonCurryApp_commShift :
    (letI := curryComplexesTensorOfPullbacksCommShift₂Int f
    letI := curryComplexesTotalPullbackCommShift₂Int f
    NatTrans.CommShift ((Functor.curry.map (rightComparison f)).app K) ℤ) := by
  let := curryComplexesTensorOfPullbacksCommShift₂Int f
  let := curryComplexesTotalPullbackCommShift₂Int f
  let := curriedComplexesTensorOfPullbacksCommShift₂Int f
  let := curriedComplexesTotalPullbackCommShift₂Int f
  let := rightComparisonPinnedApp_commShift f K
  exact commShift_of_eq_inv_comp_comp_hom ((curryComplexesTensorOfPullbacksIso f).app K)
    ((curryComplexesTotalPullbackIso f).app K) (rightComparisonPinnedApp_eq_curryApp f K)

end SecondVariable

/-! ### The second comparison in the first variable -/

section FirstVariable

variable (L : CochainComplex (Modules Y) ℤ)

/-- The morphism `Lf^* K ⊗^L Lf^* L ⟶ f^* Tot(K ⊗ L)`, natural in the complex `K`, as a composite of
transformations. -/
def rightComparisonPinnedFlipApp :
    (curriedComplexesTensorOfPullbacks f).flip.obj L ⟶
      (curriedComplexesTotalPullback f).flip.obj L :=
  (Functor.associator DerivedCategory.Q (derivedPullback f)
      ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).flip.obj
        ((derivedPullback f).obj (DerivedCategory.Q.obj L)))).inv ≫
    (Functor.whiskerRight (derivedPullbackNatTrans f)
        ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).flip.obj
          ((derivedPullback f).obj (DerivedCategory.Q.obj L))) ≫
      Functor.whiskerLeft (pullbackComplex f ⋙ DerivedCategory.Q)
        ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).flip.map
          ((derivedPullbackNatTrans f).app L))) ≫
    (Functor.associator (pullbackComplex f) DerivedCategory.Q
        ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).flip.obj
          (DerivedCategory.Q.obj ((pullbackComplex f).obj L)))).hom ≫
    Functor.whiskerLeft (pullbackComplex f)
        (derivedToTensorPinnedFlipApp X ((pullbackComplex f).obj L)) ≫
    (Functor.associator (pullbackComplex f)
        ((tensorComplexBifunctorOn X).flip.obj ((pullbackComplex f).obj L))
        DerivedCategory.Q).inv ≫
    Functor.whiskerRight ((pullbackTensorComplexBifunctorIso f).inv.flipApp L) DerivedCategory.Q ≫
    (Functor.associator ((tensorComplexBifunctorOn Y).flip.obj L) (pullbackComplex f)
        DerivedCategory.Q).hom

/-- The transformation `rightComparisonPinnedFlipApp` commutes with the shift. -/
theorem rightComparisonPinnedFlipApp_commShift :
    (letI := curriedComplexesTensorOfPullbacksCommShift₂Int f
    letI := curriedComplexesTotalPullbackCommShift₂Int f
    NatTrans.CommShift (rightComparisonPinnedFlipApp f L) ℤ) := by
  let := derivedPullback_commShift f
  let : ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).flip.obj
      ((derivedPullback f).obj (DerivedCategory.Q.obj L))).CommShift ℤ :=
    (derivedTensorCommShift₂Int X).commShiftFlipObj _
  let : ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).flip.obj
      (DerivedCategory.Q.obj ((pullbackComplex f).obj L))).CommShift ℤ :=
    (derivedTensorCommShift₂Int X).commShiftFlipObj _
  let : ((tensorComplexBifunctorOn X).flip.obj ((pullbackComplex f).obj L)).CommShift ℤ :=
    (inferInstance : (tensorComplexBifunctorOn X).CommShift₂Int).commShiftFlipObj _
  let : ((tensorComplexBifunctorOn Y).flip.obj L).CommShift ℤ :=
    (inferInstance : (tensorComplexBifunctorOn Y).CommShift₂Int).commShiftFlipObj L
  let := curriedComplexesDerivedTensorCommShift₂Int X
  let := curriedComplexesTotalCommShift₂Int X
  exact NatTrans.commShift_assocChain₄' DerivedCategory.Q (derivedPullback f)
    ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).flip.obj
      ((derivedPullback f).obj (DerivedCategory.Q.obj L)))
    ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).flip.obj
      (DerivedCategory.Q.obj ((pullbackComplex f).obj L)))
    (pullbackComplex f) DerivedCategory.Q
    ((tensorComplexBifunctorOn X).flip.obj ((pullbackComplex f).obj L))
    ((tensorComplexBifunctorOn Y).flip.obj L)
    ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).flip.map
      ((derivedPullbackNatTrans f).app L))
    (derivedPullbackNatTrans f)
    (derivedToTensorPinnedFlipApp X ((pullbackComplex f).obj L))
    ((pullbackTensorComplexBifunctorIso f).inv.flipApp L)
    ((derivedTensorCommShift₂Int X).commShift_flip_map ((derivedPullbackNatTrans f).app L))
    (derivedPullbackNatTrans_commShift f)
    (derivedToTensorPinnedFlipApp_commShift X ((pullbackComplex f).obj L))
    ((pullbackTensorComplexBifunctorIso_inv_commShift₂ f).commShift_flipApp L)

/-- The components of `rightComparisonPinnedFlipApp` are those of `rightComparison`. -/
theorem rightComparisonPinnedFlipApp_app (K : CochainComplex (Modules Y) ℤ) :
    (rightComparisonPinnedFlipApp f L).app K = (rightComparison f).app (K, L) :=
  id_paste₄ _
    (derivedToTensorPinnedFlipApp_app X ((pullbackComplex f).obj L) ((pullbackComplex f).obj K))
    (congrArg (fun v ↦ DerivedCategory.Q.map v)
      (pullbackTensorComplexBifunctorIso_inv_app_app f K L))

/-- The transformation `rightComparisonPinnedFlipApp` is the comparison `rightComparison`, natural
in the first variable, under the isomorphisms of curried forms. -/
theorem rightComparisonPinnedFlipApp_eq_curryFlipApp :
    rightComparisonPinnedFlipApp f L =
      ((Functor.CommShift₂.flipIso (curryComplexesTensorOfPullbacksIso f)).app L).hom ≫
        (Functor.curry.map (rightComparison f)).flipApp L ≫
          ((Functor.CommShift₂.flipIso (curryComplexesTotalPullbackIso f)).app L).inv := by
  ext K
  exact (rightComparisonPinnedFlipApp_app f L K).trans
    (id_wrap ((rightComparison f).app (K, L)))

/-- For each complex `L`, the morphism `Lf^* K ⊗^L Lf^* L ⟶ f^* Tot(K ⊗ L)`, natural in `K`,
commutes with the shift. -/
theorem rightComparisonCurryFlipApp_commShift :
    (letI := curryComplexesTensorOfPullbacksCommShift₂Int f
    letI := curryComplexesTotalPullbackCommShift₂Int f
    NatTrans.CommShift ((Functor.curry.map (rightComparison f)).flipApp L) ℤ) := by
  let := curryComplexesTensorOfPullbacksCommShift₂Int f
  let := curryComplexesTotalPullbackCommShift₂Int f
  let := curriedComplexesTensorOfPullbacksCommShift₂Int f
  let := curriedComplexesTotalPullbackCommShift₂Int f
  let := rightComparisonPinnedFlipApp_commShift f L
  exact commShift_of_eq_inv_comp_comp_hom
    ((Functor.CommShift₂.flipIso (curryComplexesTensorOfPullbacksIso f)).app L)
    ((Functor.CommShift₂.flipIso (curryComplexesTotalPullbackIso f)).app L)
    (rightComparisonPinnedFlipApp_eq_curryFlipApp f L)

end FirstVariable

/-! ### The commutation with the shifts -/

/-- The morphism `Lf^* K ⊗^L Lf^* L ⟶ f^* Tot(K ⊗ L)`, for complexes `K` and `L` of `O_Y`-modules,
commutes with the shifts in both variables. -/
theorem rightComparisonCommShift₂ : RightComparisonCommShift₂ f :=
  letI := curryComplexesTensorOfPullbacksCommShift₂Int f
  letI := curryComplexesTotalPullbackCommShift₂Int f
  { commShift_app := rightComparisonCurryApp_commShift f
    commShift_flipApp := rightComparisonCurryFlipApp_commShift f }

end DCAG.Cohomology.DerivedPullbackTensor

end
