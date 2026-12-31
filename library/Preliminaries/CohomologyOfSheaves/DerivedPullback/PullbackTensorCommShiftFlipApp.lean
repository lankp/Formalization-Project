/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackTensorCommShiftFlipApp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorCommShiftComparisons
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorCommShiftOnKFlat

/-!
# The morphism from the derived to the total tensor product commutes with the shifts

Let `(Z, O_Z)` be a ringed space. For complexes `K` and `L` of `O_Z`-modules, the morphism
`K ⊗^L L ⟶ Tot(K ⊗ L)` commutes with the shifts in both variables. For K-flat complexes it is an
isomorphism of bifunctors for which this is known, and the general case follows by K-flat
resolutions.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.commShift_flipApp_of_kFlat`: the statement in the first
  variable, on K-flat complexes.
* `DCAG.Cohomology.DerivedPullbackTensor.derivedToTensorCommShift₂`: the statement.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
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

attribute [local instance] derivedTensorCommShift₂Int
  curriedComplexesDerivedTensorCommShift₂Int curriedComplexesTotalCommShift₂Int
  curryComplexesDerivedTensorCommShift₂Int curryComplexesTotalCommShift₂Int

attribute [local instance] kFlatQOn_isLocalization kFlatQLeftOn_isLocalization
attribute [local instance] kFlatToLeftOnCommShift

/-- A composite of four morphisms and a composite of two, with the identities given by a lift to a
full subcategory, reduce to a composite of two. -/
private theorem chainFourLiftCompEq {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (P : ObjectProperty D) (F : C ⥤ D) (hF : ∀ X, P (F.obj X)) (G G' : D ⥤ E) (X : C)
    {W : E} (v v' : W ⟶ G.obj (F.obj X))
    (w : G.obj ((P.lift F hF ⋙ P.ι).obj X) ⟶ G'.obj ((P.lift F hF ⋙ P.ι).obj X))
    (w' : G.obj (F.obj X) ⟶ G'.obj (F.obj X)) (hv : v = v') (hw : w = w') :
    (𝟙 W ≫ v ≫ 𝟙 (G.obj (F.obj X)) ≫ G.map ((P.liftCompιIso F hF).inv.app X)) ≫
        w ≫ G'.map ((P.liftCompιIso F hF).hom.app X) = v' ≫ w' := by
  have h : G.map ((P.liftCompιIso F hF).inv.app X) = 𝟙 (G.obj (F.obj X)) := G.map_id _
  have h' : G'.map ((P.liftCompιIso F hF).hom.app X) = 𝟙 (G'.obj (F.obj X)) := G'.map_id _
  rw [h, h', hv, hw]
  simp

variable (Z : RingedSpace.{u, u})
  [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

variable (P : (kFlatComplexesOn Z).FullSubcategory)

/-- The transformation `thetaFirst` is the composite of its two parts. -/
theorem thetaFirst_def : thetaFirst Z P = thetaFirstLegOne Z P ≫ thetaFirstLegTwo Z P := rfl

/-- At a K-flat complex `K`, the transformation `thetaFirst` is the comparison
`K ⊗^L P ⟶ Tot(K ⊗ P)` of K-flat complexes, under the isomorphism of the two forms of the derived
tensor product. -/
theorem thetaFirst_app (K : (kFlatComplexesOn Z).FullSubcategory) :
    (thetaFirst Z P).app K =
      (((derivedTensorIsoOn Z).app
            (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj K))).app
          (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj P))).inv ≫
        (CochainComplex.KFlatBifunctor.comparison (tensorOn Z)
          ((kFlatComplexesOn Z).ι.obj K) ((kFlatComplexesOn Z).ι.obj P)
          (DCAG.DerivedTensor.RingedSite.kFlatLeft_of_kFlat Z.sheaf K.2) P.2).hom :=
  (congrArg (fun t ↦ t.app K) (thetaFirst_def Z P)).trans
    ((NatTrans.comp_app (thetaFirstLegOne Z P) (thetaFirstLegTwo Z P) K).trans
      ((congrArg₂ (fun x y ↦ x ≫ y) (thetaFirstLegOne_app_factors Z P K)
          (thetaFirstLegTwo_app Z P K)).trans
        (chainFourLiftCompEq
          (CochainComplex.KFlatBifunctor.kFlatComplexesLeft (tensorOn Z))
          (kFlatComplexesOn Z).ι
          (fun P ↦ DCAG.DerivedTensor.RingedSite.kFlatLeft_of_kFlat Z.sheaf P.2)
          (DerivedCategory.Q ⋙
            (CochainComplex.KFlatBifunctor.derivedBifunctor (tensorOn Z)).flip.obj
              (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj P)))
          ((CochainComplex.KFlatBifunctor.totalBifunctor (tensorOn Z)).flip.obj
            ((kFlatComplexesOn Z).ι.obj P) ⋙ DerivedCategory.Q) K _ _ _ _
          (derivedTensorFlipIsoOn_inv_app Z
            (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj P))
            (DerivedCategory.Q.obj ((kFlatComplexesOn Z).ι.obj K)))
          (CochainComplex.KFlatBifunctor.comparisonFirst_hom_app (tensorOn Z)
            ((kFlatComplexesOn Z).ι.obj P) P.2 ((kFlatToLeftOn Z).obj K)))))

/-- On K-flat complexes, the morphism `K ⊗^L P ⟶ Tot(K ⊗ P)`, natural in `K`, is `thetaFirst` up to
the isomorphisms `sourceFirstIso` and `targetFirstIso`. -/
theorem thetaFirst_eq :
    Functor.whiskerLeft (kFlatComplexesOn Z).ι
        ((Functor.curry.map (derivedToTensorNatTrans Z)).flipApp
          ((kFlatComplexesOn Z).ι.obj P)) =
      (sourceFirstIso Z P).hom ≫ thetaFirst Z P ≫ (targetFirstIso Z P).inv :=
  NatTrans.ext (funext fun K ↦
    ((whiskerLeft_curry_flipApp Z P K).trans
        (derivedToTensorNatTrans_app_eq_comparison Z ((kFlatComplexesOn Z).ι.obj K)
          ((kFlatComplexesOn Z).ι.obj P) K.2 P.2)).trans
      (((conjFirst_app_factors Z P K).trans
          ((Category.id_comp _).trans (Category.comp_id _))).trans
        (thetaFirst_app Z P K)).symm)

/-- Let `P` be a K-flat complex. The morphism `K ⊗^L P ⟶ Tot(K ⊗ P)`, for K-flat complexes `K`,
commutes with the shift. -/
theorem commShift_flipApp_of_kFlat :
    NatTrans.CommShift (Functor.whiskerLeft (kFlatComplexesOn Z).ι
      ((Functor.curry.map (derivedToTensorNatTrans Z)).flipApp
        ((kFlatComplexesOn Z).ι.obj P))) ℤ := by
  have := sourceFirstIso_commShift Z P
  have := targetFirstIso_commShift Z P
  have := thetaFirst_commShift Z P
  exact NatTrans.commShift_of_eq_conj (sourceFirstIso Z P) (targetFirstIso Z P)
    (thetaFirst Z P) (thetaFirst_eq Z P)

/-- For each complex `X₁`, the morphism `X₁ ⊗^L L ⟶ Tot(X₁ ⊗ L)`, natural in `L`, commutes with the
shift. -/
theorem commShift_app_of_kFlatResolution
    (X₁ : CochainComplex (Modules Z) ℤ) :
    letI := curryComplexesDerivedTensorCommShift₂Int Z
    letI := curryComplexesTotalCommShift₂Int Z
    NatTrans.CommShift ((Functor.curry.map (derivedToTensorNatTrans Z)).app X₁) ℤ := by
  let := curryComplexesDerivedTensorCommShift₂Int Z
  let := curryComplexesTotalCommShift₂Int Z
  obtain ⟨P₁, p₁, hp₁, -⟩ := exists_resolution_isIso_map Z 0 X₁
  refine NatTrans.CommShift₂.commShift_app_of_isIso_map _ _ p₁ ?_
  refine NatTrans.commShift_of_whiskerLeft_of_resolution (kFlatComplexesOn Z).ι _
    (fun a X₂ ↦ ?_) (commShift_app_of_kFlat Z P₁)
  obtain ⟨P₂, p₂, -, hp₂⟩ := exists_resolution_isIso_flip_map Z a X₂
  exact ⟨P₂, p₂, inferInstanceAs (IsIso
    (((Functor.curry.obj (DerivedCategory.Q.prod DerivedCategory.Q ⋙ Functor.uncurry.obj
      (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf))).flip.map
        ((shiftFunctor (CochainComplex (Modules Z) ℤ) a).map p₂)).app
          ((kFlatComplexesOn Z).ι.obj P₁)))⟩

/-- For each complex `X₂`, the morphism `K ⊗^L X₂ ⟶ Tot(K ⊗ X₂)`, natural in `K`, commutes with the
shift. -/
theorem commShift_flipApp_of_kFlatResolution
    (X₂ : CochainComplex (Modules Z) ℤ) :
    letI := curryComplexesDerivedTensorCommShift₂Int Z
    letI := curryComplexesTotalCommShift₂Int Z
    NatTrans.CommShift ((Functor.curry.map (derivedToTensorNatTrans Z)).flipApp X₂) ℤ := by
  let := curryComplexesDerivedTensorCommShift₂Int Z
  let := curryComplexesTotalCommShift₂Int Z
  obtain ⟨P₂, p₂, hp₂, -⟩ := exists_resolution_isIso_flip_map Z 0 X₂
  refine NatTrans.CommShift₂.commShift_flipApp_of_isIso_map _ _ p₂ ?_
  refine NatTrans.commShift_of_whiskerLeft_of_resolution (kFlatComplexesOn Z).ι _
    (fun a X₁ ↦ ?_) (commShift_flipApp_of_kFlat Z P₂)
  obtain ⟨P₁, p₁, -, hp₁⟩ := exists_resolution_isIso_map Z a X₁
  exact ⟨P₁, p₁, inferInstanceAs (IsIso
    (((Functor.curry.obj (DerivedCategory.Q.prod DerivedCategory.Q ⋙ Functor.uncurry.obj
      (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf))).map
        ((shiftFunctor (CochainComplex (Modules Z) ℤ) a).map p₁)).app
          ((kFlatComplexesOn Z).ι.obj P₂)))⟩

/-- For complexes `K` and `L` of modules on a ringed space, the morphism `K ⊗^L L ⟶ Tot(K ⊗ L)`
commutes with the shifts in both variables. -/
theorem derivedToTensorCommShift₂ :
    DerivedToTensorCommShift₂ Z :=
  let := curryComplexesDerivedTensorCommShift₂Int Z
  let := curryComplexesTotalCommShift₂Int Z
  { commShift_app := commShift_app_of_kFlatResolution Z
    commShift_flipApp := commShift_flipApp_of_kFlatResolution Z }

end DCAG.Cohomology.DerivedPullbackTensor

end
