/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/SliceDerivedBiduality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.Categories.Monoidal.BidualityTransfer
public import Preliminaries.CohomologyOnSites.DerivedLocality.InvertibilityOnACovering
public import Preliminaries.CohomologyOnSites.DerivedTensor.SymmetricMonoidal
public import Preliminaries.CohomologyOnSites.InternalHom.SliceDerivedSheafHomTranspose
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
import Preliminaries.CohomologyOnSites.DerivedTensor.ExtensionByZeroDerivedAdjunction
import Preliminaries.Tags.StacksAttribute

/-!
# The biduality morphism on a ringed site

Let `(C, O)` be a ringed site and `K`, `L ∈ D(O)`. The biduality morphism
`L ⟶ RSheafHom(RSheafHom(L, K), K)` corresponds to the evaluation `RSheafHom(L, K) ⊗ᴸ L ⟶ K` and the
commutativity constraint. It is an isomorphism if it is so on a covering by subobjects of the
terminal object.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedBiduality`: the biduality morphism.

## Main results

* `AlgebraicGeometry.RingedSite.derivedBiduality_spec`: its defining equation.
* `DCAG.Cohomology.SliceDerivedSheafHom.isIso_map_derivedBiduality_iff`: the restriction of the
  biduality morphism is an isomorphism if and only if the biduality morphism of the restrictions is
  one.
* `DCAG.Cohomology.SliceDerivedSheafHom.isIso_derivedBiduality_of_cover`: the property is local.

## References

* [Stacks Project, Tag 0A89](https://stacks.math.columbia.edu/tag/0A89)
* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.SheafOfModules (derivedTensorProductFunctor)
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})

/-- The object `RSheafHom(L, K)` of `D(O)`. -/
abbrev derivedDualInto (K L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)) :=
  ((derivedSheafHomBifunctor X).obj (op L)).obj K

/-- The biduality morphism `L ⟶ RSheafHom(RSheafHom(L, K), K)`. -/
@[stacks 0A89 "the biduality morphism, on a ringed site"]
def derivedBiduality (K L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    L ⟶ derivedDualInto X K (derivedDualInto X K L) :=
  (derivedCurryHomEquiv X L (derivedDualInto X K L) K).symm
    ((derivedTensorBraiding X L (derivedDualInto X K L)).hom ≫ derivedSheafHomCounit X L K)

/-- The defining equation of the biduality morphism: tensored with `RSheafHom(L, K)` and followed by
the evaluation, it is the commutativity constraint followed by the evaluation. -/
theorem derivedBiduality_spec (K L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    ((derivedTensorProductFunctor X).map (derivedBiduality X K L)).app
        (derivedDualInto X K L) ≫ derivedSheafHomCounit X (derivedDualInto X K L) K =
      (derivedTensorBraiding X L (derivedDualInto X K L)).hom ≫ derivedSheafHomCounit X L K := by
  rw [← derivedCurryHomEquiv_apply, derivedBiduality, AddEquiv.apply_symm_apply]

/-- **Evaluation is dinatural in the internal-hom variable.** For `g : Z ⟶ L`, the morphism
`R𝓗om(L, K) ⟶ R𝓗om(Z, K)` induced by `g`, tensored with `Z` and followed by evaluation, is
`R𝓗om(L, K) ⊗ g` followed by evaluation. -/
theorem derivedSheafHomCounit_dinatural
    (K : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    {Z L : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))}
    (g : Z ⟶ L) :
    ((DCAG.SheafOfModules.derivedTensorProductFunctor X).map
        (((derivedSheafHomBifunctor X).map g.op).app K)).app Z ≫ derivedSheafHomCounit X Z K =
      ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj (derivedDualInto X K L)).map g ≫
        derivedSheafHomCounit X L K := by
  rw [← derivedCurryHomEquiv_apply]
  have e : ((derivedSheafHomBifunctor X).map g.op).app K =
      𝟙 (derivedDualInto X K L) ≫ 𝟙 (derivedDualInto X K L) ≫
        (((derivedSheafHomBifunctor X).map g.op).app K ≫
          ((derivedSheafHomBifunctor X).obj (op Z)).map (𝟙 K)) := by
    simp only [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [e, derivedCurryHomEquiv_naturality]
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id]
  rw [derivedSheafHomCounit]

/-- **The biduality morphism is natural** in its argument: for `g : L ⟶ L'`,
`g ≫ β_{L'} = β_L ≫ R𝓗om(R𝓗om(g, K), K)`. -/
theorem derivedBiduality_naturality
    (K : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    {L L' : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))}
    (g : L ⟶ L') :
    g ≫ derivedBiduality X K L' = derivedBiduality X K L ≫
      ((derivedSheafHomBifunctor X).map
        (((derivedSheafHomBifunctor X).map g.op).app K).op).app K :=
  CategoryTheory.BidualityTransfer.comp_biduality_eq
    (DCAG.SheafOfModules.derivedTensorProductFunctor X) (derivedTensorBraiding X)
    (fun f B ↦ derivedTensorBraiding_naturality_left X f B)
    (fun A _ _ f ↦ derivedTensorBraiding_naturality_right X A f) g
    (derivedSheafHomCounit X L K) (derivedSheafHomCounit X L' K)
    (derivedSheafHomCounit X _ K) (derivedSheafHomCounit X _ K)
    (fun W ↦ (DCAG.Cohomology.SliceDerivedSheafHom.bijective_derivedSheafHomCounit X W _ K).1)
    (derivedBiduality X K L) (derivedBiduality_spec X K L)
    (derivedBiduality X K L') (derivedBiduality_spec X K L')
    _ (derivedSheafHomCounit_dinatural X K g) _ (derivedSheafHomCounit_dinatural X K _)

end AlgebraicGeometry.RingedSite

namespace DCAG.Cohomology.SliceDerivedSheafHom

variable (X : RingedSite.{u, u, u}) [HasBinaryProducts X.C]

/-- The projection formula `L ⊗ᴸ j_! Z ≅ j_!(L|_U ⊗ᴸ Z)`. -/
def projectionIsoRight (U : X.C)
    (Z : DerivedCategory (SheafOfModules.{u} (ringSheaf (X.over U).O)))
    (L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    ((derivedTensorProductFunctor X).obj L).obj ((extensionD X U).obj Z) ≅
      (extensionD X U).obj
        (((derivedTensorProductFunctor (X.over U)).obj ((restrictD X U).obj L)).obj Z) :=
  RingedSite.derivedTensorBraiding X L _ ≪≫ projectionIso X U Z L ≪≫
    (extensionD X U).mapIso (RingedSite.derivedTensorBraiding (X.over U) Z _)

/-- Let `U` be a subobject of the terminal object. The restriction to `C/U` of the biduality
morphism of `K`, `L` is an isomorphism if and only if the biduality morphism of `K|_U`, `L|_U` is
one. -/
theorem isIso_map_derivedBiduality_iff (U : X.C) [IsIso (Over.forgetAdjStar U).unit]
    (K L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    IsIso ((restrictD X U).map (RingedSite.derivedBiduality X K L)) ↔
      IsIso (RingedSite.derivedBiduality (X.over U) ((restrictD X U).obj K)
        ((restrictD X U).obj L)) := by
  have := DCAG.DerivedTensor.ExtensionByZero.isIso_derivedAdjunction_unit X U
  exact CategoryTheory.BidualityTransfer.isIso_map_iff
    (derivedTensorProductFunctor X) (derivedTensorProductFunctor (X.over U))
    (RingedSite.derivedTensorBraiding X) (RingedSite.derivedTensorBraiding (X.over U))
    (DCAG.DerivedTensor.ExtensionByZero.derivedAdjunction X U) (sliceTensorRestrictionObjIso X U)
    (fun f B ↦ sliceTensorRestrictionObjIso_naturality X U f B)
    (fun A _ _ g ↦ sliceTensorRestrictionObjIso_naturality_right X U A g)
    (projectionIso X U) (projectionIsoRight X U)
    (fun L _ _ g ↦ RingedSite.derivedTensorBraiding_naturality_right X L g)
    (fun L _ _ g ↦ RingedSite.derivedTensorBraiding_naturality_right (X.over U) L g)
    (RingedSite.derivedSheafHomCounit X L K) (fun Z ↦ bijective_derivedSheafHomCounit X Z L K)
    (RingedSite.derivedSheafHomCounit X _ K) (fun Z ↦ bijective_derivedSheafHomCounit X Z _ K)
    (RingedSite.derivedBiduality X K L) (RingedSite.derivedBiduality_spec X K L)
    (RingedSite.derivedSheafHomCounit (X.over U) _ _)
    (fun Z ↦ bijective_derivedSheafHomCounit (X.over U) Z _ _)
    (RingedSite.derivedSheafHomCounit (X.over U) _ _)
    (fun Z ↦ bijective_derivedSheafHomCounit (X.over U) Z _ _)
    (RingedSite.derivedBiduality (X.over U) _ _) (RingedSite.derivedBiduality_spec (X.over U) _ _)

/-- Let `Y` be a covering by subobjects of the terminal object. If the biduality morphism of
`K|_{Y i}`, `L|_{Y i}` is an isomorphism for every `i`, then the biduality morphism of `K`, `L` is
one. -/
theorem isIso_derivedBiduality_of_cover
    {ι : Type*} {Y : ι → X.C} (hY : X.J.CoversTop Y)
    [∀ i, IsIso (Over.forgetAdjStar (Y i)).unit]
    (K L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))
    (h : ∀ i, IsIso (RingedSite.derivedBiduality (X.over (Y i)) ((restrictD X (Y i)).obj K)
      ((restrictD X (Y i)).obj L))) :
    IsIso (RingedSite.derivedBiduality X K L) :=
  DCAG.Cohomology.isIso_of_isIso_mapDerivedCategory_overFunctor hY _
    fun i ↦ (isIso_map_derivedBiduality_iff X (Y i) K L).2 (h i)

end DCAG.Cohomology.SliceDerivedSheafHom

end
