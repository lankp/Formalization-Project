/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Preliminaries.Categories.Functor.Bifunctor
public import Preliminaries.ModulesOnSites.Colimits
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPreservesColimits

/-!
# Colimits of flat modules

## Main definitions

* `DCAG.SheafOfModules.FlatColimits.tensorColimitCoconeIsColimit`: the functor `(colimit F) ⊗ -` is
  the colimit of the functors `F i ⊗ -`.

## Main results

* `DCAG.SheafOfModules.FlatColimits.isFlat_colimit`: a filtered colimit of flat modules is flat.
* `DCAG.SheafOfModules.FlatColimits.isFlat_coproduct`: a direct sum of flat modules is flat.

## References

* [Stacks Project, Tag 03EU](https://stacks.math.columbia.edu/tag/03EU)
* [Stacks Project, Tag 05NG](https://stacks.math.columbia.edu/tag/05NG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u w z

namespace DCAG.SheafOfModules.FlatColimits

open AlgebraicGeometry.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{z}]
  [HasWeakSheafify J AddCommGrpCat.{z}]

/-- A colimit of exact functors is exact if colimits of this shape preserve finite limits. -/
private theorem exactFunctor_colimit_of_exact {A : Type*} [Category* A]
    {I : Type*} [Category* I] [HasColimitsOfShape I A]
    [PreservesFiniteLimits (colim : (I ⥤ A) ⥤ A)] (T : I ⥤ A ⥤ A)
    (hT : ∀ i, exactFunctor A A (T.obj i)) :
    exactFunctor A A (colimit T) := by
  let : PreservesFiniteLimits T.flip :=
    preservesFiniteLimits_of_evaluation _ (fun i ↦ (hT i).1)
  let : PreservesFiniteColimits T.flip :=
    preservesFiniteColimits_of_evaluation _ (fun i ↦ (hT i).2)
  exact ⟨preservesFiniteLimits_of_natIso (colimitIsoFlipCompColim T).symm,
    preservesFiniteColimits_of_natIso (colimitIsoFlipCompColim T).symm⟩

/-- A colimit of exact functors is exact if colimits of its shape are. -/
theorem exact_colimit_of_exact_functors {A : Type*} [Category* A]
    {I : Type*} [Category* I] [HasColimitsOfShape I A]
    [HasExactColimitsOfShape I A] (T : I ⥤ A ⥤ A)
    (hT : ∀ i, exactFunctor A A (T.obj i)) :
    exactFunctor A A (colimit T) :=
  let : PreservesFiniteLimits (colim : (I ⥤ A) ⥤ A) :=
    HasExactColimitsOfShape.preservesFiniteLimits (J := I) (C := A)
  exactFunctor_colimit_of_exact T hT

/-- A finite direct sum of exact functors is exact. -/
theorem exact_colimit_of_exact_finite_family {A : Type*} [Category* A]
    [HasFiniteProducts A] [HasFiniteCoproducts A] [Preadditive A]
    {ι : Type*} [Finite ι] (T : ι → A ⥤ A) (hT : ∀ i, exactFunctor A A (T i)) :
    exactFunctor A A (colimit (Discrete.functor T)) := by
  have : HasFiniteBiproducts A := HasFiniteBiproducts.of_hasFiniteProducts
  exact exactFunctor_colimit_of_exact _ fun i ↦ hT i.as

section TensorColimitHelpers

variable (O : Sheaf J CommRingCat.{w})

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
  [J.WEqualsLocallyBijective AddCommGrpCat.{z}] [HasWeakSheafify J AddCommGrpCat.{z}] in
/-- The category of presheaves of modules has colimits. -/
theorem hasColimitsOfShape_presheafOfModules (K : Type z) [Category.{z} K] :
    HasColimitsOfShape K
      (_root_.PresheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj) :=
  _root_.PresheafOfModules.hasColimitsOfShape _ _

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- The category of sheaves of modules has colimits. -/
theorem hasColimitsOfShape_sheafOfModules (K : Type z) [Category.{z} K] :
    HasColimitsOfShape K
      (_root_.SheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :=
  have : HasColimitsOfShape K
      (_root_.PresheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj) :=
    _root_.PresheafOfModules.hasColimitsOfShape _ _
  inferInstance

attribute [local instance 2000] hasColimitsOfShape_presheafOfModules
  hasColimitsOfShape_sheafOfModules

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- A finite direct sum of flat modules is flat. -/
theorem isFlat_coproduct_finite {ι : Type z} [Finite ι]
    (F : ι → _root_.SheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O))
    (hF : ∀ i, IsFlat (F i)) :
    IsFlat (∐ F) := by
  let M := _root_.SheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O)
  let S : M ⥤ M ⥤ M := (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, z, z} O).flip
  let T : ι → M ⥤ M := fun i ↦ S.obj (F i)
  let eD : Discrete.functor T ≅ Discrete.functor F ⋙ S :=
    Discrete.natIso fun _ ↦ Iso.refl _
  exact (exactFunctor M M).prop_of_iso (preservesColimitIso S (Discrete.functor F)).symm
    ((exactFunctor M M).prop_of_iso (HasColimit.isoOfNatIso eD)
      (exact_colimit_of_exact_finite_family T fun i ↦ hF i))

/-- The functors `F i ⊗ -` of a diagram of modules. -/
noncomputable def tensorColimitDiagram {I : Type z} [Category.{z} I]
    (F : I ⥤ _root_.SheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    I ⥤ (_root_.SheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O) ⥤
      _root_.SheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :=
  F ⋙ (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, z, z} O).flip

/-- The morphisms of the functors `F i ⊗ -` into `(colimit F) ⊗ -`. -/
noncomputable def tensorColimitCocone {I : Type z} [Category.{z} I]
    (F : I ⥤ _root_.SheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    Cocone (tensorColimitDiagram O F) :=
  (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, z, z} O).flip.mapCocone
    (colimit.cocone F)

/-- The functor `(colimit F) ⊗ -` is the colimit of the functors `F i ⊗ -`. -/
noncomputable def tensorColimitCoconeIsColimit {I : Type z}
    [Category.{z} I] [IsFiltered I]
    (F : I ⥤ _root_.SheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    IsColimit (tensorColimitCocone O F) := by
  apply evaluationJointlyReflectsColimits
  intro G
  let L : _root_.SheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O) ⥤
      _root_.SheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O) :=
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, z, z} O).obj G
  letI : PreservesColimitsOfSize.{z, z} L :=
    DCAG.SheafOfModules.TensorColimits.tensorLeft_preservesColimits.{u, v, w, z, z} J O G
  exact isColimitOfPreserves L (colimit.isColimit F)

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
private theorem exact_tensorColimitDiagram_colimit
    {I : Type z} [Category.{z} I] [IsFiltered I]
    (F : I ⥤ _root_.SheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O))
    (hF : ∀ i, IsFlat (F.obj i)) :
    exactFunctor (_root_.SheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O))
      (_root_.SheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O))
      (colimit (tensorColimitDiagram O F)) := by
  let A := _root_.SheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O)
  let : HasSheafify J AddCommGrpCat.{z} := hasSheafify_of_locallyBijective (J := J)
  let : HasExactColimitsOfShape I
      (_root_.PresheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj) :=
    HasExactColimitsOfShape.domain_of_functor I
      (_root_.PresheafOfModules.toPresheaf (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)
  let : (_root_.SheafOfModules.forget.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O) ⋙
      _root_.PresheafOfModules.restrictScalars
        (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)).Full :=
    (_root_.PresheafOfModules.sheafificationAdjunction
      (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)).fullyFaithfulROfIsIsoCounit.full
  let : (_root_.SheafOfModules.forget.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O) ⋙
      _root_.PresheafOfModules.restrictScalars
        (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)).Faithful :=
    (_root_.PresheafOfModules.sheafificationAdjunction
      (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)).fullyFaithfulROfIsIsoCounit.faithful
  let : HasExactColimitsOfShape I A :=
    Adjunction.hasExactColimitsOfShape
      (_root_.PresheafOfModules.sheafificationAdjunction
        (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)) I
  exact exact_colimit_of_exact_functors (tensorColimitDiagram O F) fun i ↦ hF i

end TensorColimitHelpers

attribute [local instance 2000] hasColimitsOfShape_presheafOfModules
  hasColimitsOfShape_sheafOfModules

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)]

/-- A filtered colimit of flat modules is flat. -/
@[stacks 03EU "part (2), filtered colimits", stacks 05NG "filtered_colimits_flat"]
theorem isFlat_colimit {O : Sheaf J CommRingCat.{w}}
    {I : Type z} [Category.{z} I] [IsFiltered I]
    (F : I ⥤ _root_.SheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O))
    (hF : ∀ i, IsFlat (F.obj i)) :
    IsFlat (colimit F) := by
  let A := _root_.SheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O)
  exact (exactFunctor A A).prop_of_iso
    (IsColimit.coconePointUniqueUpToIso (colimit.isColimit (tensorColimitDiagram O F))
      (tensorColimitCoconeIsColimit O F))
    (exact_tensorColimitDiagram_colimit O F hF)

/-- A direct sum of flat modules is flat. -/
@[stacks 03EU "part (2), direct sums", stacks 05NG "direct_sums_flat"]
theorem isFlat_coproduct {O : Sheaf J CommRingCat.{w}} {ι : Type z}
    (F : ι → _root_.SheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O))
    (hF : ∀ i, IsFlat (F i)) :
    IsFlat (∐ F) := by
  let M := _root_.SheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O)
  let D : Finset (Discrete ι) ⥤ M :=
    CoproductsFromFiniteFiltered.liftToFinsetObj (Discrete.functor F)
  have hD (s : Finset (Discrete ι)) : IsFlat (D.obj s) := by
    dsimp only [D, CoproductsFromFiniteFiltered.liftToFinsetObj]
    exact isFlat_coproduct_finite O (fun x : s ↦ F x.val.as) fun x ↦ hF x.val.as
  let e : colimit D ≅ ∐ F :=
    IsColimit.coconePointUniqueUpToIso (colimit.isColimit D)
      (CoproductsFromFiniteFiltered.isColimitFiniteSubproductsCocone F)
  exact (exactFunctor M M).prop_of_iso
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, z, z} O).flip.mapIso e)
    (isFlat_colimit (O := O) D hD)

end DCAG.SheafOfModules.FlatColimits

end
