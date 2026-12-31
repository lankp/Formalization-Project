/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/CompositionCohomologyProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.CompositionAssociativity
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluationMorphism
public import Preliminaries.CohomologyOnSites.TensorComplex.TotalComplexComparison
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleShift
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensor
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Preliminaries.MoreOnAlgebra.TensorComplex.CohomologyProduct
public import Preliminaries.SitesAndSheaves.GlobalSections

/-!
# The composition product on the cohomology of internal Hom complexes

For complexes `K`, `L`, `M` of modules on a ringed site, the composition of internal Hom complexes
induces `Hⁱ(SheafHom(L, M)) ⊗ Hʲ(SheafHom(K, L)) ⟶ Hⁱ⁺ʲ(SheafHom(K, M))`. It is associative, and
the cohomology sheaves of `SheafHom(P, P)` form a graded algebra.

## Main definitions

* `AlgebraicGeometry.RingedSite.homologyComposition`: the pairing as a morphism of sheaves.
* `AlgebraicGeometry.RingedSite.homologyMul`: the pairing as a bilinear map on local sections.
* `AlgebraicGeometry.RingedSite.homologyOne`: the class of the identity.
* `AlgebraicGeometry.RingedSite.homologyGradedAlgebra`: the graded algebra of the cohomology sheaves
  of `SheafHom(P, P)`.

## Main results

* `AlgebraicGeometry.RingedSite.homologyMul_app_homologyπ`,
  `AlgebraicGeometry.RingedSite.iCycles_cycleComposition_pureSection`: the pairing sends the classes
  of two cocycles to the class of their composition.
* `AlgebraicGeometry.RingedSite.homologyMul_assoc`: the pairing is associative.
* `AlgebraicGeometry.RingedSite.homologyMul_one_mul`,
  `AlgebraicGeometry.RingedSite.homologyMul_mul_one`: the unit laws.

## Implementation notes

`CochainComplex.tensorHomology` uses `HomologicalComplex.tensorObj`, and the composition morphism
starts at `AlgebraicGeometry.RingedSite.tensorTotal`. They are identified by
`AlgebraicGeometry.RingedSite.tensorTotalIsoTensorComplex`.

## References

* [Stacks Project, Tag 0A91](https://stacks.math.columbia.edu/tag/0A91)
* [Stacks Project, Tag 08JH](https://stacks.math.columbia.edu/tag/08JH)
-/

@[expose] public noncomputable section

open CategoryTheory Category DCAG.SheafOfModules.Tensor Limits MonoidalCategory Opposite

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor SheafOfModules.preservesColimit_tensorRight_sheafTensor

/-- `- ⊗ N` preserves finite colimits. -/
local instance (N : SheafOfModules.{u} (ringSheaf X.O)) :
    PreservesFiniteColimits (tensorRight N) where
  preservesFiniteColimits _ := ⟨inferInstance⟩

/-- `N ⊗ -` preserves finite colimits. -/
local instance (N : SheafOfModules.{u} (ringSheaf X.O)) :
    PreservesFiniteColimits (tensorLeft N) :=
  preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight N).symm

/-- The unit of the sheafification in `⊗_O` is natural, on sections. -/
private lemma sheafificationForgetAdjunction_unit_naturality_apply
    {P Q : PresheafOfModules.{u} (ringSheaf X.O).obj} (h : P ⟶ Q)
    (U : X.Cᵒᵖ) (x : P.obj U) :
    ((sheafification X.O).map h).val.app U
        (((sheafificationForgetAdjunction X.O).unit.app P).app U x) =
      ((sheafificationForgetAdjunction X.O).unit.app Q).app U
        (h.app U x) :=
  PresheafOfModules.hom_congr_apply
    ((sheafificationForgetAdjunction X.O).unit.naturality h).symm U x

/-- `sheafification_def` carries the unit of the sheafification in `⊗_O` to that of Mathlib. -/
private lemma unit_comp_map_eqToHom_sheafification_def_app
    (P : PresheafOfModules.{u} (ringSheaf X.O).obj) :
    (sheafificationAdjunction X.O).unit.app P ≫
        (SheafOfModules.forget (ringSheaf X.O) ⋙
          PresheafOfModules.restrictScalars (𝟙 _)).map
          ((eqToHom (sheafification_def X.O)).app P) =
      (PresheafOfModules.sheafificationAdjunction
        (𝟙 (ringSheaf X.O).obj)).unit.app P := by
  rw [← Adjunction.homEquiv_id, DCAG.SheafOfModules.Tensor.sheafificationAdjunction,
    Adjunction.homEquiv_ofNatIsoLeft_apply, Adjunction.homEquiv_unit, Category.assoc,
    ← Functor.map_comp]
  simp only [eqToIso.hom, Category.comp_id, eqToHom_app, eqToHom_trans, eqToHom_refl,
    CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- `unit_comp_map_eqToHom_sheafification_def_app` on sections. -/
private lemma eqToHom_sheafification_def_app_unit_apply
    (P : PresheafOfModules.{u} (ringSheaf X.O).obj)
    (U : X.Cᵒᵖ) (x : P.obj U) :
    ((eqToHom (sheafification_def X.O)).app P).val.app U
        (((sheafificationForgetAdjunction X.O).unit.app P).app U x) =
      ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (ringSheaf X.O).obj)).unit.app P).app U x := by
  rw [sheafificationForgetAdjunction_unit_app_app_apply]
  exact PresheafOfModules.hom_congr_apply (unit_comp_map_eqToHom_sheafification_def_app X P) U x

/-- The composition morphism `Tot(SheafHom(L, M) ⊗ SheafHom(K, L)) ⟶ SheafHom(K, M)` on the tensor
product of complexes `HomologicalComplex.tensorObj`. -/
def compositionTotalMap
    (K L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    HomologicalComplex.tensorObj (sheafHomComplex X L M).obj (sheafHomComplex X K L).obj ⟶
      (sheafHomComplex X K M).obj :=
  (tensorTotalIsoTensorComplex X (sheafHomComplex X L M).obj
        (sheafHomComplex X K L).obj).inv ≫
    compositionMap X K L M

/-- The pairing `Hⁱ(SheafHom(L, M)) ⊗ Hʲ(SheafHom(K, L)) ⟶ Hⁱ⁺ʲ(SheafHom(K, M))` that composition
induces. -/
def homologyComposition
    (K L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (i j : ℤ) :
    (sheafHomComplex X L M).obj.homology i ⊗ (sheafHomComplex X K L).obj.homology j ⟶
      (sheafHomComplex X K M).obj.homology (i + j) :=
  CochainComplex.tensorHomology (sheafHomComplex X L M).obj (sheafHomComplex X K L).obj i j ≫
    HomologicalComplex.homologyMap (compositionTotalMap X K L M) (i + j)

/-- `homologyComposition` on classes of cocycles. -/
theorem homologyπ_homologyComposition
    (K L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (i j : ℤ) :
    ((sheafHomComplex X L M).obj.homologyπ i ⊗ₘ
          (sheafHomComplex X K L).obj.homologyπ j) ≫ homologyComposition X K L M i j =
      CochainComplex.tensorCycles (sheafHomComplex X L M).obj
          (sheafHomComplex X K L).obj i j ≫
        (HomologicalComplex.tensorObj (sheafHomComplex X L M).obj
            (sheafHomComplex X K L).obj).homologyπ (i + j) ≫
          HomologicalComplex.homologyMap (compositionTotalMap X K L M) (i + j) :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg
          (fun z ↦ z ≫ HomologicalComplex.homologyMap (compositionTotalMap X K L M) (i + j))
          (CochainComplex.homologyπ_tensorHomology (sheafHomComplex X L M).obj
            (sheafHomComplex X K L).obj i j)).trans
      (Category.assoc _ _ _))

/-- `homologyComposition` as a bilinear map on local sections. -/
def homologyMul
    (K L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (i j : ℤ) :
    DCAG.BilinearMap
      ((sheafHomComplex X L M).obj.homology i).val
      ((sheafHomComplex X K L).obj.homology j).val
      ((sheafHomComplex X K M).obj.homology (i + j)).val :=
  PresheafOfModules.toBilinear
    ((sheafificationForgetAdjunction X.O).unit.app
        (((sheafHomComplex X L M).obj.homology i).val ⊗
          ((sheafHomComplex X K L).obj.homology j).val) ≫
      (homologyComposition X K L M i j).val)

section Summand

variable
  (K L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- The double complex of the tensor products of presheaves `SheafHom(L, M) ⊗ SheafHom(K, L)`. -/
abbrev tensorPairBicomplex :=
  presheafTensorBicomplex X (sheafHomComplex X L M).obj (sheafHomComplex X K L).obj

/-- The inclusion of the summand of bidegree `(i, j)` into the total tensor complex. -/
abbrev ιTensorPair (i j : ℤ) :=
  (HomologicalComplex₂.TotalMap.mapBicomplex
      (sheafification X.O)
      (tensorPairBicomplex X K L M)).ιTotal (ComplexShape.up ℤ) i j (i + j) rfl

/-- `compositionTotalMap` in degree `n`. -/
theorem compositionTotalMap_f (n : ℤ) :
    (compositionTotalMap X K L M).f n =
      HomologicalComplex₂.TotalMap.totalMapf
          (sheafification X.O)
          (tensorPairBicomplex X K L M) n ≫
        (eqToHom (sheafification_def X.O)).app _ ≫
          (compositionMap X K L M).f n :=
  rfl

/-- `compositionTotalMap` on the summand of bidegree `(i, j)`. -/
theorem ι_compositionTotalMap (i j : ℤ) :
    ιTensorPair X K L M i j ≫ (compositionTotalMap X K L M).f (i + j) =
      (sheafification X.O).map
          ((tensorPairBicomplex X K L M).ιTotal (ComplexShape.up ℤ) i j (i + j) rfl) ≫
        (eqToHom (sheafification_def X.O)).app _ ≫
          (compositionMap X K L M).f (i + j) := by
  rw [compositionTotalMap_f]
  exact HomologicalComplex₂.TotalMap.ι_totalMapf_assoc
    (sheafification X.O)
    (tensorPairBicomplex X K L M) (i + j) i j rfl _

/-- The section `β ⊗ γ` of `Tot(SheafHom(L, M) ⊗ SheafHom(K, L))`. -/
def tensorPairSection (i j : ℤ) (U : X.C)
    (β : ((sheafHomComplex X L M).obj.X i).val.obj (op U))
    (γ : ((sheafHomComplex X K L).obj.X j).val.obj (op U)) :
    ((HomologicalComplex.tensorObj (sheafHomComplex X L M).obj
      (sheafHomComplex X K L).obj).X (i + j)).val.obj (op U) :=
  (ιTensorPair X K L M i j).val.app (op U)
    (((sheafificationForgetAdjunction X.O).unit.app
        (((sheafHomComplex X L M).obj.X i).val ⊗
          ((sheafHomComplex X K L).obj.X j).val)).app (op U)
      (β ⊗ₜ[X.O.obj.obj (op U)] γ))

/-- `compositionTotalMap` sends `β ⊗ γ` to the composition of `β` and `γ`. -/
theorem compositionTotalMap_tensorPairSection (i j : ℤ) (U : X.C)
    (β : ((sheafHomComplex X L M).obj.X i).val.obj (op U))
    (γ : ((sheafHomComplex X K L).obj.X j).val.obj (op U)) :
    ((compositionTotalMap X K L M).f (i + j)).val.app (op U)
        (tensorPairSection X K L M i j U β γ) =
      compositionSection X U i j (i + j) rfl β γ :=
  (congrArg
      (fun z ↦ (SheafOfModules.Hom.val z).app (op U)
        (((sheafificationForgetAdjunction X.O).unit.app
            (((sheafHomComplex X L M).obj.X i).val ⊗
              ((sheafHomComplex X K L).obj.X j).val)).app (op U)
          (β ⊗ₜ[X.O.obj.obj (op U)] γ)))
      (ι_compositionTotalMap X K L M i j)).trans
    ((congrArg
        (fun y ↦ ((compositionMap X K L M).f (i + j)).val.app (op U)
          (((eqToHom (sheafification_def X.O)).app _).val.app
            (op U) y))
        (sheafificationForgetAdjunction_unit_naturality_apply X
          ((tensorPairBicomplex X K L M).ιTotal (ComplexShape.up ℤ) i j (i + j) rfl) (op U)
          (β ⊗ₜ[X.O.obj.obj (op U)] γ))).trans
      ((congrArg
          (fun y ↦ ((compositionMap X K L M).f (i + j)).val.app (op U) y)
          (eqToHom_sheafification_def_app_unit_apply X _ (op U) _)).trans
        (compositionMap_tensorTotalSection X K L M U i j β γ)))

/-- The tensor product of two morphisms on pure tensors. -/
theorem tensorHom_pureSection
    {M N M' N' : SheafOfModules.{u} (ringSheaf X.O)} (f : M ⟶ M')
    (g : N ⟶ N') (U : X.Cᵒᵖ) (a : M.val.obj U) (b : N.val.obj U) :
    ((f ⊗ₘ g).val.app U)
        (((sheafificationForgetAdjunction X.O).unit.app
            (M.val ⊗ N.val)).app U (a ⊗ₜ[X.O.obj.obj U] b)) =
      ((sheafificationForgetAdjunction X.O).unit.app
          (M'.val ⊗ N'.val)).app U
        ((f.val.app U a) ⊗ₜ[X.O.obj.obj U] (g.val.app U b)) := by
  rw [MonoidalCategory.tensorHom_def]
  exact (congrArg (fun y ↦ ((M' ◁ g).val.app U) y)
      (sheafificationForgetAdjunction_unit_naturality_apply X (f.val ▷ N.val) U
        (a ⊗ₜ[X.O.obj.obj U] b))).trans
    (sheafificationForgetAdjunction_unit_naturality_apply X (M'.val ◁ g.val) U
      ((f.val.app U a) ⊗ₜ[X.O.obj.obj U] b))

/-- Composition on cocycles. -/
def cycleComposition (i j : ℤ) :
    (sheafHomComplex X L M).obj.cycles i ⊗ (sheafHomComplex X K L).obj.cycles j ⟶
      (sheafHomComplex X K M).obj.cycles (i + j) :=
  CochainComplex.tensorCycles (sheafHomComplex X L M).obj (sheafHomComplex X K L).obj i j ≫
    HomologicalComplex.cyclesMap (compositionTotalMap X K L M) (i + j)

/-- `cycleComposition` sends the tensor product of two cocycles to their composition. -/
theorem iCycles_cycleComposition_pureSection (i j : ℤ) (U : X.C)
    (x : ((sheafHomComplex X L M).obj.cycles i).val.obj (op U))
    (y : ((sheafHomComplex X K L).obj.cycles j).val.obj (op U)) :
    (((sheafHomComplex X K M).obj.iCycles (i + j)).val.app (op U))
        ((cycleComposition X K L M i j).val.app (op U)
          (((sheafificationForgetAdjunction X.O).unit.app
              (((sheafHomComplex X L M).obj.cycles i).val ⊗
                ((sheafHomComplex X K L).obj.cycles j).val)).app (op U)
            (x ⊗ₜ[X.O.obj.obj (op U)] y))) =
      compositionSection X U i j (i + j) rfl
        ((((sheafHomComplex X L M).obj.iCycles i).val.app (op U)) x)
        ((((sheafHomComplex X K L).obj.iCycles j).val.app (op U)) y) := by
  have hmor :
      cycleComposition X K L M i j ≫ (sheafHomComplex X K M).obj.iCycles (i + j) =
        ((sheafHomComplex X L M).obj.iCycles i ⊗ₘ
            (sheafHomComplex X K L).obj.iCycles j) ≫
          HomologicalComplex.ιTensorObj (sheafHomComplex X L M).obj
              (sheafHomComplex X K L).obj i j (i + j) rfl ≫
            (compositionTotalMap X K L M).f (i + j) := by
    rw [cycleComposition, Category.assoc, HomologicalComplex.cyclesMap_i,
      ← Category.assoc, CochainComplex.tensorCycles_i, Category.assoc]
  refine (congrArg (fun z ↦ (SheafOfModules.Hom.val z).app (op U)
      (((sheafificationForgetAdjunction X.O).unit.app
          (((sheafHomComplex X L M).obj.cycles i).val ⊗
            ((sheafHomComplex X K L).obj.cycles j).val)).app (op U)
        (x ⊗ₜ[X.O.obj.obj (op U)] y))) hmor).trans ?_
  refine (congrArg (fun w ↦ ((compositionTotalMap X K L M).f (i + j)).val.app (op U)
      ((HomologicalComplex.ιTensorObj (sheafHomComplex X L M).obj
          (sheafHomComplex X K L).obj i j (i + j) rfl).val.app (op U) w))
    (tensorHom_pureSection X
      ((sheafHomComplex X L M).obj.iCycles i)
      ((sheafHomComplex X K L).obj.iCycles j) (op U) x y)).trans ?_
  exact compositionTotalMap_tensorPairSection X K L M i j U _ _

/-- `homologyMul` sends the classes of two cocycles to the class of their composition. -/
theorem homologyMul_app_homologyπ (i j : ℤ) (U : X.C)
    (x : ((sheafHomComplex X L M).obj.cycles i).val.obj (op U))
    (y : ((sheafHomComplex X K L).obj.cycles j).val.obj (op U)) :
    (homologyMul X K L M i j).app (op U)
        (((sheafHomComplex X L M).obj.homologyπ i).val.app (op U) x)
        (((sheafHomComplex X K L).obj.homologyπ j).val.app (op U) y) =
      ((sheafHomComplex X K M).obj.homologyπ (i + j)).val.app (op U)
        ((cycleComposition X K L M i j).val.app (op U)
          (((sheafificationForgetAdjunction X.O).unit.app
              (((sheafHomComplex X L M).obj.cycles i).val ⊗
                ((sheafHomComplex X K L).obj.cycles j).val)).app (op U)
            (x ⊗ₜ[X.O.obj.obj (op U)] y))) := by
  have h1 :
      ((sheafHomComplex X L M).obj.homologyπ i ⊗ₘ
            (sheafHomComplex X K L).obj.homologyπ j) ≫ homologyComposition X K L M i j =
        cycleComposition X K L M i j ≫
          (sheafHomComplex X K M).obj.homologyπ (i + j) := by
    rw [homologyπ_homologyComposition, HomologicalComplex.homologyπ_naturality]
    exact (Category.assoc _ _ _).symm
  refine (congrArg (fun w ↦ (homologyComposition X K L M i j).val.app (op U) w)
    (tensorHom_pureSection X
      ((sheafHomComplex X L M).obj.homologyπ i)
      ((sheafHomComplex X K L).obj.homologyπ j) (op U) x y).symm).trans ?_
  exact congrArg (fun z ↦ (SheafOfModules.Hom.val z).app (op U)
    (((sheafificationForgetAdjunction X.O).unit.app
        (((sheafHomComplex X L M).obj.cycles i).val ⊗
          ((sheafHomComplex X K L).obj.cycles j).val)).app (op U)
      (x ⊗ₜ[X.O.obj.obj (op U)] y))) h1

end Summand

section Lifting

omit [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- Two sections of a separated presheaf of modules are equal if their restrictions are equal
wherever three given sections lift along three locally surjective morphisms. -/
theorem eq_of_forall_lift₃
    {Q M₁ M₂ M₃ N₁ N₂ N₃ : PresheafOfModules.{u} (ringSheaf X.O).obj}
    (hQ : Presheaf.IsSeparated X.J Q.presheaf)
    (α₁ : M₁ ⟶ N₁) (α₂ : M₂ ⟶ N₂) (α₃ : M₃ ⟶ N₃)
    [PresheafOfModules.IsLocallySurjective X.J α₁]
    [PresheafOfModules.IsLocallySurjective X.J α₂]
    [PresheafOfModules.IsLocallySurjective X.J α₃]
    {V : X.Cᵒᵖ} (a₁ : N₁.obj V) (a₂ : N₂.obj V) (a₃ : N₃.obj V) (u v : Q.obj V)
    (h : ∀ {W : X.Cᵒᵖ} (f : V ⟶ W) (m₁ : M₁.obj W) (m₂ : M₂.obj W) (m₃ : M₃.obj W),
      α₁.app W m₁ = N₁.map f a₁ → α₂.app W m₂ = N₂.map f a₂ → α₃.app W m₃ = N₃.map f a₃ →
      Q.map f u = Q.map f v) :
    u = v := by
  refine hQ _ _ (X.J.intersection_covering
    (X.J.intersection_covering
      (Presheaf.imageSieve_mem _ ((PresheafOfModules.toPresheaf _).map α₁) a₁)
      (Presheaf.imageSieve_mem _ ((PresheafOfModules.toPresheaf _).map α₂) a₂))
    (Presheaf.imageSieve_mem _ ((PresheafOfModules.toPresheaf _).map α₃) a₃)) _ _ ?_
  rintro W f ⟨⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩, ⟨m₃, hm₃⟩⟩
  exact h f.op m₁ m₂ m₃ hm₁ hm₂ hm₃

end Lifting

section Transport

variable (P : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- The complex `SheafHom(P, P)`. -/
abbrev endComplex :
    CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ :=
  (sheafHomComplex X P P).obj

omit [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- `SheafOfModules.castHom` commutes with restriction. -/
theorem castHom_map (Y : ℤ → SheafOfModules.{u} (ringSheaf X.O))
    {a b : ℤ} (hab : a = b)
    {V W : X.Cᵒᵖ} (f : V ⟶ W) (w : (Y a).val.obj V) :
    (Y b).val.map f (SheafOfModules.castHom Y hab V w) =
      SheafOfModules.castHom Y hab W ((Y a).val.map f w) := by
  subst hab; rfl

/-- `SheafOfModules.castHom` commutes with the projection from cycles to homology. -/
theorem castHom_homologyπ
    (E : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    {a b : ℤ} (hab : a = b) (V : X.Cᵒᵖ) (w : (E.cycles a).val.obj V) :
    SheafOfModules.castHom (fun d ↦ E.homology d) hab V ((E.homologyπ a).val.app V w) =
      (E.homologyπ b).val.app V (SheafOfModules.castHom (fun d ↦ E.cycles d) hab V w) := by
  subst hab; rfl

/-- `SheafOfModules.castHom` commutes with the inclusion of cycles. -/
theorem castHom_iCycles
    (E : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    {a b : ℤ} (hab : a = b) (V : X.Cᵒᵖ) (w : (E.cycles a).val.obj V) :
    ((E.iCycles b).val.app V) (SheafOfModules.castHom (fun d ↦ E.cycles d) hab V w) =
      SheafOfModules.castHom (fun d ↦ E.X d) hab V (((E.iCycles a).val.app V) w) := by
  subst hab; rfl

omit [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- `SheafOfModules.castHom` of a composition of sections. -/
theorem castHom_compositionSection
    (K L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (p q n n' : ℤ) (hn : p + q = n) (hn' : p + q = n')
    (hnn' : n = n') (W : X.C)
    (β : ((sheafHomComplex X L M).obj.X p).val.obj (op W))
    (γ : ((sheafHomComplex X K L).obj.X q).val.obj (op W)) :
    SheafOfModules.castHom (fun d ↦ (sheafHomComplex X K M).obj.X d) hnn' (op W)
        (compositionSection X W p q n hn β γ) =
      compositionSection X W p q n' hn' β γ := by
  subst hnn'; rfl

/-- Two cycles with the same image in the complex, up to `SheafOfModules.castHom`, have the same
class. -/
private theorem castHom_homologyπ_eq_of_iCycles_eq
    (E : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    {a b : ℤ} (hab : a = b) (V : X.Cᵒᵖ) (w : (E.cycles a).val.obj V) (m : (E.cycles b).val.obj V)
    (h : SheafOfModules.castHom (fun d ↦ E.X d) hab V ((E.iCycles a).val.app V w) =
      (E.iCycles b).val.app V m) :
    SheafOfModules.castHom (fun d ↦ E.homology d) hab V ((E.homologyπ a).val.app V w) =
      (E.homologyπ b).val.app V m := by
  rw [castHom_homologyπ]
  refine congrArg (fun w ↦ (E.homologyπ b).val.app V w) ?_
  refine DCAG.SheafOfModules.injective_app_of_mono (E.iCycles b) V ?_
  rw [castHom_iCycles]
  exact h

/-- `homologyMul` is associative on classes of cocycles. -/
theorem homologyMul_assoc_of_cycles
    (K L M N : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (i j k : ℤ) (W : X.C)
    (m₁ : ((sheafHomComplex X M N).obj.cycles i).val.obj (op W))
    (m₂ : ((sheafHomComplex X L M).obj.cycles j).val.obj (op W))
    (m₃ : ((sheafHomComplex X K L).obj.cycles k).val.obj (op W)) :
    SheafOfModules.castHom (fun d ↦ (sheafHomComplex X K N).obj.homology d)
        (add_assoc i j k) (op W)
        ((homologyMul X K L N (i + j) k).app (op W)
          ((homologyMul X L M N i j).app (op W)
            ((((sheafHomComplex X M N).obj.homologyπ i).val.app (op W)) m₁)
            ((((sheafHomComplex X L M).obj.homologyπ j).val.app (op W)) m₂))
          ((((sheafHomComplex X K L).obj.homologyπ k).val.app (op W)) m₃)) =
      (homologyMul X K M N i (j + k)).app (op W)
        ((((sheafHomComplex X M N).obj.homologyπ i).val.app (op W)) m₁)
        ((homologyMul X K L M j k).app (op W)
          ((((sheafHomComplex X L M).obj.homologyπ j).val.app (op W)) m₂)
          ((((sheafHomComplex X K L).obj.homologyπ k).val.app (op W)) m₃)) := by
  rw [homologyMul_app_homologyπ, homologyMul_app_homologyπ, homologyMul_app_homologyπ,
    homologyMul_app_homologyπ]
  refine castHom_homologyπ_eq_of_iCycles_eq X _ _ _ _ _ ?_
  rw [iCycles_cycleComposition_pureSection, iCycles_cycleComposition_pureSection,
    iCycles_cycleComposition_pureSection, iCycles_cycleComposition_pureSection,
    compositionSection_assoc X W i j k (i + j) (j + k) (i + j + k) rfl rfl rfl (by lia),
    castHom_compositionSection]

/-- `homologyMul` is associative. -/
theorem homologyMul_assoc
    (K L M N : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (i j k : ℤ) (V : X.Cᵒᵖ)
    (x : ((sheafHomComplex X M N).obj.homology i).val.obj V)
    (y : ((sheafHomComplex X L M).obj.homology j).val.obj V)
    (z : ((sheafHomComplex X K L).obj.homology k).val.obj V) :
    SheafOfModules.castHom (fun d ↦ (sheafHomComplex X K N).obj.homology d)
        (add_assoc i j k) V
        ((homologyMul X K L N (i + j) k).app V
          ((homologyMul X L M N i j).app V x y) z) =
      (homologyMul X K M N i (j + k)).app V x ((homologyMul X K L M j k).app V y z) := by
  have hi : PresheafOfModules.IsLocallySurjective X.J
    ((sheafHomComplex X M N).obj.homologyπ i).val :=
    DCAG.SheafOfModules.ImageSubsheaf.isLocallySurjective_of_epi _
  have hj : PresheafOfModules.IsLocallySurjective X.J
    ((sheafHomComplex X L M).obj.homologyπ j).val :=
    DCAG.SheafOfModules.ImageSubsheaf.isLocallySurjective_of_epi _
  have hk : PresheafOfModules.IsLocallySurjective X.J
    ((sheafHomComplex X K L).obj.homologyπ k).val :=
    DCAG.SheafOfModules.ImageSubsheaf.isLocallySurjective_of_epi _
  refine eq_of_forall_lift₃ X
    (((sheafHomComplex X K N).obj.homology (i + (j + k))).isSheaf.isSeparated)
    ((sheafHomComplex X M N).obj.homologyπ i).val
    ((sheafHomComplex X L M).obj.homologyπ j).val
    ((sheafHomComplex X K L).obj.homologyπ k).val x y z _ _ fun {W} f m₁ m₂ m₃ hm₁ hm₂ hm₃ ↦ ?_
  rw [castHom_map X (fun d ↦ (sheafHomComplex X K N).obj.homology d) (add_assoc i j k) f,
    DCAG.BilinearMap.naturality, DCAG.BilinearMap.naturality,
    DCAG.BilinearMap.naturality, DCAG.BilinearMap.naturality,
    ← hm₁, ← hm₂, ← hm₃]
  exact homologyMul_assoc_of_cycles X K L M N i j k W.unop m₁ m₂ m₃

/-- The identity as a global section of `SheafHom(P, P)` of degree `0`. -/
def idSections : ((endComplex X P).X 0).sections :=
  PresheafOfModules.sectionsMk
    (fun U ↦ idSection X P U.unop)
    (fun {_ _} f ↦ idSection_restrict X P f.unop)

/-- The identity as a morphism from the structure sheaf to `SheafHom(P, P)` in degree `0`. -/
def idMor :
    SheafOfModules.unit (ringSheaf X.O) ⟶ (endComplex X P).X 0 :=
  ((endComplex X P).X 0).unitHomEquiv.symm (idSections X P)

omit [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- `idMor` sends `1` to the identity section. -/
theorem idMor_val_app_one (U : X.Cᵒᵖ) :
    (idMor X P).val.app U (1 : (ringSheaf X.O).obj.obj U) =
      idSection X P U.unop :=
  congrFun (congrArg Subtype.val
    (((endComplex X P).X 0).unitHomEquiv.apply_symm_apply (idSections X P))) U

omit [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The image of `idMor` consists of cocycles. -/
theorem idMor_comp_d : idMor X P ≫ (endComplex X P).d 0 1 = 0 := by
  refine ((endComplex X P).X 1).unitHomEquiv.injective ?_
  refine PresheafOfModules.sections_ext _ _ fun U ↦ ?_
  exact (congrArg (((endComplex X P).d 0 1).val.app U) (idMor_val_app_one X P U)).trans
    (d_idSection X P U.unop)

/-- The identity as a morphism from the structure sheaf to the cocycles of degree `0`. -/
def oneCycle :
    SheafOfModules.unit (ringSheaf X.O) ⟶ (endComplex X P).cycles 0 :=
  (endComplex X P).liftCycles (idMor X P) 1 (by simp) (idMor_comp_d X P)

/-- `oneCycle` sends `1` to the identity section. -/
theorem iCycles_oneCycle (U : X.Cᵒᵖ) :
    (((endComplex X P).iCycles 0).val.app U)
        ((oneCycle X P).val.app U (1 : (ringSheaf X.O).obj.obj U)) =
      idSection X P U.unop :=
  (congrArg (fun z ↦ (SheafOfModules.Hom.val z).app U
      (1 : (ringSheaf X.O).obj.obj U))
    ((endComplex X P).liftCycles_i (idMor X P) 1 (by simp)
      (idMor_comp_d X P))).trans (idMor_val_app_one X P U)

/-- The class of the identity in `H⁰(SheafHom(P, P))`. -/
def homologyOne : ((endComplex X P).homology 0).sections :=
  ((endComplex X P).homology 0).unitHomEquiv
    (oneCycle X P ≫ (endComplex X P).homologyπ 0)

/-- `homologyOne` is the class of `oneCycle`. -/
theorem homologyOne_eval (U : X.Cᵒᵖ) :
    (homologyOne X P).val U =
      (((endComplex X P).homologyπ 0).val.app U)
        ((oneCycle X P).val.app U (1 : (ringSheaf X.O).obj.obj U)) :=
  rfl

/-- `homologyOne` is a left unit on classes of cocycles. -/
theorem homologyMul_one_mul_of_cycles (i : ℤ) (W : X.C)
    (m : ((endComplex X P).cycles i).val.obj (op W)) :
    SheafOfModules.castHom (fun d ↦ (endComplex X P).homology d) (zero_add i) (op W)
        ((homologyMul X P P P 0 i).app (op W) ((homologyOne X P).val (op W))
          (((endComplex X P).homologyπ i).val.app (op W) m)) =
      ((endComplex X P).homologyπ i).val.app (op W) m := by
  rw [homologyOne_eval, homologyMul_app_homologyπ]
  refine castHom_homologyπ_eq_of_iCycles_eq X _ _ _ _ _ ?_
  rw [iCycles_cycleComposition_pureSection, iCycles_oneCycle,
    castHom_compositionSection X P P P 0 i (0 + i) i rfl (zero_add i) (zero_add i) W,
    compositionSection_idSection_left]

/-- `homologyOne` is a right unit on classes of cocycles. -/
theorem homologyMul_mul_one_of_cycles (i : ℤ) (W : X.C)
    (m : ((endComplex X P).cycles i).val.obj (op W)) :
    SheafOfModules.castHom (fun d ↦ (endComplex X P).homology d) (add_zero i) (op W)
        ((homologyMul X P P P i 0).app (op W)
          (((endComplex X P).homologyπ i).val.app (op W) m)
          ((homologyOne X P).val (op W))) =
      ((endComplex X P).homologyπ i).val.app (op W) m := by
  rw [homologyOne_eval, homologyMul_app_homologyπ]
  refine castHom_homologyπ_eq_of_iCycles_eq X _ _ _ _ _ ?_
  rw [iCycles_cycleComposition_pureSection, iCycles_oneCycle,
    castHom_compositionSection X P P P i 0 (i + 0) i rfl (add_zero i) (add_zero i) W,
    compositionSection_idSection_right]

/-- A map from a cohomology sheaf that is `SheafOfModules.castHom` on classes of cocycles is so on
all sections. -/
private theorem castHom_apply_eq_of_forall_cycles
    (E : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    {a b : ℤ} (hab : a = b)
    (T : ∀ V : X.Cᵒᵖ, (E.homology b).val.obj V → (E.homology a).val.obj V)
    (hT : ∀ {V W : X.Cᵒᵖ} (f : V ⟶ W) (y : (E.homology b).val.obj V),
      (E.homology a).val.map f (T V y) = T W ((E.homology b).val.map f y))
    (h : ∀ (W : X.C) (m : (E.cycles b).val.obj (op W)),
      SheafOfModules.castHom (fun d ↦ E.homology d) hab (op W)
        (T (op W) ((E.homologyπ b).val.app (op W) m)) = (E.homologyπ b).val.app (op W) m)
    (V : X.Cᵒᵖ) (x : (E.homology b).val.obj V) :
    SheafOfModules.castHom (fun d ↦ E.homology d) hab V (T V x) = x := by
  have hi : PresheafOfModules.IsLocallySurjective X.J (E.homologyπ b).val :=
    DCAG.SheafOfModules.ImageSubsheaf.isLocallySurjective_of_epi _
  refine DCAG.eq_of_forall_lift (((E.homology b)).isSheaf.isSeparated)
    (E.homologyπ b).val x _ _ fun {W} f m hm ↦ ?_
  rw [castHom_map X (fun d ↦ E.homology d) hab f, hT, ← hm]
  exact h W.unop m

/-- `homologyOne` is a left unit. -/
theorem homologyMul_one_mul (i : ℤ) (V : X.Cᵒᵖ)
    (x : ((endComplex X P).homology i).val.obj V) :
    SheafOfModules.castHom (fun d ↦ (endComplex X P).homology d) (zero_add i) V
        ((homologyMul X P P P 0 i).app V ((homologyOne X P).val V) x) = x := by
  refine castHom_apply_eq_of_forall_cycles X _ (zero_add i)
    (fun V y ↦ (homologyMul X P P P 0 i).app V ((homologyOne X P).val V) y)
    (fun f y ↦ ?_) (homologyMul_one_mul_of_cycles X P i) V x
  refine (DCAG.BilinearMap.naturality _ f _ y).trans ?_
  rw [PresheafOfModules.sections_property (homologyOne X P) f]

/-- `homologyOne` is a right unit. -/
theorem homologyMul_mul_one (i : ℤ) (V : X.Cᵒᵖ)
    (x : ((endComplex X P).homology i).val.obj V) :
    SheafOfModules.castHom (fun d ↦ (endComplex X P).homology d) (add_zero i) V
        ((homologyMul X P P P i 0).app V x ((homologyOne X P).val V)) = x := by
  refine castHom_apply_eq_of_forall_cycles X _ (add_zero i)
    (fun V y ↦ (homologyMul X P P P i 0).app V y ((homologyOne X P).val V))
    (fun f y ↦ ?_) (homologyMul_mul_one_of_cycles X P i) V x
  refine (DCAG.BilinearMap.naturality _ f y _).trans ?_
  rw [PresheafOfModules.sections_property (homologyOne X P) f]

/-- The graded algebra of the cohomology sheaves of `SheafHom(P, P)`, with the composition product.
-/
def homologyGradedAlgebra :
    SheafOfModules.GradedAlgebra (ringSheaf X.O) where
  piece n := (endComplex X P).homology n
  mul i j := homologyMul X P P P i j
  one := homologyOne X P
  mul_assoc i j k U x y z :=
    (SheafOfModules.heq_castHom (fun d ↦ (endComplex X P).homology d)
      (add_assoc i j k) U _).symm.trans (heq_of_eq (homologyMul_assoc X P P P P i j k U x y z))
  one_mul i U x :=
    (SheafOfModules.heq_castHom (fun d ↦ (endComplex X P).homology d)
      (zero_add i) U _).symm.trans (heq_of_eq (homologyMul_one_mul X P i U x))
  mul_one i U x :=
    (SheafOfModules.heq_castHom (fun d ↦ (endComplex X P).homology d)
      (add_zero i) U _).symm.trans (heq_of_eq (homologyMul_mul_one X P i U x))

end Transport

end AlgebraicGeometry.RingedSite

end
