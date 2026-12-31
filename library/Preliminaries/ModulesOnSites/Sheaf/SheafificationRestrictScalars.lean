/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/MixedDerivedTensor/
SheafificationAndRestrictionOfScalars.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/MixedDerivedTensor/
UnderivedTensorInverseImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; two files in one; docstrings.
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.FlatChangeOfRings
public import Preliminaries.ModulesOnSites.Sheaf.SliceSheafification
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification

/-!
# Sheafification and restriction of scalars

Let `α : O₁ ⟶ O₂` be a morphism of sheaves of commutative rings on a site. The sheafification of
presheaves of modules commutes with the restriction of scalars along `α`. So
`M ⊗_{O₁} G ≅ M ⊗_{O₂} (O₂ ⊗_{O₁} G)` for an `O₂`-module `M` and an `O₁`-module `G`.

## Main definitions

* `DCAG.Cohomology.MixedDerivedTensor.sheafifyCommutesRestrictScalars`
* `DCAG.Cohomology.MixedDerivedTensor.tensorBaseChangeLinearIso`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.FlatChangeOfRings (ringSheafMap extendScalars sheafTensorFlipObjIso
  tensorRightExtendScalarsIso presheafExtendScalars baseChangeNatIsoOf)
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

universe u v w

namespace DCAG.Cohomology.MixedDerivedTensor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {O₁ O₂ : Sheaf J CommRingCat.{w}}

/-- The morphism from a presheaf of modules to its sheafification. -/
def toSheafifyVal (M : PresheafOfModules.{w} (ringSheaf O₂).obj) :
    M ⟶ ((moduleSheafification O₂).obj M).val :=
  (PresheafOfModules.sheafificationAdjunction
    (𝟙 (ringSheaf O₂).obj)).unit.app M

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- The morphism to the sheafification is natural. -/
lemma toSheafifyVal_naturality
    {M N : PresheafOfModules.{w} (ringSheaf O₂).obj} (ψ : M ⟶ N) :
    ψ ≫ toSheafifyVal N = toSheafifyVal M ≫
        (SheafOfModules.forget (ringSheaf O₂)).map
          ((moduleSheafification O₂).map ψ) :=
  (PresheafOfModules.sheafificationAdjunction
    (𝟙 (ringSheaf O₂).obj)).unit.naturality ψ

/-- The morphism from `M`, restricted to `O₁`, to its sheafification, restricted to `O₁`. -/
def restrictUnit (α : O₁ ⟶ O₂)
    (M : PresheafOfModules.{w} (ringSheaf O₂).obj) :
    (PresheafOfModules.restrictScalars
        (ringSheafMap α).hom).obj M ⟶
      (SheafOfModules.forget (ringSheaf O₁) ⋙
          PresheafOfModules.restrictScalars
            (𝟙 (ringSheaf O₁).obj)).obj
        ((SheafOfModules.restrictScalars.{w} (ringSheafMap α)).obj
          ((moduleSheafification O₂).obj M)) :=
  (PresheafOfModules.restrictScalars
    (ringSheafMap α).hom).map (toSheafifyVal M)

/-- On abelian groups it is the morphism to the sheafification. -/
lemma toPresheaf_map_restrictUnit (α : O₁ ⟶ O₂)
    (M : PresheafOfModules.{w} (ringSheaf O₂).obj) :
    (PresheafOfModules.toPresheaf (ringSheaf O₁).obj).map
        (restrictUnit α M) = CategoryTheory.toSheafify J M.presheaf :=
  rfl

/-- It is natural in `M`. -/
lemma restrictUnit_naturality (α : O₁ ⟶ O₂)
    {M N : PresheafOfModules.{w} (ringSheaf O₂).obj} (ψ : M ⟶ N) :
    (PresheafOfModules.restrictScalars
          (ringSheafMap α).hom).map ψ ≫ restrictUnit α N
      = restrictUnit α M ≫
          (SheafOfModules.forget (ringSheaf O₁) ⋙
            PresheafOfModules.restrictScalars
              (𝟙 (ringSheaf O₁).obj)).map
            ((SheafOfModules.restrictScalars.{w}
              (ringSheafMap α)).map
                ((moduleSheafification O₂).map ψ)) :=
  (PresheafOfModules.restrictScalars
    (ringSheafMap α).hom).map_comp _ _ ▸
      (PresheafOfModules.restrictScalars
        (ringSheafMap α).hom).congr_map
          (toSheafifyVal_naturality ψ)

/-- The morphism from the sheafification of the restriction of `M` to the restriction of the
sheafification of `M`. -/
def sheafifyRestrictHom (α : O₁ ⟶ O₂)
    (M : PresheafOfModules.{w} (ringSheaf O₂).obj) :
    (moduleSheafification O₁).obj
        ((PresheafOfModules.restrictScalars
          (ringSheafMap α).hom).obj M) ⟶
      (SheafOfModules.restrictScalars.{w} (ringSheafMap α)).obj
        ((moduleSheafification O₂).obj M) :=
  (PresheafOfModules.sheafificationHomEquiv
    (𝟙 (ringSheaf O₁).obj)).symm (restrictUnit α M)

/-- It is an isomorphism, because on abelian groups the unit is locally bijective. -/
instance isIso_sheafifyRestrictHom (α : O₁ ⟶ O₂)
    (M : PresheafOfModules.{w} (ringSheaf O₂).obj) :
    IsIso (sheafifyRestrictHom α M) :=
  DCAG.SheafOfModules.SliceSheafification.isIso_sheafificationHomEquiv_symm
    (𝟙 (ringSheaf O₁).obj) (restrictUnit α M)
    (by rw [toPresheaf_map_restrictUnit]; exact (J.W_toSheafify M.presheaf).isLocallyInjective)
    (by rw [toPresheaf_map_restrictUnit]; exact (J.W_toSheafify M.presheaf).isLocallySurjective)

/-- It corresponds to `restrictUnit` by the adjunction. -/
lemma homEquiv_sheafifyRestrictHom (α : O₁ ⟶ O₂)
    (M : PresheafOfModules.{w} (ringSheaf O₂).obj) :
    (PresheafOfModules.sheafificationAdjunction
        (𝟙 (ringSheaf O₁).obj)).homEquiv _ _ (sheafifyRestrictHom α M)
      = restrictUnit α M :=
  (PresheafOfModules.sheafificationHomEquiv
    (R := ringSheaf O₁)
    (𝟙 (ringSheaf O₁).obj)).apply_symm_apply _

/-- It is natural in `M`. -/
lemma sheafifyRestrictHom_naturality (α : O₁ ⟶ O₂)
    {M N : PresheafOfModules.{w} (ringSheaf O₂).obj} (ψ : M ⟶ N) :
    (moduleSheafification O₁).map
        ((PresheafOfModules.restrictScalars
          (ringSheafMap α).hom).map ψ) ≫ sheafifyRestrictHom α N
      = sheafifyRestrictHom α M ≫
          (SheafOfModules.restrictScalars.{w}
            (ringSheafMap α)).map
              ((moduleSheafification O₂).map ψ) := by
  apply ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (ringSheaf O₁).obj)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, homEquiv_sheafifyRestrictHom, restrictUnit_naturality,
    ← homEquiv_sheafifyRestrictHom, Adjunction.homEquiv_naturality_right]

/-- Sheafification commutes with restriction of scalars. -/
def sheafifyCommutesRestrictScalars (α : O₁ ⟶ O₂) :
    PresheafOfModules.restrictScalars
      (R := (ringSheaf O₁).obj)
      (R' := (ringSheaf O₂).obj)
      (ringSheafMap α).hom ⋙ moduleSheafification O₁
    ≅ moduleSheafification O₂ ⋙
        SheafOfModules.restrictScalars.{w}
          (R := ringSheaf O₁)
          (R' := ringSheaf O₂)
          (ringSheafMap α) :=
  NatIso.ofComponents
    (fun (M : PresheafOfModules.{w} (ringSheaf O₂).obj) ↦
      @asIso (SheafOfModules.{w} (ringSheaf O₁)) _ _ _
        (sheafifyRestrictHom α M) (isIso_sheafifyRestrictHom α M))
    fun ψ ↦ sheafifyRestrictHom_naturality α ψ

/-- The isomorphism `M ⊗_{O₁} G ≅ M ⊗_{O₂} (O₂ ⊗_{O₁} G)` of `O₁`-modules, natural in the
`O₂`-module `M`. -/
def tensorBaseChangeLinearIso (α : O₁ ⟶ O₂)
    (G : SheafOfModules.{w} (ringSheaf O₁)) :
    SheafOfModules.restrictScalars.{w} (ringSheafMap α) ⋙
        (sheafTensor.{u, v, w, w, w} O₁).flip.obj G
      ≅ (sheafTensor.{u, v, w, w, w} O₂).flip.obj
            ((extendScalars α).obj G) ⋙
          SheafOfModules.restrictScalars.{w} (ringSheafMap α) := by
  refine Functor.isoWhiskerLeft
      (SheafOfModules.restrictScalars.{w} (ringSheafMap α))
      (sheafTensorFlipObjIso O₁ G) ≪≫ ?_ ≪≫
    Functor.isoWhiskerRight
      (sheafTensorFlipObjIso O₂
        ((extendScalars α).obj G)).symm
      (SheafOfModules.restrictScalars.{w} (ringSheafMap α))
  refine Iso.trans ?_ (Functor.isoWhiskerLeft
    (SheafOfModules.forget (ringSheaf O₂))
    (Functor.isoWhiskerRight (tensorRightExtendScalarsIso α G)
      (SheafOfModules.restrictScalars.{w} (ringSheafMap α))))
  refine Iso.trans ?_ (Functor.isoWhiskerLeft
    (SheafOfModules.forget (ringSheaf O₂) ⋙
      DCAG.tensorRightOf O₂ ((presheafExtendScalars α).obj G.val))
          (sheafifyCommutesRestrictScalars α))
  exact (Functor.isoWhiskerLeft
    (SheafOfModules.forget (ringSheaf O₂))
    (Functor.isoWhiskerRight (baseChangeNatIsoOf α G)
      (moduleSheafification O₁))).symm

end DCAG.Cohomology.MixedDerivedTensor

end
