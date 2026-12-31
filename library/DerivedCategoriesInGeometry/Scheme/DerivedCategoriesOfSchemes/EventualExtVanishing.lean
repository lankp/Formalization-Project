/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/EventualExtVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.IndexHomUniverse
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import SchemeTheory.LimitsOfSchemes.AffineTilde
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Pullback
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import Preliminaries.DerivedCategories.Generators
public import Preliminaries.CommutativeAlgebra.ModuleLimits.MapDescent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Pushforward
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.DerivedRestrictUnit
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.ExtSequence
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Restriction
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleAdjunction
public import SchemeTheory.CohomologyOfSchemes.AffineVanishingQuasicoherentComplex
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import SchemeTheory.PropertiesOfSchemes.Scheme.QuasiCoherent.LocallyFreeSite

/-!
# Vanishing of Ext from a finite locally free module: the steps of the induction

Let `X` be a quasi-compact and quasi-separated scheme and `E` a bounded complex of `𝒪_X`-modules
with quasi-coherent cohomology. There is an integer `n₀` such that `Ext^n(ℰ, E) = 0` for every
finite locally free module `ℰ` and `n ≥ n₀` [Stacks, Tag 08EF]. This file has the steps of the
proof: the induction over a cover by two opens, and the affine case.

## Main definitions

* `DCAG.DerivedQCoh.derivedRestrictCompIso`: restriction along an isomorphism of schemes and its
  inverse is the identity on `D(𝒪_X)`.
* `DCAG.DerivedQCoh.derivedRestrictionIso`: two descriptions of the restriction of `D(𝒪_X)` to an
  open agree.

## Main results

* `DCAG.DerivedQCoh.subsingleton_hom_of_cover`: a group `Hom(A, E⟦n + 1⟧)` over `U ∪ V` vanishes if
  it does over `U` and `V` and `Hom(A, E⟦n⟧)` vanishes over `U ∩ V`.
* `DCAG.DerivedQCoh.isLE_derivedGlobalSectionsOver_obj`: on an affine scheme `RΓ` preserves upper
  bounds of complexes with quasi-coherent cohomology.
* `DCAG.DerivedQCoh.exists_projective_tilde_iso`: a finite locally free sheaf on `Spec R` comes from
  a projective module.
* `DCAG.DerivedQCoh.subsingleton_hom_single_shift_of_projective`: `Hom(P, M⟦n⟧) = 0` if `P` is
  projective and `M` lies in degrees `< n`.

## References

* [Stacks Project, Tag 08EF](https://stacks.math.columbia.edu/tag/08EF)
* [Stacks Project, Tag 08BW](https://stacks.math.columbia.edu/tag/08BW)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ExtensionByZeroModules
open DCAG.Duality.OpenImmersion (derivedRestrict)
open DCAG.DerivedCategoryComparisons (mapDerivedCategoryCompIso mapDerivedCategoryIsoOfNatIso)

universe u

namespace DCAG.DerivedQCoh

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

section Restriction

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]

/-- The restriction of a finite locally free sheaf of modules along an open immersion is finite
locally free. -/
theorem isFiniteLocallyFree_restrict (F : Y.Modules)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} F) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.restrictFunctor f).obj F) :=
  (DCAG.Modules.isFiniteLocallyFree_iff_localGenerators _).1
    (((DCAG.Modules.isFiniteLocallyFree_iff_localGenerators F).2 hF).restrict f)

end Restriction

/-- If `Hom(A', B')` has at most one element and `A ≅ A'`, `B ≅ B'`, then so does `Hom(A, B)`. -/
theorem subsingleton_hom_of_iso {C : Type*} [Category* C] {A B A' B' : C}
    (e : A ≅ A') (e' : B ≅ B') (h : Subsingleton (A' ⟶ B')) : Subsingleton (A ⟶ B) :=
  ⟨fun _f _g ↦ (e.homCongr e').injective (h.elim _ _)⟩

/-! ### Transport along an isomorphism of schemes -/

section Transport

variable {A B : Scheme.{u}} (e : A ≅ B)

/-- Restriction along the inverse of an isomorphism of schemes and then along the isomorphism is the
identity on `D(𝒪_A)`. -/
def derivedRestrictCompIso :
    derivedRestrict e.inv ⋙ derivedRestrict e.hom ≅ 𝟭 (DerivedCategory A.Modules) :=
  (mapDerivedCategoryCompIso (Scheme.Modules.restrictFunctor e.inv)
      (Scheme.Modules.restrictFunctor e.hom)).symm ≪≫
    mapDerivedCategoryIsoOfNatIso _ _
      ((Scheme.Modules.restrictFunctorComp e.hom e.inv).symm ≪≫
        Scheme.Modules.restrictFunctorCongr e.hom_inv_id ≪≫
        Scheme.Modules.restrictFunctorId) ≪≫
    DCAG.Homology.mapDerivedCategoryIdIso (C₁ := A.Modules)

/-- Restriction along an isomorphism of schemes is faithful on `D(𝒪_A)`. -/
theorem derivedRestrict_faithful : (derivedRestrict e.inv).Faithful :=
  Functor.Faithful.of_comp_iso (derivedRestrictCompIso e)

end Transport

/-! ### Mayer--Vietoris -/

section MayerVietoris

/-- The comparison `Γ(U, W) ≅ Γ(Y, U.ι(W))` for the inclusion of an open subscheme is the identity.
-/
theorem appIso_ι_inv {Y : Scheme.{u}} (U : Y.Opens) (W : U.toScheme.Opens) :
    (U.ι.appIso W).inv = 𝟙 _ :=
  congrArg Iso.inv (Scheme.Opens.ι_appIso U W)

/-- The functor `DCAG.ExtensionByZero.derivedRestriction` is the restriction along the inclusion of
the open subscheme. -/
theorem derivedRestriction_eq {Y : Scheme.{u}} (U : Y.Opens) :
    DCAG.ExtensionByZero.derivedRestriction Y.ringCatSheaf U = derivedRestrict U.ι :=
  Functor.mapDerivedCategory.congr_simp _ _
    (DCAG.Duality.OpenImmersion.jStar_eq_restrictFunctor Y U)

/-- The functor `DCAG.ExtensionByZero.derivedRestriction` is isomorphic to the restriction along the
inclusion of the open subscheme. -/
def derivedRestrictionIso {Y : Scheme.{u}} (U : Y.Opens) :
    DCAG.ExtensionByZero.derivedRestriction Y.ringCatSheaf U ≅ derivedRestrict U.ι :=
  eqToIso (derivedRestriction_eq U)

/-- Let `Y = U ∪ V`. If `Hom(A, E⟦n + 1⟧)` vanishes over `U` and over `V`, and `Hom(A, E⟦n⟧)`
vanishes over `U ∩ V`, then `Hom(A, E⟦n + 1⟧)` vanishes over `Y`. -/
theorem subsingleton_hom_of_cover {Y : Scheme.{u}} (U V : Y.Opens) (hUV : U ⊔ V = ⊤)
    (A E : DerivedCategory Y.Modules) (n : ℤ)
    (hU : Subsingleton ((derivedRestrict U.ι).obj A ⟶ ((derivedRestrict U.ι).obj E)⟦n + 1⟧))
    (hV : Subsingleton ((derivedRestrict V.ι).obj A ⟶ ((derivedRestrict V.ι).obj E)⟦n + 1⟧))
    (hW : Subsingleton ((derivedRestrict (U ⊓ V).ι).obj A ⟶
      ((derivedRestrict (U ⊓ V).ι).obj E)⟦n⟧)) :
    Subsingleton (A ⟶ E⟦n + 1⟧) := by
  have key : ∀ (W : Y.Opens) (m : ℤ),
      Subsingleton ((derivedRestrict W.ι).obj A ⟶ ((derivedRestrict W.ι).obj E)⟦m⟧) →
      Subsingleton ((DCAG.ExtensionByZero.derivedRestriction Y.ringCatSheaf W).obj A ⟶
        ((DCAG.ExtensionByZero.derivedRestriction Y.ringCatSheaf W).obj E)⟦m⟧) :=
    fun W m ↦ subsingleton_hom_of_iso ((derivedRestrictionIso W).app A)
      ((shiftFunctor _ m).mapIso ((derivedRestrictionIso W).app E))
  have hU' := key U _ hU
  have hV' := key V _ hV
  have hW' := key (U ⊓ V) _ hW
  obtain ⟨r, d, δ, hex⟩ :=
    DCAG.ExtensionByZero.exists_mayerVietoris_ext_longExactSequence Y.ringCatSheaf U V hUV A E
  refine ⟨fun f g ↦ ?_⟩
  obtain ⟨y, hy⟩ := ((hex n).2.2 f).mp (Prod.ext (hU'.elim _ _) (hV'.elim _ _))
  obtain ⟨z, hz⟩ := ((hex n).2.2 g).mp (Prod.ext (hU'.elim _ _) (hV'.elim _ _))
  rw [← hy, ← hz, hW'.elim y z]

end MayerVietoris

/-! ### The affine case -/

section Affine

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- On an affine scheme derived global sections preserve upper bounds of complexes with
quasi-coherent cohomology. -/
theorem isLE_derivedGlobalSectionsOver_obj [IsAffine X]
    (E : DerivedCategory X.Modules) (b : ℤ) (hE : E.IsLE b)
    (hcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent) :
    ((derivedGlobalSectionsOver f).obj E).IsLE b := by
  have key := AlgebraicGeometry.isLE_rightDerivedFunctor_obj_of_isZero_rightDerivedPlus
    X (AlgebraicGeometry.secsOver f) (AlgebraicGeometry.derSecs f)
    (AlgebraicGeometry.derSecsUnit f) 1
    (fun M hM p hp ↦
      AlgebraicGeometry.isZero_rightDerivedPlus_secsOver f M hM p (by exact_mod_cast hp))
    E hcoh b hE
  rwa [show b + ((1 : ℕ) : ℤ) - 1 = b by ring] at key

/-- A finite locally free sheaf of modules is quasi-coherent. -/
theorem isQuasicoherent_of_isFiniteLocallyFree {Y : Scheme.{u}} (F : Y.Modules)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} F) :
    F.IsQuasicoherent := by
  obtain ⟨q, hq, hfin⟩ := hF.exists_isFiniteLocallyFreeData
  exact q.quasiCoherentData.isQuasicoherent

/-- A finite locally free sheaf of modules on `Spec R` is the sheaf attached to a projective module.
-/
theorem exists_projective_tilde_iso (R : CommRingCat.{u}) (F : (Spec R).Modules)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} F) :
    ∃ P : ModuleCat.{u} R, Module.Projective R P ∧
      Nonempty (AlgebraicGeometry.tilde P ≅ F) := by
  have hIso : IsIso F.fromTildeΓ :=
    (isQuasicoherent_iff_isIso_fromTildeΓ F).mp (isQuasicoherent_of_isFiniteLocallyFree F hF)
  let eΓ : AlgebraicGeometry.tilde (AlgebraicGeometry.moduleSpecΓFunctor.obj F) ≅ F :=
    @asIso _ _ _ _ F.fromTildeΓ hIso
  refine ⟨AlgebraicGeometry.moduleSpecΓFunctor.obj F, ?_, ⟨eΓ⟩⟩
  have h₁ : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (AlgebraicGeometry.tilde (AlgebraicGeometry.moduleSpecΓFunctor.obj F)) :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso eΓ.symm
  exact ((Module.isFiniteLocallyFree_iff_finite_projective (R : Type u)
    (AlgebraicGeometry.moduleSpecΓFunctor.obj F)).mp
      ((AlgebraicGeometry.isFiniteLocallyFree_tilde_iff (R : Type u)
        (AlgebraicGeometry.moduleSpecΓFunctor.obj F)).mp
        ((Scheme.Modules.isFiniteLocallyFree_iff _).mpr h₁))).2

/-- If `P` is a projective module and `M` lies in degrees `≤ b < n`, then `Hom(P, M⟦n⟧) = 0`. -/
theorem subsingleton_hom_single_shift_of_projective {B : Type u} [CommRing B]
    (P : ModuleCat.{u} B) [CategoryTheory.Projective P]
    (M : DerivedCategory (ModuleCat.{u} B)) (b n : ℤ) [M.IsLE b] (hbn : b < n) :
    Subsingleton ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj P ⟶ M⟦n⟧) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := M.exists_iso_Q_obj_of_isLE b
  have hK' :
      ((shiftFunctor (CochainComplex (ModuleCat.{u} B) ℤ) n).obj K).IsStrictlyLE (b - n) :=
    K.isStrictlyLE_shift b n (b - n) (by lia)
  let e₁ : (DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj P ≅
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{u} B) 0).obj P) :=
    (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} B) 0).app P
  let e₂ : M⟦n⟧ ≅
      DerivedCategory.Q.obj ((shiftFunctor (CochainComplex (ModuleCat.{u} B) ℤ) n).obj K) :=
    (shiftFunctor (DerivedCategory (ModuleCat.{u} B)) n).mapIso e ≪≫
      ((DerivedCategory.Q.commShiftIso n).app K).symm
  have key : ∀ g : (DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj P ⟶ M⟦n⟧,
      e₁.inv ≫ g ≫ e₂.hom = 0 := fun g ↦
    DerivedCategory.from_singleFunctor_obj_eq_zero_of_projective (e₁.inv ≫ g ≫ e₂.hom)
      (b - n) (by lia)
  refine ⟨fun g h ↦ (cancel_mono e₂.hom).1 ((cancel_epi e₁.inv).1 ?_)⟩
  rw [key g, key h]

end Affine

end DCAG.DerivedQCoh

end
