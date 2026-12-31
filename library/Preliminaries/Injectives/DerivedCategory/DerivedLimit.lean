/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Injectives/DerivedCategory/DerivedLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.HomotopyLimit
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.KInjective.Enlargement
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedTriangulated
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.Injectives.DerivedCategory.KInjectiveProducts
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion

/-!
# Right derived functors and derived limits

Let `F : A ⥤ B` be an additive functor from a Grothendieck abelian category to an abelian category
with exact countable products.

## Main results

* `DCAG.Injectives.isDerivedLimit_map_of_preservesProduct`: a triangulated functor that preserves
  the countable product in a derived limit preserves the derived limit.
* `DCAG.Injectives.rightDerivedFunctor_isTriangulated`: the right derived functor of `F` is
  triangulated.
* `DCAG.Injectives.isDerivedLimit_map_rightDerivedFunctor`: it preserves derived limits if `F`
  preserves countable products.

## References

* [Stacks Project, Tag 08U1](https://stacks.math.columbia.edu/tag/08U1)
-/

@[expose] public section

universe w w₁ w₂ v₁ v₂ u₁ u₂

namespace DCAG.Injectives

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

/-- Let `K` be a derived limit of `X` with structure morphism `p`, and let `G` be a triangulated
functor that preserves the product of the `Xₙ`. Then `G(K)` is a derived limit of `G(X)`, with
structure morphism the composition of `G(p)` and the comparison morphism of the products. -/
lemma isDerivedLimit_map_of_preservesProduct
    {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    [HasZeroObject C] [HasZeroObject D]
    [HasShift C ℤ] [HasShift D ℤ] [Preadditive C] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D]
    (G : C ⥤ D) [G.CommShift ℤ] [G.IsTriangulated]
    (X : ℕᵒᵖ ⥤ C) [HasProduct fun n : ℕ ↦ X.obj ⟨n⟩]
    [PreservesLimit (Discrete.functor (fun n : ℕ ↦ X.obj ⟨n⟩)) G]
    [HasProduct fun n : ℕ ↦ G.obj (X.obj ⟨n⟩)]
    (K : C) (p : K ⟶ ∏ᶜ fun n : ℕ ↦ X.obj ⟨n⟩)
    (hK : ∃ δ : (∏ᶜ fun n : ℕ ↦ X.obj ⟨n⟩) ⟶ K⟦(1 : ℤ)⟧,
      Triangle.mk p (Pi.lift fun n : ℕ ↦ Pi.π (fun n : ℕ ↦ X.obj ⟨n⟩) n -
        Pi.π (fun n : ℕ ↦ X.obj ⟨n⟩) (n + 1) ≫
          X.map (homOfLE (Nat.le_succ n)).op) δ ∈ distTriang C) :
    ∃ δ : (∏ᶜ fun n : ℕ ↦ G.obj (X.obj ⟨n⟩)) ⟶ (G.obj K)⟦(1 : ℤ)⟧,
      Triangle.mk (G.map p ≫ piComparison G (fun n : ℕ ↦ X.obj ⟨n⟩))
        (Pi.lift fun n : ℕ ↦ Pi.π (fun n : ℕ ↦ G.obj (X.obj ⟨n⟩)) n -
          Pi.π (fun n : ℕ ↦ G.obj (X.obj ⟨n⟩)) (n + 1) ≫
            G.map (X.map (homOfLE (Nat.le_succ n)).op)) δ ∈ distTriang D := by
  obtain ⟨δ, hT⟩ := hK
  let P (n : ℕ) : C := X.obj ⟨n⟩
  let d : (∏ᶜ P) ⟶ ∏ᶜ P := Pi.lift (fun n ↦ Pi.π P n -
    Pi.π P (n + 1) ≫ X.map (homOfLE (Nat.le_succ n)).op)
  let d' : (∏ᶜ fun n ↦ G.obj (P n)) ⟶ ∏ᶜ fun n ↦ G.obj (P n) := Pi.lift (fun n ↦
    Pi.π (fun n ↦ G.obj (P n)) n - Pi.π (fun n ↦ G.obj (P n)) (n + 1) ≫
      G.map (X.map (homOfLE (Nat.le_succ n)).op))
  let e := asIso (piComparison G P)
  have hd : G.map d ≫ e.hom = e.hom ≫ d' := Pi.hom_ext _ _ fun n ↦ by
    simp only [e, d, d', asIso_hom, Category.assoc, piComparison_comp_π, Pi.lift_comp_π,
      Preadditive.comp_sub, piComparison_comp_π_assoc]
    rw [← G.map_comp, Pi.lift_comp_π, G.map_sub, G.map_comp]
  refine ⟨e.inv ≫ G.map δ ≫ (G.commShiftIso (1 : ℤ)).hom.app K, isomorphic_distinguished _
    (G.map_distinguished _ hT) _ (Triangle.isoMk _ _ (Iso.refl _) e.symm e.symm ?_ ?_ ?_)⟩
  · change (G.map p ≫ e.hom) ≫ e.inv = 𝟙 _ ≫ G.map p
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · change d' ≫ e.inv = e.inv ≫ G.map d
    rw [← cancel_epi e.hom, e.hom_inv_id_assoc, ← Category.assoc, ← hd, Category.assoc,
      e.hom_inv_id, Category.comp_id]
  · dsimp [Functor.mapTriangle]
    rw [(shiftFunctor D (1 : ℤ)).map_id]
    simp only [Category.comp_id]

variable {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B]
  [IsGrothendieckAbelian.{w} A]
  [HasProductsOfShape ℕ B] [HasExactLimitsOfShape (Discrete ℕ) B]
  (F : A ⥤ B) [F.Additive] [PreservesLimitsOfShape (Discrete ℕ) F]
  (RF : DerivedCategory A ⥤ DerivedCategory B)
  (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ RF)
  [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]

/-- A K-injective complex that represents an object of the derived category. -/
private noncomputable def resolution (Y : DerivedCategory A) : CochainComplex A ℤ :=
  (kInjectiveResolutionFunctor A).obj (DerivedCategory.Q.objPreimage Y)

/-- The isomorphism between the image of `resolution Y` in the derived category and `Y`. -/
private noncomputable def resolutionIso (Y : DerivedCategory A) :
    DerivedCategory.Q.obj (resolution Y) ≅ Y :=
  (asIso (DerivedCategory.Q.map ((kInjectiveResolutionInclusion A).app
    (DerivedCategory.Q.objPreimage Y)))).symm ≪≫ DerivedCategory.Q.objObjPreimageIso Y

/-- The complex `resolution Y` is K-injective. -/
private lemma resolution_isKInjective (Y : DerivedCategory A) :
    (resolution Y).IsKInjective := by
  dsimp [resolution]
  infer_instance

/-- A product indexed by `ULift ℕ` is a product indexed by `ℕ`. -/
def isLimitFanMkULiftDown {C : Type u₁} [Category.{v₁} C] {f : ULift.{w} ℕ → C}
    {c : Fan f} (hc : IsLimit c) : IsLimit (Fan.mk c.pt fun n : ℕ ↦ c.proj ⟨n⟩) :=
  Fan.IsLimit.mk _ (fun s ↦ hc.lift (Fan.mk s.pt fun n ↦ s.proj n.down))
    (fun s n ↦ hc.fac (Fan.mk s.pt fun n ↦ s.proj n.down) ⟨⟨n⟩⟩)
    (fun s m hm ↦ hc.hom_ext fun ⟨⟨n⟩⟩ ↦ by
      rw [hc.fac]
      exact hm n)

/-- The product of countably many K-injective complexes is their product in the derived category. -/
noncomputable def isLimitQMapFanPiOfIsKInjective (I : ℕ → CochainComplex A ℤ)
    (hI : ∀ n, (I n).IsKInjective) :
    IsLimit (Fan.mk (DerivedCategory.Q.obj (∏ᶜ I))
      fun n ↦ DerivedCategory.Q.map (Pi.π I n)) := by
  let IT : ULift.{w} ℕ → CochainComplex A ℤ := fun n ↦ I n.down
  let cT := productFanInDerivedCategory IT
  let hcT : IsLimit cT :=
    Classical.choice (isLimit_productFanInDerivedCategory (A := A) IT fun n ↦ hI n.down)
  let pT : Fan I := Fan.mk (∏ᶜ IT) fun n ↦ Pi.π IT ⟨n⟩
  let hpT : IsLimit pT := isLimitFanMkULiftDown (productIsProduct IT)
  refine IsLimit.ofIsoLimit (isLimitFanMkULiftDown hcT) (Cone.ext
    (DerivedCategory.Q.mapIso (hpT.conePointUniqueUpToIso (productIsProduct I))) ?_)
  rintro ⟨n⟩
  dsimp [cT, productFanInDerivedCategory]
  rw [← DerivedCategory.Q.map_comp]
  congr 1
  exact (hpT.conePointUniqueUpToIso_hom_comp (productIsProduct I) ⟨n⟩).symm

include F α in
/-- The right derived functor of `F` preserves the product of the images of countably many
K-injective complexes. -/
lemma preservesLimit_discrete_Q_of_isKInjective (I : ℕ → CochainComplex A ℤ)
    (hI : ∀ n, (I n).IsKInjective) :
    PreservesLimit (Discrete.functor fun n ↦ DerivedCategory.Q.obj (I n)) RF := by
  apply preservesLimit_of_preserves_limit_cone (isLimitQMapFanPiOfIsKInjective I hI)
  let FB := F.mapHomologicalComplex (ComplexShape.up ℤ)
  let J : ℕ → CochainComplex B ℤ := fun n ↦ FB.obj (I n)
  have : PreservesLimitsOfShape (Discrete ℕ) FB := inferInstance
  have : (∏ᶜ I).IsKInjective := KInjectiveProduct.product_mathlib_isKInjective I hI
  have : IsIso ((complexUnit F RF α).app (∏ᶜ I)) := isIso_complexUnit_app F RF α _
  have (n : ℕ) : IsIso ((complexUnit F RF α).app (I n)) := by
    have := hI n
    exact isIso_complexUnit_app F RF α _
  let β : DerivedCategory.Q.obj (∏ᶜ J) ≅ RF.obj (DerivedCategory.Q.obj (∏ᶜ I)) :=
    (DerivedCategory.Q.mapIso (asIso (piComparison FB I))).symm ≪≫
      asIso ((complexUnit F RF α).app (∏ᶜ I))
  let d := DerivedCategory.productFan J
  let hd := Classical.choice (DerivedCategory.nonempty_isLimit_productFan J)
  let eJ : Discrete.functor (fun n ↦ DerivedCategory.Q.obj (J n)) ≅
      Discrete.functor (fun n ↦ DerivedCategory.Q.obj (I n)) ⋙ RF :=
    Discrete.natIso (fun n ↦ asIso ((complexUnit F RF α).app (I n.as)))
  refine IsLimit.ofIsoLimit ((IsLimit.postcomposeHomEquiv eJ d).symm hd) (Cone.ext β ?_)
  rintro ⟨n⟩
  dsimp [d, DerivedCategory.productFan, β, eJ]
  change DerivedCategory.Q.map (Pi.π J n) ≫ (complexUnit F RF α).app (I n) =
    (DerivedCategory.Q.map (inv (piComparison FB I)) ≫
      (complexUnit F RF α).app (∏ᶜ I)) ≫ RF.map (DerivedCategory.Q.map (Pi.π I n))
  rw [Category.assoc, ← dsimp% (complexUnit F RF α).naturality (Pi.π I n),
    ← Category.assoc, ← DerivedCategory.Q.map_comp,
    show inv (piComparison FB I) ≫ FB.map (Pi.π I n) = Pi.π J n by
      rw [← piComparison_comp_π FB I n, IsIso.inv_hom_id_assoc]]

include F α in
/-- The right derived functor of `F` preserves countable products. -/
lemma preservesLimit_discrete_of_isRightDerivedFunctor
    (G : Functor (Discrete ℕ) (DerivedCategory A)) :
    PreservesLimit G RF := by
  let I : ℕ → CochainComplex A ℤ := fun n ↦ resolution (G.obj ⟨n⟩)
  let e : Discrete.functor (fun n : ℕ ↦ DerivedCategory.Q.obj (I n)) ≅ G :=
    Discrete.natIso (fun n ↦ resolutionIso (G.obj n))
  have := preservesLimit_discrete_Q_of_isKInjective F RF α I fun n ↦ resolution_isKInjective _
  exact preservesLimit_of_iso_diagram RF e

omit [HasProductsOfShape ℕ B] [HasExactLimitsOfShape (Discrete ℕ) B]
  [PreservesLimitsOfShape (Discrete ℕ) F] in
include F α in
/-- The right derived functor of an additive functor on a Grothendieck abelian category is
triangulated. -/
lemma rightDerivedFunctor_isTriangulated :
    let := Functor.IsRightDerivedFunctor.commShift RF α
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) ℤ
    RF.IsTriangulated := by
  let := Functor.IsRightDerivedFunctor.commShift RF α
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) ℤ
  apply Functor.isTriangulated_of_leftExtension RF α
  intro X Y f
  let I := resolution X
  let J := resolution Y
  have : I.IsKInjective := resolution_isKInjective X
  have : J.IsKInjective := resolution_isKInjective Y
  let eI : DerivedCategory.Qh.obj ((HomotopyCategory.quotient A (.up ℤ)).obj I) ≅ X :=
    (DerivedCategory.quotientCompQhIso A).app I ≪≫ resolutionIso X
  let eJ : DerivedCategory.Qh.obj ((HomotopyCategory.quotient A (.up ℤ)).obj J) ≅ Y :=
    (DerivedCategory.quotientCompQhIso A).app J ≪≫ resolutionIso Y
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient A (.up ℤ)).obj I) J).surjective (eI.hom ≫ f ≫ eJ.inv)
  obtain ⟨Z, g₂, g₃, hT⟩ := distinguished_cocone_triangle g
  have hZ := (HomotopyCategory.subcategoryAcyclic A).rightOrthogonal.ext_of_isTriangulatedClosed₃
    _ hT (CochainComplex.IsKInjective.rightOrthogonal I)
    (CochainComplex.IsKInjective.rightOrthogonal J)
  obtain ⟨L, rfl⟩ := HomotopyCategory.quotient_obj_surjective Z
  have : CochainComplex.IsKInjective L := (CochainComplex.isKInjective_iff_rightOrthogonal L).2 hZ
  exact ⟨Triangle.mk g g₂ g₃, hT, rightDerivedUnit_isIso_at_kInjective _ RF α I,
    rightDerivedUnit_isIso_at_kInjective _ RF α J, rightDerivedUnit_isIso_at_kInjective _ RF α L,
    ⟨Arrow.isoMk eI eJ (by simp [hg])⟩⟩

include F α in
/-- Let `F` be an additive functor from a Grothendieck abelian category to an abelian category
with exact countable products, and suppose that `F` preserves countable products. Then the right
derived functor of `F` preserves derived limits: if `K` is a derived limit of `X` with structure
morphism `p`, then `RF(K)` is one of `RF(X)`, with structure morphism the composition of `RF(p)`
and the comparison morphism of the products. -/
@[stacks 08U1]
theorem isDerivedLimit_map_rightDerivedFunctor (X : ℕᵒᵖ ⥤ DerivedCategory A)
    [HasProduct fun n : ℕ ↦ X.obj ⟨n⟩] (K : DerivedCategory A)
    (p : K ⟶ ∏ᶜ fun n : ℕ ↦ X.obj ⟨n⟩)
    (hK : ∃ δ : (∏ᶜ fun n : ℕ ↦ X.obj ⟨n⟩) ⟶ K⟦(1 : ℤ)⟧,
      Triangle.mk p (Pi.lift fun n : ℕ ↦ Pi.π (fun n : ℕ ↦ X.obj ⟨n⟩) n -
        Pi.π (fun n : ℕ ↦ X.obj ⟨n⟩) (n + 1) ≫
          X.map (homOfLE (Nat.le_succ n)).op) δ ∈ distTriang (DerivedCategory A)) :
    ∃ h : HasProduct (fun n : ℕ ↦ RF.obj (X.obj ⟨n⟩)),
      letI := h
      ∃ δ : (∏ᶜ fun n : ℕ ↦ RF.obj (X.obj ⟨n⟩)) ⟶ (RF.obj K)⟦(1 : ℤ)⟧,
        Triangle.mk (RF.map p ≫ piComparison RF (fun n : ℕ ↦ X.obj ⟨n⟩))
          (Pi.lift fun n : ℕ ↦ Pi.π (fun n : ℕ ↦ RF.obj (X.obj ⟨n⟩)) n -
            Pi.π (fun n : ℕ ↦ RF.obj (X.obj ⟨n⟩)) (n + 1) ≫
              RF.map (X.map (homOfLE (Nat.le_succ n)).op)) δ ∈
          distTriang (DerivedCategory B) := by
  let := Functor.IsRightDerivedFunctor.commShift RF α
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) ℤ
  have := rightDerivedFunctor_isTriangulated F RF α
  have := preservesLimit_discrete_of_isRightDerivedFunctor F RF α
    (Discrete.functor (fun n : ℕ ↦ X.obj ⟨n⟩))
  let h : HasProduct (fun n : ℕ ↦ RF.obj (X.obj ⟨n⟩)) :=
    ⟨⟨_, isLimitOfHasProductOfPreservesLimit RF (fun n : ℕ ↦ X.obj ⟨n⟩)⟩⟩
  exact ⟨h, isDerivedLimit_map_of_preservesProduct RF X K p hK⟩

end DCAG.Injectives
