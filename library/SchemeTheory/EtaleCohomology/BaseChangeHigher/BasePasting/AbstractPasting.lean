/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/BaseChangeHigher/BasePasting/AbstractPasting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMap
public import Preliminaries.DerivedCategories.DerivedCategory.BaseChangeBoundedBelow
public import Preliminaries.DerivedCategories.Shift.ComputesShift

/-!
# The base change map of a composition of squares

Let `F`, `F'`, `F''` be the vertical and `G`, `G'`, `H`, `H'` the horizontal functors of two squares
with common side `F'`, and let `G`, `G'`, `H` and `H'` be exact. The base change map of the composed
square on derived categories is the composition of those of the two squares.

## Main definitions

* `DCAG.Cohomology.BaseChange.pasteTrans`: the transformation of the composed square.
* `DCAG.Cohomology.BaseChange.exactDerivedCompIso`: `R(H ∘ G) ≅ RH ∘ RG` for exact functors.

## Main results

* `DCAG.Cohomology.BaseChange.derived_paste_app`: the base change map of the composed square.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Cohomology.BaseChange

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Diagram

variable {𝒞 : Type*} [Category* 𝒞]

/-- A composition of morphisms that five commutative diagrams rewrite. -/
private theorem comp_eq_comp_of_five_squares {X₀ X₁ X₂ X₃ X₄ X₅ X₆ Y₁ Y₂ Y₃ Z₁ W₁ W₂ : 𝒞}
    {a₁ : X₀ ⟶ X₁} {a₂ : X₁ ⟶ X₂} {a₃ : X₂ ⟶ X₃} {a₄ : X₃ ⟶ X₄}
    {c₁ : X₄ ⟶ X₅} {c₂ : X₅ ⟶ X₆}
    {b₁ : X₀ ⟶ Y₁} {b₂ : Y₁ ⟶ Y₂} {b₃ : Y₂ ⟶ Y₃} {b₄ : Y₃ ⟶ X₄}
    {d₁ : Y₃ ⟶ Z₁} {d₂ : Z₁ ⟶ X₅}
    {e₂ : Y₁ ⟶ W₁} {e₃ : W₁ ⟶ W₂} {e₄ : W₂ ⟶ Z₁}
    {q : X₀ ⟶ W₁} {w : W₂ ⟶ X₆}
    (h₁ : a₁ ≫ a₂ ≫ a₃ ≫ a₄ = b₁ ≫ b₂ ≫ b₃ ≫ b₄)
    (h₂ : b₄ ≫ c₁ = d₁ ≫ d₂)
    (h₃ : b₂ ≫ b₃ ≫ d₁ = e₂ ≫ e₃ ≫ e₄)
    (h₄ : e₄ ≫ d₂ ≫ c₂ = w)
    (h₅ : b₁ ≫ e₂ = q) :
    a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ c₁ ≫ c₂ = q ≫ e₃ ≫ w := by
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄, reassoc_of% h₅]

end Diagram

section Degreewise

variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
  [Abelian A] [Abelian B] [Abelian D]
  (F : A ⥤ B) (G : B ⥤ D) [F.Additive] [G.Additive]

/-- The functor of `G ∘ F` on bounded below homotopy categories is the composition, on objects. -/
theorem mapHomotopyCategoryPlus_comp_obj (K : HomotopyCategory.Plus A) :
    (F ⋙ G).mapHomotopyCategoryPlus.obj K =
      G.mapHomotopyCategoryPlus.obj (F.mapHomotopyCategoryPlus.obj K) := rfl

/-- The isomorphism of the functor of `G ∘ F` on homotopy categories with the composition is the
identity. -/
theorem map_mapHomotopyCategoryPlusCompIso_hom_app {T : Type*} [Category* T]
    (Φ : HomotopyCategory.Plus D ⥤ T) (K : HomotopyCategory.Plus A) :
    Φ.map ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).hom.app K) =
      𝟙 (Φ.obj (G.mapHomotopyCategoryPlus.obj (F.mapHomotopyCategoryPlus.obj K))) :=
  Φ.map_id _

/-- The inverse of the isomorphism of the functor of `G ∘ F` with the composition is the identity.
-/
theorem map_mapHomotopyCategoryPlusCompIso_inv_app {T : Type*} [Category* T]
    (Φ : HomotopyCategory.Plus D ⥤ T) (K : HomotopyCategory.Plus A) :
    Φ.map ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).inv.app K) =
      𝟙 (Φ.obj (G.mapHomotopyCategoryPlus.obj (F.mapHomotopyCategoryPlus.obj K))) :=
  Φ.map_id _

end Degreewise

section Abstract

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C]
  (F : A ⥤ B) (F' : C ⥤ D) (G : B ⥤ D) (G' : A ⥤ C)
  [F.Additive] [F'.Additive] [G.Additive] [G'.Additive]

/-- The transformation `RG(F(K)) ⟶ RG(RF(K))` for a bounded below complex `K`. -/
def compUnit :
    (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) ⋙ G.rightDerivedFunctorPlus ⟶
      DerivedCategory.Plus.Qh ⋙ (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus) :=
  Functor.whiskerRight F.rightDerivedFunctorPlusUnith G.rightDerivedFunctorPlus ≫
    (Functor.associator _ _ _).hom

/-- The composition `RG ∘ RF` is a right derived functor of `RG ∘ F`. -/
instance isRightDerivedFunctor_compUnit :
    (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus).IsRightDerivedFunctor
      (compUnit F G) (HomotopyCategory.Plus.quasiIso A) :=
  (HomotopyCategory.Plus.localizerMorphism_derives _).isRightDerivedFunctor_of_isIso
    (compUnit F G) (fun K ↦ by dsimp [compUnit]; infer_instance)

/-- `compUnit` at a complex `K` is `RG` of `F(K) ⟶ RF(K)`. -/
theorem compUnit_app (K : HomotopyCategory.Plus A) :
    (compUnit F G).app K =
      G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnith.app K) := by
  simp [compUnit]

variable (τ : F ⋙ G ⟶ G' ⋙ F')
  (e : G.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
    DerivedCategory.Plus.Qh ⋙ G.rightDerivedFunctorPlus)

/-- The transformation `derived` at a complex, after `RG(F(K)) ⟶ RG(RF(K))`, is `onHomotopy`. -/
@[reassoc]
theorem derived_fac_app (K : HomotopyCategory.Plus A) :
    G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnith.app K) ≫
        (derived F F' G G' τ e).app (DerivedCategory.Plus.Qh.obj K) =
      (onHomotopy F F' G G' τ e).app K := by
  have h := NatTrans.congr_app (derived_fac F F' G G' τ e) K
  simpa using h

/-- The transformation `onHomotopy` at a complex. -/
theorem onHomotopy_app (K : HomotopyCategory.Plus A) :
    (onHomotopy F F' G G' τ e).app K =
      e.inv.app (F.mapHomotopyCategoryPlus.obj K) ≫
        DerivedCategory.Plus.Qh.map ((mapPlus τ).app K) ≫
        F'.rightDerivedFunctorPlusUnith.app (G'.mapHomotopyCategoryPlus.obj K) ≫
        F'.rightDerivedFunctorPlus.map (G'.rightDerivedFunctorPlusUnith.app K) := by
  have h : (onHomotopy F F' G G' τ e).app K =
      e.inv.app (F.mapHomotopyCategoryPlus.obj K) ≫
        DerivedCategory.Plus.Qh.map
          ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).hom.app K) ≫
        DerivedCategory.Plus.Qh.map ((mapPlus τ).app K) ≫
        DerivedCategory.Plus.Qh.map
          ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (G' ⋙ F'))).inv.app K) ≫
        F'.rightDerivedFunctorPlusUnith.app (G'.mapHomotopyCategoryPlus.obj K) ≫
        F'.rightDerivedFunctorPlus.map (G'.rightDerivedFunctorPlusUnith.app K) := by
    simp [onHomotopy]
  rw [h]
  simp only [map_mapHomotopyCategoryPlusCompIso_hom_app,
    map_mapHomotopyCategoryPlusCompIso_inv_app]
  simp [mapHomotopyCategoryPlus_comp_obj]

end Abstract

section ExactUnit

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [EnoughInjectives A] (F : A ⥤ B) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- For an exact functor `F`, `F(K) ≅ RF(K)`. -/
def exactUnitIso :
    F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
      DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus :=
  letI : IsIso F.rightDerivedFunctorPlusUnith := exactUnit_isIso F
  asIso F.rightDerivedFunctorPlusUnith

/-- The isomorphism `exactUnitIso` is the unit of the right derived functor. -/
theorem exactUnitIso_hom : (exactUnitIso F).hom = F.rightDerivedFunctorPlusUnith := rfl

/-- The unit of the right derived functor of an exact functor and `exactUnitIso` cancel. -/
theorem unit_comp_exactUnitIso_inv_assoc {X : DerivedCategory.Plus B}
    (M : HomotopyCategory.Plus A)
    (f : DerivedCategory.Plus.Qh.obj (F.mapHomotopyCategoryPlus.obj M) ⟶ X) :
    F.rightDerivedFunctorPlusUnith.app M ≫ (exactUnitIso F).inv.app M ≫ f = f := by
  rw [← exactUnitIso_hom, Iso.hom_inv_id_app_assoc]

end ExactUnit

section IteratedUnit

variable {B D E : Type*} [Category* B] [Category* D] [Category* E]
  [Abelian B] [Abelian D] [Abelian E] [EnoughInjectives B] [EnoughInjectives D]
  (G : B ⥤ D) (H : D ⥤ E) [G.Additive] [H.Additive]

/-- The morphism `H(G(K)) ⟶ RH(RG(K))`. -/
def iteratedUnit (M : HomotopyCategory.Plus B) :
    DerivedCategory.Plus.Qh.obj
        (H.mapHomotopyCategoryPlus.obj (G.mapHomotopyCategoryPlus.obj M)) ⟶
      (G.rightDerivedFunctorPlus ⋙ H.rightDerivedFunctorPlus).obj
        (DerivedCategory.Plus.Qh.obj M) :=
  H.rightDerivedFunctorPlusUnith.app (G.mapHomotopyCategoryPlus.obj M) ≫
    H.rightDerivedFunctorPlus.map (G.rightDerivedFunctorPlusUnith.app M)

/-- The definition of `iteratedUnit`, before a morphism. -/
theorem iteratedUnit_comp (M : HomotopyCategory.Plus B) {X : DerivedCategory.Plus E}
    (f : (G.rightDerivedFunctorPlus ⋙ H.rightDerivedFunctorPlus).obj
      (DerivedCategory.Plus.Qh.obj M) ⟶ X) :
    iteratedUnit G H M ≫ f =
      H.rightDerivedFunctorPlusUnith.app (G.mapHomotopyCategoryPlus.obj M) ≫
        H.rightDerivedFunctorPlus.map (G.rightDerivedFunctorPlusUnith.app M) ≫ f :=
  Category.assoc _ _ f

end IteratedUnit

section ExactComp

variable {B D E : Type*} [Category* B] [Category* D] [Category* E]
  [Abelian B] [Abelian D] [Abelian E] [EnoughInjectives B] [EnoughInjectives D]
  (G : B ⥤ D) (H : D ⥤ E) [G.Additive] [H.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- For exact functors `G` and `H`, `R(H ∘ G) ≅ RH ∘ RG`. -/
def exactDerivedCompIso :
    (G ⋙ H).rightDerivedFunctorPlus ≅
      G.rightDerivedFunctorPlus ⋙ H.rightDerivedFunctorPlus :=
  Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic G H
    (fun I _ ↦ Functor.rightAcyclic_of_exact H (G.obj I))

/-- The composition `H(G(K)) ⟶ R(H ∘ G)(K) ≅ RH(RG(K))` is `iteratedUnit`. -/
theorem unit_comp_exactDerivedCompIso_hom (M : HomotopyCategory.Plus B) :
    (exactUnitIso (G ⋙ H)).hom.app M ≫
        (exactDerivedCompIso G H).hom.app (DerivedCategory.Plus.Qh.obj M) =
      iteratedUnit G H M := by
  rw [iteratedUnit]
  have h := Functor.rightDerivedFunctorPlusComp_fac_app G H M
  simp only [map_mapHomotopyCategoryPlusCompIso_inv_app] at h
  simp only [mapHomotopyCategoryPlus_comp_obj, Category.id_comp] at h
  rw [exactUnitIso_hom]
  exact h

/-- The isomorphism `exactDerivedCompIso` at a complex. -/
theorem exactDerivedCompIso_hom_app_qh (M : HomotopyCategory.Plus B) :
    (exactDerivedCompIso G H).hom.app (DerivedCategory.Plus.Qh.obj M) =
      (exactUnitIso (G ⋙ H)).inv.app M ≫ iteratedUnit G H M := by
  rw [← unit_comp_exactDerivedCompIso_hom G H M, Iso.inv_hom_id_app_assoc]

/-- The composition `H(G(K)) ⟶ RH(RG(K)) ≅ R(H ∘ G)(K)` is the unit of `R(H ∘ G)`. -/
theorem unit_eq_comp_exactDerivedCompIso_inv (M : HomotopyCategory.Plus B) :
    iteratedUnit G H M ≫
        (exactDerivedCompIso G H).inv.app (DerivedCategory.Plus.Qh.obj M) =
      (G ⋙ H).rightDerivedFunctorPlusUnith.app M := by
  rw [← unit_comp_exactDerivedCompIso_hom G H M]
  exact (Category.assoc _ _ _).trans
    ((congrArg ((exactUnitIso (G ⋙ H)).hom.app M ≫ ·)
      ((exactDerivedCompIso G H).hom_inv_id_app _)).trans (Category.comp_id _))

/-- `unit_eq_comp_exactDerivedCompIso_inv` with the definition of `iteratedUnit`. -/
theorem unit_comp_map_unit_comp_exactDerivedCompIso_inv (M : HomotopyCategory.Plus B) :
    H.rightDerivedFunctorPlusUnith.app (G.mapHomotopyCategoryPlus.obj M) ≫
        H.rightDerivedFunctorPlus.map (G.rightDerivedFunctorPlusUnith.app M) ≫
        (exactDerivedCompIso G H).inv.app (DerivedCategory.Plus.Qh.obj M) =
      (G ⋙ H).rightDerivedFunctorPlusUnith.app M :=
  (iteratedUnit_comp G H M _).symm.trans (unit_eq_comp_exactDerivedCompIso_inv G H M)

/-- `exactDerivedCompIso_hom_app_qh` before a morphism. -/
theorem exactDerivedCompIso_hom_app_qh_assoc {X : DerivedCategory.Plus E}
    (M : HomotopyCategory.Plus B)
    (f : (G.rightDerivedFunctorPlus ⋙ H.rightDerivedFunctorPlus).obj
      (DerivedCategory.Plus.Qh.obj M) ⟶ X) :
    (exactDerivedCompIso G H).hom.app (DerivedCategory.Plus.Qh.obj M) ≫ f =
      (exactUnitIso (G ⋙ H)).inv.app M ≫
        H.rightDerivedFunctorPlusUnith.app (G.mapHomotopyCategoryPlus.obj M) ≫
        H.rightDerivedFunctorPlus.map (G.rightDerivedFunctorPlusUnith.app M) ≫ f := by
  rw [exactDerivedCompIso_hom_app_qh]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

end ExactComp

section PasteDegreewise

variable {A B C D C₂ D₂ : Type*}
  [Category* A] [Category* B] [Category* C] [Category* D] [Category* C₂] [Category* D₂]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D] [Abelian C₂] [Abelian D₂]
  (F : A ⥤ B) (F' : C ⥤ D) (F'' : C₂ ⥤ D₂)
  (G : B ⥤ D) (G' : A ⥤ C) (H : D ⥤ D₂) (H' : C ⥤ C₂)
  [F.Additive] [F'.Additive] [F''.Additive]
  [G.Additive] [G'.Additive] [H.Additive] [H'.Additive]
  (τ₁ : F ⋙ G ⟶ G' ⋙ F') (τ₂ : F' ⋙ H ⟶ H' ⋙ F'')

/-- The transformation of the composition of two squares of functors with a common side. -/
def pasteTrans : F ⋙ G ⋙ H ⟶ (G' ⋙ H') ⋙ F'' :=
  Functor.whiskerRight τ₁ H ≫ Functor.whiskerLeft G' τ₂

/-- The transformation of the composition of two squares on bounded below homotopy categories. -/
theorem mapPlus_pasteTrans_app (K : HomotopyCategory.Plus A) :
    (mapPlus (pasteTrans F F' F'' G G' H H' τ₁ τ₂)).app K =
      H.mapHomotopyCategoryPlus.map ((mapPlus τ₁).app K) ≫
        (mapPlus τ₂).app (G'.mapHomotopyCategoryPlus.obj K) := by
  ext
  dsimp only [pasteTrans, mapPlus, ObjectProperty.homMk, Functor.mapHomotopyCategoryPlus,
    ObjectProperty.lift, ObjectProperty.FullSubcategory.comp_hom]
  rfl

end PasteDegreewise

section PasteDerived

variable {A B C D C₂ D₂ : Type*}
  [Category* A] [Category* B] [Category* C] [Category* D] [Category* C₂] [Category* D₂]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D] [Abelian C₂] [Abelian D₂]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C] [EnoughInjectives D]
  [EnoughInjectives C₂]
  (F : A ⥤ B) (F' : C ⥤ D) (F'' : C₂ ⥤ D₂)
  (G : B ⥤ D) (G' : A ⥤ C) (H : D ⥤ D₂) (H' : C ⥤ C₂)
  [F.Additive] [F'.Additive] [F''.Additive]
  [G.Additive] [G'.Additive] [H.Additive] [H'.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (τ₁ : F ⋙ G ⟶ G' ⋙ F') (τ₂ : F' ⋙ H ⟶ H' ⋙ F'')

omit [PreservesFiniteLimits H] [PreservesFiniteColimits H] in
/-- The transformation of the first square on derived categories, after the units of `RF`, `RG` and
`RH`. -/
private theorem iteratedUnit_comp_derived_left (K : HomotopyCategory.Plus A) :
    H.rightDerivedFunctorPlusUnith.app
          (G.mapHomotopyCategoryPlus.obj (F.mapHomotopyCategoryPlus.obj K)) ≫
        H.rightDerivedFunctorPlus.map
          (G.rightDerivedFunctorPlusUnith.app (F.mapHomotopyCategoryPlus.obj K)) ≫
        H.rightDerivedFunctorPlus.map
          (G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnith.app K)) ≫
        H.rightDerivedFunctorPlus.map
          ((derived F F' G G' τ₁ (exactUnitIso G)).app (DerivedCategory.Plus.Qh.obj K)) =
      DerivedCategory.Plus.Qh.map (H.mapHomotopyCategoryPlus.map ((mapPlus τ₁).app K)) ≫
        H.rightDerivedFunctorPlusUnith.app ((G' ⋙ F').mapHomotopyCategoryPlus.obj K) ≫
        H.rightDerivedFunctorPlus.map
          (F'.rightDerivedFunctorPlusUnith.app (G'.mapHomotopyCategoryPlus.obj K)) ≫
        H.rightDerivedFunctorPlus.map
          (F'.rightDerivedFunctorPlus.map (G'.rightDerivedFunctorPlusUnith.app K)) := by
  have hinner : G.rightDerivedFunctorPlusUnith.app (F.mapHomotopyCategoryPlus.obj K) ≫
      G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnith.app K) ≫
        (derived F F' G G' τ₁ (exactUnitIso G)).app (DerivedCategory.Plus.Qh.obj K) =
      DerivedCategory.Plus.Qh.map ((mapPlus τ₁).app K) ≫
        F'.rightDerivedFunctorPlusUnith.app (G'.mapHomotopyCategoryPlus.obj K) ≫
        F'.rightDerivedFunctorPlus.map (G'.rightDerivedFunctorPlusUnith.app K) := by
    rw [derived_fac_app, onHomotopy_app, ← exactUnitIso_hom G]
    simp
  have h2 := congrArg (fun m ↦ H.rightDerivedFunctorPlus.map m) hinner
  have h3 : H.rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Qh.map ((mapPlus τ₁).app K) ≫
          F'.rightDerivedFunctorPlusUnith.app (G'.mapHomotopyCategoryPlus.obj K) ≫
          F'.rightDerivedFunctorPlus.map (G'.rightDerivedFunctorPlusUnith.app K)) =
      H.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map ((mapPlus τ₁).app K)) ≫
        H.rightDerivedFunctorPlus.map
          (F'.rightDerivedFunctorPlusUnith.app (G'.mapHomotopyCategoryPlus.obj K)) ≫
        H.rightDerivedFunctorPlus.map
          (F'.rightDerivedFunctorPlus.map (G'.rightDerivedFunctorPlusUnith.app K)) := by
    rw [Functor.map_comp]
    exact congrArg (fun t ↦ H.rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Qh.map ((mapPlus τ₁).app K)) ≫ t)
      (H.rightDerivedFunctorPlus.map_comp _ _)
  rw [← Functor.map_comp, ← Functor.map_comp, h2.trans h3,
    reassoc_of% H.rightDerivedFunctorPlusUnith.naturality ((mapPlus τ₁).app K)]
  rfl

omit [EnoughInjectives A] in
/-- The transformation of the second square on derived categories, after the unit of `RF'`. -/
private theorem map_unit_comp_derived_right (K : HomotopyCategory.Plus A) :
    H.rightDerivedFunctorPlus.map
          (F'.rightDerivedFunctorPlusUnith.app (G'.mapHomotopyCategoryPlus.obj K)) ≫
        (derived F' F'' H H' τ₂ (exactUnitIso H)).app
          (DerivedCategory.Plus.Qh.obj (G'.mapHomotopyCategoryPlus.obj K)) =
      (exactUnitIso H).inv.app
          (F'.mapHomotopyCategoryPlus.obj (G'.mapHomotopyCategoryPlus.obj K)) ≫
        DerivedCategory.Plus.Qh.map ((mapPlus τ₂).app (G'.mapHomotopyCategoryPlus.obj K)) ≫
        F''.rightDerivedFunctorPlusUnith.app
          (H'.mapHomotopyCategoryPlus.obj (G'.mapHomotopyCategoryPlus.obj K)) ≫
        F''.rightDerivedFunctorPlus.map
          (H'.rightDerivedFunctorPlusUnith.app (G'.mapHomotopyCategoryPlus.obj K)) := by
  rw [derived_fac_app, onHomotopy_app]

end PasteDerived

section PasteAssembly

variable {A B C D C₂ D₂ : Type*}
  [Category* A] [Category* B] [Category* C] [Category* D] [Category* C₂] [Category* D₂]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D] [Abelian C₂] [Abelian D₂]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C] [EnoughInjectives D]
  [EnoughInjectives C₂]
  (F : A ⥤ B) (F' : C ⥤ D) (F'' : C₂ ⥤ D₂)
  (G : B ⥤ D) (G' : A ⥤ C) (H : D ⥤ D₂) (H' : C ⥤ C₂)
  [F.Additive] [F'.Additive] [F''.Additive]
  [G.Additive] [G'.Additive] [H.Additive] [H'.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  [PreservesFiniteLimits H'] [PreservesFiniteColimits H']
  (τ₁ : F ⋙ G ⟶ G' ⋙ F') (τ₂ : F' ⋙ H ⟶ H' ⋙ F'')

/-- The composition of the transformations of both squares on derived categories, after the units.
-/
private theorem iteratedUnit_comp_derived_comp_derived (K : HomotopyCategory.Plus A) :
    H.rightDerivedFunctorPlusUnith.app
          (G.mapHomotopyCategoryPlus.obj (F.mapHomotopyCategoryPlus.obj K)) ≫
        H.rightDerivedFunctorPlus.map
          (G.rightDerivedFunctorPlusUnith.app (F.mapHomotopyCategoryPlus.obj K)) ≫
        H.rightDerivedFunctorPlus.map
          (G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnith.app K)) ≫
        H.rightDerivedFunctorPlus.map
          ((derived F F' G G' τ₁ (exactUnitIso G)).app (DerivedCategory.Plus.Qh.obj K)) ≫
        (derived F' F'' H H' τ₂ (exactUnitIso H)).app
          (G'.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Qh.obj K)) ≫
        F''.rightDerivedFunctorPlus.map
          ((exactDerivedCompIso G' H').inv.app (DerivedCategory.Plus.Qh.obj K)) =
      DerivedCategory.Plus.Qh.map
          (H.mapHomotopyCategoryPlus.map ((mapPlus τ₁).app K) ≫
            (mapPlus τ₂).app (G'.mapHomotopyCategoryPlus.obj K)) ≫
        F''.rightDerivedFunctorPlusUnith.app
          (H'.mapHomotopyCategoryPlus.obj (G'.mapHomotopyCategoryPlus.obj K)) ≫
        F''.rightDerivedFunctorPlus.map ((G' ⋙ H').rightDerivedFunctorPlusUnith.app K) := by
  have h₃ : H.rightDerivedFunctorPlusUnith.app ((G' ⋙ F').mapHomotopyCategoryPlus.obj K) ≫
      H.rightDerivedFunctorPlus.map
          (F'.rightDerivedFunctorPlusUnith.app (G'.mapHomotopyCategoryPlus.obj K)) ≫
        (derived F' F'' H H' τ₂ (exactUnitIso H)).app
          (DerivedCategory.Plus.Qh.obj (G'.mapHomotopyCategoryPlus.obj K)) =
      DerivedCategory.Plus.Qh.map ((mapPlus τ₂).app (G'.mapHomotopyCategoryPlus.obj K)) ≫
        F''.rightDerivedFunctorPlusUnith.app
          (H'.mapHomotopyCategoryPlus.obj (G'.mapHomotopyCategoryPlus.obj K)) ≫
        F''.rightDerivedFunctorPlus.map
          (H'.rightDerivedFunctorPlusUnith.app (G'.mapHomotopyCategoryPlus.obj K)) :=
    (congrArg (H.rightDerivedFunctorPlusUnith.app ((G' ⋙ F').mapHomotopyCategoryPlus.obj K) ≫ ·)
      (map_unit_comp_derived_right F' F'' G' H H' τ₂ K)).trans
      (unit_comp_exactUnitIso_inv_assoc H _ _)
  have h₄ : F''.rightDerivedFunctorPlus.map
        (H'.rightDerivedFunctorPlusUnith.app (G'.mapHomotopyCategoryPlus.obj K)) ≫
      F''.rightDerivedFunctorPlus.map
          (H'.rightDerivedFunctorPlus.map (G'.rightDerivedFunctorPlusUnith.app K)) ≫
        F''.rightDerivedFunctorPlus.map
          ((exactDerivedCompIso G' H').inv.app (DerivedCategory.Plus.Qh.obj K)) =
      F''.rightDerivedFunctorPlus.map ((G' ⋙ H').rightDerivedFunctorPlusUnith.app K) :=
    by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (unit_comp_map_unit_comp_exactDerivedCompIso_inv G' H' K)
  exact comp_eq_comp_of_five_squares (iteratedUnit_comp_derived_left F F' G G' H τ₁ K)
    ((derived F' F'' H H' τ₂ (exactUnitIso H)).naturality
      (G'.rightDerivedFunctorPlusUnith.app K))
    h₃ h₄ (DerivedCategory.Plus.Qh.map_comp _ _).symm

/-- The composition of the base change maps of two squares and of the isomorphisms
`exactDerivedCompIso`, after the unit of `RF`. -/
theorem compUnit_comp_derived_comp_derived_app (K : HomotopyCategory.Plus A) :
    (compUnit F (G ⋙ H)).app K ≫
      (exactDerivedCompIso G H).hom.app
          (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Qh.obj K)) ≫
        H.rightDerivedFunctorPlus.map
            ((derived F F' G G' τ₁ (exactUnitIso G)).app (DerivedCategory.Plus.Qh.obj K)) ≫
          (derived F' F'' H H' τ₂ (exactUnitIso H)).app
              (G'.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Qh.obj K)) ≫
            F''.rightDerivedFunctorPlus.map
              ((exactDerivedCompIso G' H').inv.app (DerivedCategory.Plus.Qh.obj K)) =
      (exactUnitIso (G ⋙ H)).inv.app (F.mapHomotopyCategoryPlus.obj K) ≫
        DerivedCategory.Plus.Qh.map
            (H.mapHomotopyCategoryPlus.map ((mapPlus τ₁).app K) ≫
              (mapPlus τ₂).app (G'.mapHomotopyCategoryPlus.obj K)) ≫
          F''.rightDerivedFunctorPlusUnith.app ((G' ⋙ H').mapHomotopyCategoryPlus.obj K) ≫
            F''.rightDerivedFunctorPlus.map
              ((G' ⋙ H').rightDerivedFunctorPlusUnith.app K) := by
  rw [compUnit_app]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((exactDerivedCompIso G H).hom.naturality (F.rightDerivedFunctorPlusUnith.app K))).trans
      ((Category.assoc _ _ _).trans ((exactDerivedCompIso_hom_app_qh_assoc G H _ _).trans ?_)))
  exact congrArg _ (iteratedUnit_comp_derived_comp_derived F F' F'' G G' H H' τ₁ τ₂ K)

/-- The transformation of the composition of two squares on derived categories, after the unit of
`RF`. -/
theorem derived_paste_app (K : HomotopyCategory.Plus A) :
    (compUnit F (G ⋙ H)).app K ≫
        (derived F F'' (G ⋙ H) (G' ⋙ H') (pasteTrans F F' F'' G G' H H' τ₁ τ₂)
          (exactUnitIso (G ⋙ H))).app (DerivedCategory.Plus.Qh.obj K) =
      (compUnit F (G ⋙ H)).app K ≫
        (exactDerivedCompIso G H).hom.app
            (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Qh.obj K)) ≫
          H.rightDerivedFunctorPlus.map
              ((derived F F' G G' τ₁ (exactUnitIso G)).app (DerivedCategory.Plus.Qh.obj K)) ≫
            (derived F' F'' H H' τ₂ (exactUnitIso H)).app
                (G'.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Qh.obj K)) ≫
              F''.rightDerivedFunctorPlus.map
                ((exactDerivedCompIso G' H').inv.app (DerivedCategory.Plus.Qh.obj K)) := by
  have hL : (compUnit F (G ⋙ H)).app K ≫
      (derived F F'' (G ⋙ H) (G' ⋙ H') (pasteTrans F F' F'' G G' H H' τ₁ τ₂)
        (exactUnitIso (G ⋙ H))).app (DerivedCategory.Plus.Qh.obj K) =
      (exactUnitIso (G ⋙ H)).inv.app (F.mapHomotopyCategoryPlus.obj K) ≫
        DerivedCategory.Plus.Qh.map
            (H.mapHomotopyCategoryPlus.map ((mapPlus τ₁).app K) ≫
              (mapPlus τ₂).app (G'.mapHomotopyCategoryPlus.obj K)) ≫
          F''.rightDerivedFunctorPlusUnith.app ((G' ⋙ H').mapHomotopyCategoryPlus.obj K) ≫
            F''.rightDerivedFunctorPlus.map
              ((G' ⋙ H').rightDerivedFunctorPlusUnith.app K) := by
    rw [compUnit_app, derived_fac_app, onHomotopy_app, mapPlus_pasteTrans_app]
  exact hL.trans (compUnit_comp_derived_comp_derived_app F F' F'' G G' H H' τ₁ τ₂ K).symm

/-- The base change map of a composition of two squares on derived categories is the composition of
those of the two squares, for exact horizontal functors. -/
theorem derived_paste :
    derived F F'' (G ⋙ H) (G' ⋙ H') (pasteTrans F F' F'' G G' H H' τ₁ τ₂)
        (exactUnitIso (G ⋙ H)) =
      Functor.whiskerLeft F.rightDerivedFunctorPlus (exactDerivedCompIso G H).hom ≫
        Functor.whiskerRight (derived F F' G G' τ₁ (exactUnitIso G))
            H.rightDerivedFunctorPlus ≫
          Functor.whiskerLeft G'.rightDerivedFunctorPlus
              (derived F' F'' H H' τ₂ (exactUnitIso H)) ≫
            Functor.whiskerRight (exactDerivedCompIso G' H').inv
              F''.rightDerivedFunctorPlus :=
  Functor.rightDerived_ext (F.rightDerivedFunctorPlus ⋙ (G ⋙ H).rightDerivedFunctorPlus)
    (compUnit F (G ⋙ H)) (HomotopyCategory.Plus.quasiIso A) _ _ _
    (NatTrans.ext (funext fun K ↦ derived_paste_app F F' F'' G G' H H' τ₁ τ₂ K))

end PasteAssembly

end DCAG.Cohomology.BaseChange
