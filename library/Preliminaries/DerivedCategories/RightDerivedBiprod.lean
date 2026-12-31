/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/RightDerivedBiprod.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Preadditive.Biproducts
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Right derived functors and biproducts of functors

## Main definitions

* `CategoryTheory.Functor.rightDerivedBiprodIso`: the isomorphism `Rⁿ(G₁ ⊞ G₂) ≅ RⁿG₁ ⊞ RⁿG₂` for
  additive functors `G₁` and `G₂`.

## Main results

* `CategoryTheory.NatTrans.rightDerived_zero`, `CategoryTheory.NatTrans.rightDerived_add`: the right
  derived natural transformations are additive in the natural transformation.
* `CategoryTheory.Functor.isZero_rightDerived_obj`: the right derived functors of an additive
  functor are zero on zero objects.
-/

@[expose] public noncomputable section

namespace CategoryTheory

open Category Limits

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

section Preadditive

variable [Preadditive D]

/-- The biproduct `G₁ ⊞ G₂` of functors maps a morphism `h` to the sum of the morphisms `G₁(h)` and
`G₂(h)`, composed with the projections and inclusions. -/
lemma Functor.biprod_map_eq {G₁ G₂ : C ⥤ D} [HasBinaryBiproduct G₁ G₂] {X Y : C} (h : X ⟶ Y) :
    (G₁ ⊞ G₂).map h =
      (biprod.fst : G₁ ⊞ G₂ ⟶ G₁).app X ≫ G₁.map h ≫ (biprod.inl : G₁ ⟶ G₁ ⊞ G₂).app Y +
        (biprod.snd : G₁ ⊞ G₂ ⟶ G₂).app X ≫ G₂.map h ≫
          (biprod.inr : G₂ ⟶ G₁ ⊞ G₂).app Y := by
  have ht : (𝟙 ((G₁ ⊞ G₂).obj Y)) =
      (biprod.fst : G₁ ⊞ G₂ ⟶ G₁).app Y ≫ (biprod.inl : G₁ ⟶ G₁ ⊞ G₂).app Y +
        (biprod.snd : G₁ ⊞ G₂ ⟶ G₂).app Y ≫ (biprod.inr : G₂ ⟶ G₁ ⊞ G₂).app Y := by
    have h0 := congrArg (fun t : (G₁ ⊞ G₂) ⟶ (G₁ ⊞ G₂) ↦ t.app Y)
      (biprod.total (X := G₁) (Y := G₂))
    simp only [NatTrans.comp_app, NatTrans.app_add, NatTrans.id_app] at h0
    exact h0.symm
  rw [← comp_id ((G₁ ⊞ G₂).map h), ht, Preadditive.comp_add]
  rw [← assoc ((G₁ ⊞ G₂).map h) ((biprod.fst : G₁ ⊞ G₂ ⟶ G₁).app Y),
    ← assoc ((G₁ ⊞ G₂).map h) ((biprod.snd : G₁ ⊞ G₂ ⟶ G₂).app Y),
    (biprod.fst : G₁ ⊞ G₂ ⟶ G₁).naturality h,
    (biprod.snd : G₁ ⊞ G₂ ⟶ G₂).naturality h, assoc, assoc]

variable [Preadditive C]

/-- A biproduct of additive functors is additive. -/
instance Functor.additive_biprod {G₁ G₂ : C ⥤ D} [G₁.Additive] [G₂.Additive]
    [HasBinaryBiproduct G₁ G₂] : (G₁ ⊞ G₂).Additive where
  map_add {X Y} f g := by
    simp only [Functor.biprod_map_eq, Functor.map_add, Preadditive.comp_add,
      Preadditive.add_comp]
    abel

end Preadditive

variable [Abelian C] [HasInjectiveResolutions C] [Abelian D]

/-- The right derived functors of an additive functor map zero objects to zero objects. -/
@[ega "0 13.7.7.4" "partial"]
theorem Functor.isZero_rightDerived_obj (F : C ⥤ D) [F.Additive] (n : ℕ) {Z : C}
    (hZ : IsZero Z) : IsZero ((F.rightDerived n).obj Z) := by
  have : Injective Z := Injective.of_iso hZ.isoZero.symm inferInstance
  have h0 : IsZero (InjectiveResolution.self Z).cocomplex := by
    rw [InjectiveResolution.self_cocomplex]
    exact Functor.map_isZero _ hZ
  exact IsZero.of_iso (Functor.map_isZero _ (Functor.map_isZero _ h0))
    ((InjectiveResolution.self Z).isoRightDerivedObj F n)

/-- The right derived natural transformation of a sum is the sum. -/
private theorem NatTrans.rightDerived_add_aux {F G : C ⥤ D} [F.Additive] [G.Additive]
    (α β : F ⟶ G) (n : ℕ) :
    NatTrans.rightDerived (α + β) n =
      NatTrans.rightDerived α n + NatTrans.rightDerived β n := by
  ext X
  simp only [NatTrans.app_add]
  rw [InjectiveResolution.rightDerived_app_eq (α + β) (injectiveResolution X) n,
    InjectiveResolution.rightDerived_app_eq α (injectiveResolution X) n,
    InjectiveResolution.rightDerived_app_eq β (injectiveResolution X) n]
  have h : (NatTrans.mapHomologicalComplex (α + β) (ComplexShape.up ℕ)).app
      (injectiveResolution X).cocomplex =
      (NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app
        (injectiveResolution X).cocomplex +
      (NatTrans.mapHomologicalComplex β (ComplexShape.up ℕ)).app
        (injectiveResolution X).cocomplex := by ext n; simp
  rw [h, Functor.map_add]
  simp only [Preadditive.add_comp, Preadditive.comp_add]

/-- The right derived natural transformation of zero is zero. -/
theorem NatTrans.rightDerived_zero {F G : C ⥤ D} [F.Additive] [G.Additive] (n : ℕ) :
    NatTrans.rightDerived (0 : F ⟶ G) n = 0 := by
  simpa using NatTrans.rightDerived_add_aux (0 : F ⟶ G) 0 n

/-- The right derived natural transformation of a sum is the sum of the right derived ones. -/
theorem NatTrans.rightDerived_add {F G : C ⥤ D} [F.Additive] [G.Additive] (α β : F ⟶ G)
    (n : ℕ) :
    NatTrans.rightDerived (α + β) n =
      NatTrans.rightDerived α n + NatTrans.rightDerived β n :=
  NatTrans.rightDerived_add_aux α β n

variable (G₁ G₂ : C ⥤ D) [G₁.Additive] [G₂.Additive] [HasBinaryBiproduct G₁ G₂] (n : ℕ)

/-- The functor `Rⁿ(G₁ ⊞ G₂)` with the right derived projections and inclusions, as a binary bicone
on `RⁿG₁` and `RⁿG₂`. -/
def Functor.rightDerivedBinaryBicone : BinaryBicone (G₁.rightDerived n) (G₂.rightDerived n) where
  pt := (G₁ ⊞ G₂).rightDerived n
  fst := NatTrans.rightDerived (biprod.fst : G₁ ⊞ G₂ ⟶ G₁) n
  snd := NatTrans.rightDerived (biprod.snd : G₁ ⊞ G₂ ⟶ G₂) n
  inl := NatTrans.rightDerived (biprod.inl : G₁ ⟶ G₁ ⊞ G₂) n
  inr := NatTrans.rightDerived (biprod.inr : G₂ ⟶ G₁ ⊞ G₂) n
  inl_fst := by
    rw [← NatTrans.rightDerived_comp, biprod.inl_fst, NatTrans.rightDerived_id]
  inl_snd := by
    rw [← NatTrans.rightDerived_comp, biprod.inl_snd, NatTrans.rightDerived_zero]
  inr_fst := by
    rw [← NatTrans.rightDerived_comp, biprod.inr_fst, NatTrans.rightDerived_zero]
  inr_snd := by
    rw [← NatTrans.rightDerived_comp, biprod.inr_snd, NatTrans.rightDerived_id]

/-- The right derived projections and inclusions of `G₁ ⊞ G₂` satisfy the identity of a
biproduct. -/
lemma Functor.rightDerived_biprod_total :
    NatTrans.rightDerived (biprod.fst : G₁ ⊞ G₂ ⟶ G₁) n ≫
        NatTrans.rightDerived (biprod.inl : G₁ ⟶ G₁ ⊞ G₂) n +
      NatTrans.rightDerived (biprod.snd : G₁ ⊞ G₂ ⟶ G₂) n ≫
        NatTrans.rightDerived (biprod.inr : G₂ ⟶ G₁ ⊞ G₂) n =
      𝟙 ((G₁ ⊞ G₂).rightDerived n) := by
  rw [← NatTrans.rightDerived_comp, ← NatTrans.rightDerived_comp,
    ← NatTrans.rightDerived_add, biprod.total, NatTrans.rightDerived_id]

/-- The binary bicone `Rⁿ(G₁ ⊞ G₂)` is a biproduct of `RⁿG₁` and `RⁿG₂`. -/
def Functor.rightDerivedBinaryBiconeIsBilimit :
    (Functor.rightDerivedBinaryBicone G₁ G₂ n).IsBilimit :=
  isBinaryBilimitOfTotal _ (Functor.rightDerived_biprod_total G₁ G₂ n)

variable [HasBinaryBiproduct (G₁.rightDerived n) (G₂.rightDerived n)]

/-- The isomorphism `Rⁿ(G₁ ⊞ G₂) ≅ RⁿG₁ ⊞ RⁿG₂` for additive functors. -/
def Functor.rightDerivedBiprodIso :
    (G₁ ⊞ G₂).rightDerived n ≅ G₁.rightDerived n ⊞ G₂.rightDerived n :=
  biprod.uniqueUpToIso _ _ (Functor.rightDerivedBinaryBiconeIsBilimit G₁ G₂ n)

/-- The isomorphism `rightDerivedBiprodIso` is given by the right derived projections. -/
lemma Functor.rightDerivedBiprodIso_hom :
    (Functor.rightDerivedBiprodIso G₁ G₂ n).hom =
      biprod.lift (NatTrans.rightDerived (biprod.fst : G₁ ⊞ G₂ ⟶ G₁) n)
        (NatTrans.rightDerived (biprod.snd : G₁ ⊞ G₂ ⟶ G₂) n) :=
  rfl

/-- The inverse of `rightDerivedBiprodIso` is given by the right derived inclusions. -/
lemma Functor.rightDerivedBiprodIso_inv :
    (Functor.rightDerivedBiprodIso G₁ G₂ n).inv =
      biprod.desc (NatTrans.rightDerived (biprod.inl : G₁ ⟶ G₁ ⊞ G₂) n)
        (NatTrans.rightDerived (biprod.inr : G₂ ⟶ G₁ ⊞ G₂) n) :=
  rfl

end CategoryTheory

end
