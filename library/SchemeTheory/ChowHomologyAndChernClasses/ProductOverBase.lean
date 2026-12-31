/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/Degrees/ProductOfPuncturedSchemes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Finite products of schemes over a base

A finite product of schemes over `S` inherits every property of its factors over `S` that is stable
under composition and base change.

## Main definitions

* `DCAG.Chow.overProd`: the product over the base of a finite family of schemes over the base.
* `DCAG.Chow.overProdπ`: the `i`-th projection of the product over the base.

## Main results

* `DCAG.Chow.property_piObj_hom`: a morphism property which is multiplicative and stable under base
  change holds for the structure morphism of a finite product in the category of schemes over a
  base.
* `DCAG.Chow.overProdπ_comp`: the projections of the product over the base are morphisms over the
  base.
* `DCAG.Chow.overProd_hom_ext`: a morphism over the base into the product over the base is
  determined by its components.
* `DCAG.Chow.isProper_overProd_hom`: the product over the base of a finite family of proper
  morphisms is proper over the base.
* `DCAG.Chow.locallyOfFiniteType_overProd_hom`: the product over the base of a finite family of
  morphisms locally of finite type is locally of finite type over the base.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace DCAG.Chow

/-- A morphism property which is multiplicative and stable under base change holds for the structure
morphism of a finite product in the category of schemes over a base. -/
theorem property_piObj_hom (W : MorphismProperty Scheme.{u}) [W.IsMultiplicative]
    [W.IsStableUnderBaseChange] {S : Scheme.{u}} {n : ℕ} (D : Fin n → Over S)
    (hD : ∀ i, W (D i).hom) : W (∏ᶜ D).hom := by
  induction n with
  | zero =>
      let c : Fan D := Fan.mk (Over.mk (𝟙 S)) fun i ↦ Fin.elim0 i
      have hc : IsLimit c :=
        { lift := fun t ↦ Over.homMk t.pt.hom
          fac := fun _ i ↦ Fin.elim0 i.as
          uniq := fun _ m _ ↦ by
            ext
            exact (Category.comp_id m.left).symm.trans m.w }
      exact (W.over_iso_iff ((limit.isLimit _).conePointUniqueUpToIso hc)).mpr (W.id_mem S)
  | succ n ih =>
      let T : Over S := ∏ᶜ fun i : Fin n ↦ D i.succ
      have hT : W T.hom := ih (fun i ↦ D i.succ) fun i ↦ hD i.succ
      let e : (∏ᶜ D) ≅ D 0 ⨯ T :=
        (limit.isLimit _).conePointUniqueUpToIso
          (extendFanIsLimit D (limit.isLimit _) (prodIsProd (D 0) T))
      refine (W.over_iso_iff e).mpr ?_
      rw [← (prod.snd : D 0 ⨯ T ⟶ T).w]
      exact W.comp_mem _ _
        (W.of_isPullback (Over.isPullback_of_binaryFan_isLimit
          (BinaryFan.mk prod.fst prod.snd) (prodIsProd (D 0) T)) (hD 0)) hT

/-- The product over the base of a finite family of schemes over the base. -/
def overProd {S : Scheme.{u}} {n : ℕ} {Y : Fin n → Scheme.{u}} (g : ∀ i, Y i ⟶ S) : Over S :=
  ∏ᶜ fun i ↦ Over.mk (g i)

/-- The `i`-th projection of the product over the base. -/
def overProdπ {S : Scheme.{u}} {n : ℕ} {Y : Fin n → Scheme.{u}} (g : ∀ i, Y i ⟶ S) (i : Fin n) :
    (overProd g).left ⟶ Y i :=
  (Pi.π (fun i ↦ Over.mk (g i)) i).left

/-- The projections of the product over the base are morphisms over the base. -/
theorem overProdπ_comp {S : Scheme.{u}} {n : ℕ} {Y : Fin n → Scheme.{u}} (g : ∀ i, Y i ⟶ S)
    (i : Fin n) : overProdπ g i ≫ g i = (overProd g).hom :=
  (Pi.π (fun i ↦ Over.mk (g i)) i).w

/-- A morphism over the base into the product over the base is determined by its components. -/
theorem overProd_hom_ext {S T : Scheme.{u}} {n : ℕ} {Y : Fin n → Scheme.{u}} (g : ∀ i, Y i ⟶ S)
    (a b : T ⟶ (overProd g).left) (hbase : a ≫ (overProd g).hom = b ≫ (overProd g).hom)
    (h : ∀ i, a ≫ overProdπ g i = b ≫ overProdπ g i) : a = b := by
  let a' : Over.mk (a ≫ (overProd g).hom) ⟶ overProd g := Over.homMk a
  let b' : Over.mk (a ≫ (overProd g).hom) ⟶ overProd g := Over.homMk b hbase.symm
  exact congrArg Over.Hom.left (Pi.hom_ext a' b' fun i ↦ by ext; exact h i)

/-- The product over the base of a finite family of proper morphisms is proper over the base. -/
instance isProper_overProd_hom {S : Scheme.{u}} {n : ℕ} {Y : Fin n → Scheme.{u}}
    (g : ∀ i, Y i ⟶ S) [∀ i, IsProper (g i)] : IsProper (overProd g).hom :=
  property_piObj_hom @IsProper _ fun i ↦ (inferInstance : IsProper (g i))

/-- The product over the base of a finite family of morphisms locally of finite type is locally of
finite type over the base. -/
instance locallyOfFiniteType_overProd_hom {S : Scheme.{u}} {n : ℕ} {Y : Fin n → Scheme.{u}}
    (g : ∀ i, Y i ⟶ S) [∀ i, LocallyOfFiniteType (g i)] :
    LocallyOfFiniteType (overProd g).hom :=
  property_piObj_hom @LocallyOfFiniteType _ fun i ↦ (inferInstance : LocallyOfFiniteType (g i))

end DCAG.Chow
