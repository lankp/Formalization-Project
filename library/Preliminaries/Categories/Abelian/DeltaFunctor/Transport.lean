/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Abelian/DeltaFunctor/Transport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Effaceable

/-! # Transporting a cohomological δ-functor along degreewise isomorphisms

A cohomological δ-functor (`CategoryTheory.DeltaFunctor`, Stacks 010Q) is a family of additive
functors together with connecting morphisms and exactness axioms. All of that data and all of
those axioms are invariant under replacing each component functor by an isomorphic one: this
file performs the replacement.

## Main definitions and results

* `DeltaFunctor.ofIso D G e`: for a δ-functor `D` and natural isomorphisms `e n : Dⁿ ≅ Gⁿ`, the
  δ-functor with component functors `Gⁿ` and connecting morphism the conjugate
  `δ = e⁻¹ ≫ δ_D ≫ e` of the connecting morphism of `D` (`DeltaFunctor.ofIso_δ`).
* `DeltaFunctor.ofIsoIso`: the transported δ-functor is isomorphic to the original one *in the
  category of δ-functors* (Stacks 010R), by the morphism whose components are the `e n`.
* `DeltaFunctor.IsUniversal.of_iso`: universality (Stacks 010S) is invariant under isomorphism
  of δ-functors, hence `DeltaFunctor.ofIso_isUniversal`: the transport of a universal δ-functor
  is universal. This needs no hypotheses beyond preadditivity of the two categories.
-/

@[expose] public section

universe v v' u u'

namespace CategoryTheory.DeltaFunctor

open Limits Category

section OfIso

variable {A : Type u} [Category.{v} A] [Preadditive A] {B : Type u'} [Category.{v'} B]
  [Preadditive B] (D : DeltaFunctor A B) (G : ℕ → A ⥤ B) (e : ∀ n, D.functor n ≅ G n)

/-- The δ-functor with components `Gⁿ` and connecting morphisms `e⁻¹ ≫ δ ≫ e`, for a δ-functor `D`
and natural isomorphisms `e n : Dⁿ ≅ Gⁿ`. -/
@[implicit_reducible]
def ofIso : DeltaFunctor A B where
  functor := G
  additive := fun n ↦ Functor.additive_of_iso (e n)
  δ := fun {S} hS n ↦ (e n).inv.app S.X₃ ≫ D.δ hS n ≫ (e (n + 1)).hom.app S.X₁
  map_g_δ := fun {S} hS n ↦ by
    rw [← assoc, (e n).inv.naturality S.g, assoc, D.map_g_δ_assoc, zero_comp, comp_zero]
  δ_map_f := fun {S} hS n ↦ by
    rw [assoc, assoc, ← (e (n + 1)).hom.naturality S.f, D.δ_map_f_assoc, zero_comp, comp_zero]
  mono_map_f := fun {S} hS ↦ by
    have := D.mono_map_f hS
    have h : (G 0).map S.f
        = (e 0).inv.app S.X₁ ≫ (D.functor 0).map S.f ≫ (e 0).hom.app S.X₂ := by
      rw [(e 0).hom.naturality S.f, Iso.inv_hom_id_app_assoc]
    rw [h]
    infer_instance
  exact_map := fun {S} hS n ↦ by
    have := Functor.additive_of_iso (e n)
    exact ShortComplex.exact_of_iso (S.mapNatIso (e n)) (D.exact_map hS n)
  exact_δ₁ := fun {S} hS n ↦
    ShortComplex.exact_of_iso
      (ShortComplex.isoMk ((e n).app S.X₂) ((e n).app S.X₃) ((e (n + 1)).app S.X₁)
        ((e n).hom.naturality S.g).symm ((e n).hom_inv_id_app_assoc S.X₃ _))
      (D.exact_δ₁ hS n)
  exact_δ₂ := fun {S} hS n ↦
    ShortComplex.exact_of_iso
      (ShortComplex.isoMk ((e n).app S.X₃) ((e (n + 1)).app S.X₁) ((e (n + 1)).app S.X₂)
        ((e n).hom_inv_id_app_assoc S.X₃ _) ((e (n + 1)).hom.naturality S.f).symm)
      (D.exact_δ₂ hS n)
  δ_naturality := fun {S T} hS hT φ n ↦ by
    rw [(e n).inv.naturality_assoc, D.δ_naturality_assoc hS hT φ n, assoc, assoc,
      ← (e (n + 1)).hom.naturality φ.τ₁]

/-- The component functors of the transported δ-functor are the given ones. -/
@[simp]
lemma ofIso_functor : (D.ofIso G e).functor = G := rfl

/-- The connecting morphism of `D.ofIso G e` is `e⁻¹ ≫ δ ≫ e`. -/
@[simp]
lemma ofIso_δ {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ) :
    (D.ofIso G e).δ hS n = (e n).inv.app S.X₃ ≫ D.δ hS n ≫ (e (n + 1)).hom.app S.X₁ :=
  rfl

/-- The morphism of δ-functors `D.ofIso G e ⟶ D` with components `(e n)⁻¹`. -/
def ofIsoHom : D.ofIso G e ⟶ D where
  app n := (e n).inv
  comm := fun {S} hS n ↦ by
    rw [ofIso_δ, assoc, assoc, Iso.hom_inv_id_app, comp_id]

/-- The component of `D.ofIsoHom G e` in degree `n` is `(e n)⁻¹`. -/
@[simp]
lemma ofIsoHom_app (n : ℕ) : (D.ofIsoHom G e).app n = (e n).inv := rfl

/-- The morphism of δ-functors `D ⟶ D.ofIso G e` with components `e n`. -/
def ofIsoInv : D ⟶ D.ofIso G e where
  app n := (e n).hom
  comm := fun {S} _ n ↦ (e n).hom_inv_id_app_assoc S.X₃ _

/-- The component of `D.ofIsoInv G e` in degree `n` is `e n`. -/
@[simp]
lemma ofIsoInv_app (n : ℕ) : (D.ofIsoInv G e).app n = (e n).hom := rfl

/-- The isomorphism of δ-functors `D.ofIso G e ≅ D`. -/
@[simps]
def ofIsoIso : D.ofIso G e ≅ D where
  hom := D.ofIsoHom G e
  inv := D.ofIsoInv G e
  hom_inv_id := DeltaFunctor.hom_ext fun n ↦ (e n).inv_hom_id
  inv_hom_id := DeltaFunctor.hom_ext fun n ↦ (e n).hom_inv_id

/-- A δ-functor that is isomorphic to a universal δ-functor is universal. -/
theorem IsUniversal.of_iso {F F' : DeltaFunctor A B} (α : F ≅ F') [F.IsUniversal] :
    F'.IsUniversal where
  existsUnique H t := by
    obtain ⟨η, hη, hu⟩ := IsUniversal.existsUnique (F := F) H (α.hom.app 0 ≫ t)
    have key : α.inv.app 0 ≫ α.hom.app 0 = 𝟙 (F'.functor 0) :=
      congrArg (fun h : F' ⟶ F' ↦ h.app 0) α.inv_hom_id
    refine ⟨α.inv ≫ η, ?_, fun γ hγ ↦ ?_⟩
    · change α.inv.app 0 ≫ η.app 0 = t
      rw [hη, ← assoc, key, id_comp]
    · have h : α.hom ≫ γ = η := hu _ (by
        change α.hom.app 0 ≫ γ.app 0 = α.hom.app 0 ≫ t
        rw [hγ])
      rw [← h, α.inv_hom_id_assoc]

/-- If `D` is universal, then so is `D.ofIso G e`. -/
theorem ofIso_isUniversal [D.IsUniversal] : (D.ofIso G e).IsUniversal :=
  IsUniversal.of_iso (D.ofIsoIso G e).symm

end OfIso

end CategoryTheory.DeltaFunctor
