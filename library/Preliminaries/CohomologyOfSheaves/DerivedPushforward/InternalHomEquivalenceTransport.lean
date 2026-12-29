/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/InternalHomEquivalenceTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.Products.Bifunctor
public import Mathlib.CategoryTheory.Yoneda

/-!
# An equivalence carrying one internal hom to another

Let `E : D₁ ≌ D₂` be an equivalence of categories, let `H₁`, `T₁` be an internal hom and a
tensor product on `D₁` carrying a tensor--hom bijection

`(A ⟶ H₁(B, C)) ≃ (T₁(A, B) ⟶ C)`,

and let `H₂`, `T₂` be the same data on `D₂`.  Suppose given an isomorphism of **bifunctors**

`E(T₁(a, b)) ≅ T₂(E a, E b)`,

with no associator or unitor compatibility asked of it.  Then `E` carries `H₁` to `H₂`:

`H₁ ⋙ E ≅ (E.op × E) ⋙ H₂`,

as an isomorphism of bifunctors.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.DerivedInternalHomPullback.EquivalenceTranspose

universe v₁ u₁ v₂ u₂

/-! ### The same clauses against a curried internal hom -/

section CurriedClauses

variable {D : Type*} [Category D] (H : Dᵒᵖ ⥤ D ⥤ D) (T : D × D ⥤ D)
  (e : ∀ A B C : D, (A ⟶ (H.obj (op B)).obj C) ≃ (T.obj (A, B) ⟶ C))

/-- `TargetNatural` against a curried internal hom. -/
def CurriedTargetNatural : Prop :=
  ∀ (A B C C' : D) (φ : C ⟶ C') (ψ : A ⟶ (H.obj (op B)).obj C),
    e A B C' (ψ ≫ (H.obj (op B)).map φ) = e A B C ψ ≫ φ

/-- The uncurrying of a bifunctor `F` sends `φ ×ₘ 𝟙 B` to `(F.map φ).app B`. -/
theorem uncurryObj_map_mkHom_id {C₁ D₁ E₁ : Type*} [Category C₁] [Category D₁] [Category E₁]
    (F : C₁ ⥤ D₁ ⥤ E₁) {A A' : C₁} (φ : A ⟶ A') (B : D₁) :
    (Functor.uncurry.obj F).map (φ ×ₘ 𝟙 B) = (F.map φ).app B := by
  simp [Functor.uncurry]

end CurriedClauses

end DCAG.Cohomology.DerivedInternalHomPullback.EquivalenceTranspose

end
