/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InvertibleDerivedLocalHomotopy.lean and
StacksFrontier/Topology/Sheaves/Cohomology/InvertibleDerivedLocalPairing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Maps of complexes that become inverse to each other after a functor

Let $F$ be an additive functor and $a \colon A \to B$, $b \colon B \to A$ maps of complexes.  This
file has criteria for $F(a)$ and $F(b)$ to be inverse to each other up to homotopy or, if $F$ is
exact, in the derived category.

## Main definitions

* `CategoryTheory.Functor.mapHomotopyEquivOfNullHomotopic`: $F(a)$ and $F(b)$ are a homotopy
  equivalence if $F(ba - 1)$ and $F(ab - 1)$ are null-homotopic.

## Main results

* `CategoryTheory.Functor.Q_map_comp_eq_id_of_factors`: $F(a)$ and $b$ are inverse in the derived
  category if $b$ represents $F(a^{-1})$.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe d d'

/-- A complex with finitely many nonzero terms is zero outside an interval. -/
theorem CochainComplex.exists_forall_isZero_X {C : Type*} [Category* C] [HasZeroMorphisms C]
    (E : CochainComplex C ℤ) (h : {i | ¬ IsZero (E.X i)}.Finite) :
    ∃ a b : ℤ, ∀ i, (i < a ∨ b < i) → IsZero (E.X i) := by
  obtain ⟨a, ha⟩ := h.bddBelow
  obtain ⟨b, hb⟩ := h.bddAbove
  refine ⟨a, b, fun i hi ↦ by_contra fun hz ↦ ?_⟩
  exact hi.elim (not_lt.mpr (ha hz)) (not_lt.mpr (hb hz))

namespace CategoryTheory.Functor

section Homotopy

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

/-- If $F \cong G$ and $F(f)$ is null-homotopic, then so is $G(f)$. -/
def homotopyZeroOfNatIso {F G : C ⥤ D} [F.Additive] [G.Additive] (e : F ≅ G)
    {A B : CochainComplex C ℤ} (f : A ⟶ B)
    (h : Homotopy ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) 0) :
    Homotopy ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f) 0 := by
  let eC := NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)
  refine (Homotopy.ofEq ?_).trans
    (((h.compLeft (eC.inv.app A)).compRight (eC.hom.app B)).trans (Homotopy.ofEq ?_))
  · rw [Category.assoc, eC.hom.naturality f, ← Category.assoc, eC.inv_hom_id_app,
      Category.id_comp]
  · simp

/-- If $F(ba - 1)$ and $F(ab - 1)$ are null-homotopic, then $F(a)$ and $F(b)$ are a homotopy
equivalence. -/
def mapHomotopyEquivOfNullHomotopic (F : C ⥤ D) [F.Additive] {A B : CochainComplex C ℤ}
    (a : A ⟶ B) (b : B ⟶ A)
    (h₁ : Homotopy ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (a ≫ b - 𝟙 A)) 0)
    (h₂ : Homotopy ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (b ≫ a - 𝟙 B)) 0) :
    HomotopyEquiv ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj A)
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj B) where
  hom := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map a
  inv := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map b
  homotopyHomInvId := Homotopy.equivSubZero.symm
    ((Homotopy.ofEq (by rw [Functor.map_sub, Functor.map_comp, Functor.map_id])).trans h₁)
  homotopyInvHomId := Homotopy.equivSubZero.symm
    ((Homotopy.ofEq (by rw [Functor.map_sub, Functor.map_comp, Functor.map_id])).trans h₂)

end Homotopy

section Derived

variable {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
  [HasDerivedCategory.{d} A] [HasDerivedCategory.{d'} B] (F : A ⥤ B) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] {K L : CochainComplex A ℤ}

/-- If the map of complexes $a$ represents $F(\gamma)$ for an isomorphism $\gamma$ of the derived
category, then $a$ is an isomorphism in the derived category. -/
theorem isIso_Q_map_of_factors (γ : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L) [IsIso γ]
    (a : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L)
    (ha : F.mapDerivedCategory.map γ ≫ F.mapDerivedCategoryFactors.hom.app L =
      F.mapDerivedCategoryFactors.hom.app K ≫ DerivedCategory.Q.map a) :
    IsIso (DerivedCategory.Q.map a) := by
  have : IsIso (F.mapDerivedCategoryFactors.hom.app K ≫ DerivedCategory.Q.map a) :=
    ha ▸ inferInstance
  exact IsIso.of_isIso_comp_left (F.mapDerivedCategoryFactors.hom.app K) _

/-- Let $a$ be an isomorphism in the derived category and $b$ a map of complexes which represents
$F(a^{-1})$.  Then $F(a)$ and $b$ are inverse to each other in the derived category. -/
theorem Q_map_comp_eq_id_of_factors (a : K ⟶ L) [IsIso (DerivedCategory.Q.map a)]
    (b : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L ⟶
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    (hb : F.mapDerivedCategory.map (CategoryTheory.inv (DerivedCategory.Q.map a)) ≫
        F.mapDerivedCategoryFactors.hom.app K =
      F.mapDerivedCategoryFactors.hom.app L ≫ DerivedCategory.Q.map b) :
    DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map a ≫ b) = 𝟙 _ ∧
      DerivedCategory.Q.map (b ≫ (F.mapHomologicalComplex (ComplexShape.up ℤ)).map a) = 𝟙 _ := by
  have nat := F.mapDerivedCategoryFactors.hom.naturality a
  simp only [Functor.comp_map] at nat
  constructor
  · rw [← cancel_epi (F.mapDerivedCategoryFactors.hom.app K), Functor.map_comp,
      ← Category.assoc, ← nat, Category.assoc, ← hb, ← Category.assoc, ← Functor.map_comp,
      IsIso.hom_inv_id, Functor.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · rw [← cancel_epi (F.mapDerivedCategoryFactors.hom.app L), Functor.map_comp,
      ← Category.assoc, ← hb, Category.assoc, ← nat, ← Category.assoc, ← Functor.map_comp,
      IsIso.inv_hom_id, Functor.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

end Derived

end CategoryTheory.Functor

/-- If $ba = 1$ in the derived category, then the same holds for the conjugates of $a$ and $b$ by
isomorphisms of complexes. -/
theorem DerivedCategory.Q_map_conj_eq_id {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory.{d} C] {A B A' B' : CochainComplex C ℤ} (a : A ⟶ B) (b : B ⟶ A)
    (eA : A ≅ A') (eB : B ≅ B') (h : DerivedCategory.Q.map (a ≫ b) = 𝟙 _) :
    DerivedCategory.Q.map ((eA.inv ≫ a ≫ eB.hom) ≫ (eB.inv ≫ b ≫ eA.hom)) = 𝟙 _ := by
  have : (eA.inv ≫ a ≫ eB.hom) ≫ (eB.inv ≫ b ≫ eA.hom) = eA.inv ≫ (a ≫ b) ≫ eA.hom := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [this, Functor.map_comp, Functor.map_comp, h, Category.id_comp, ← Functor.map_comp,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id]

end
