/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/PullbackData/LimitHomSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SectionsColimitDescent
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Preliminaries.CohomologyOfSheaves.Quot.DerivedPullbackSectionFunctor
public import Preliminaries.DerivedCategories.Perfect.LimitHomDescent.System

/-!
# Systems of morphism sets along a directed system over a base, for a pullback pseudofunctor

Let `P` be a coherent pullback pseudofunctor datum on a category `A`: a category `D a` for each
object, an inverse image `f^* : D b ⥤ D a` for each morphism `f : a ⟶ b`, and the coherent unit
and composition comparisons.  Let `j ↦ T_j` be a directed system of objects of `A` over a base `b`,
with transition morphisms `t_{ij} : T_j ⟶ T_i` over `b` and a cone `T ⟶ T_j` over `b`.  For two
objects `X`, `Y` of `D b` the inverse images to the stages and to the vertex give a system of
morphism sets

`Hom(k_j^*X, k_j^*Y) ⟶ Hom(k^*X, k^*Y)`,

whose maps apply the inverse image along the morphisms of the system and read the result through
the comparisons.  This file sets up that system and proves the closure properties of the statement
that `Hom(k^*X, k^*Y)` is its filtered colimit.  It is the abstract form of
`DCAG.LimitHomDescent.SchemeSystem` of
`library/Preliminaries/DerivedCategories/Perfect/LimitHomDescent/System.lean`, which is the case of
the
derived pullback on schemes; the case used here is the derived pullback of modules on algebraic
spaces, `AlgebraicGeometry.Space.smallEtaleDerivedPullbackData`.

## Main definitions

* `CategoryTheory.PullbackData.factorHom`: the map of morphism sets attached to a factorisation
  `f ≫ g = k`.
* `CategoryTheory.PullbackData.LimitSystem`: a directed system over a base with a cone.
* `CategoryTheory.PullbackData.LimitSystem.trans` and `projHom`: the maps of the system of
  morphism sets.
* `CategoryTheory.PullbackData.LimitSystem.IsColim`: `Hom(k^*X, k^*Y)` is the filtered colimit
  of the `Hom(k_j^*X, k_j^*Y)`.

## Main results

* `CategoryTheory.PullbackData.factorHom_comp`: the maps attached to factorisations compose,
  which is the associativity coherence of the datum.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v₁ u₁ v₂ u₂

namespace CategoryTheory.PullbackData

variable {A : Type u₁} [Category.{v₁} A] {D : A → Type u₂} [∀ a, Category.{v₂} (D a)]
  (P : PullbackData A D)

/-! ### The map attached to a factorisation -/

section Factor

variable {a b c : A}

/-- **The map of morphism sets attached to a factorisation** `f ≫ g = k`: a morphism
`g^*X ⟶ g^*Y` is sent to its inverse image along `f`, read through the comparison
`k^* ≅ g^* ⋙ f^*` at both ends. -/
def factorHom {f : a ⟶ b} {g : b ⟶ c} {k : a ⟶ c} (h : f ≫ g = k) {X Y : D c}
    (φ : (P.pull g).obj X ⟶ (P.pull g).obj Y) : (P.pull k).obj X ⟶ (P.pull k).obj Y :=
  Functor.conjHom (P.triangle h) φ

variable {P}

/-- **The maps attached to factorisations compose**: for `f ≫ g = k`, `g ≫ p = q`, `f ≫ q = r`
and `k ≫ p = r`, the map attached to `k ≫ p = r` is the map attached to `g ≫ p = q` followed by
the map attached to `f ≫ q = r`.  This is the associativity coherence of the datum. -/
theorem factorHom_comp (hP : P.IsCoherent) {d : A} {f : a ⟶ b} {g : b ⟶ c} {p : c ⟶ d}
    {k : a ⟶ c} {q : b ⟶ d} {r : a ⟶ d} (hk : f ≫ g = k) (hq : g ≫ p = q) (hr : f ≫ q = r)
    (hkr : k ≫ p = r) {X Y : D d} (φ : (P.pull p).obj X ⟶ (P.pull p).obj Y) :
    P.factorHom hkr φ = P.factorHom hr (P.factorHom hq φ) :=
  Functor.conjHom_comp _ _ _ _ (hP.triangle_comp' hk hq hr hkr) φ

section Preadditive

variable [∀ a, Preadditive (D a)] [∀ {a b : A} (f : a ⟶ b), (P.pull f).Additive]

/-- The map attached to a factorisation is additive. -/
theorem factorHom_add {f : a ⟶ b} {g : b ⟶ c} {k : a ⟶ c} (h : f ≫ g = k) {X Y : D c}
    (φ ψ : (P.pull g).obj X ⟶ (P.pull g).obj Y) :
    P.factorHom h (φ + ψ) = P.factorHom h φ + P.factorHom h ψ := by
  simp only [factorHom, Functor.conjHom, Functor.map_add, Preadditive.comp_add,
    Preadditive.add_comp]

end Preadditive

end Factor

/-! ### Systems over a base -/

/-- **A directed system over a base `b`, with a cone over it.**  The stages `T_j`, the structure
morphisms `k_j : T_j ⟶ b`, the transition morphisms `t_{ij} : T_j ⟶ T_i` over `b` for `i ≤ j`,
which compose, and a vertex `T` with a structure morphism `T ⟶ b` and projections `p_j : T ⟶ T_j`
over `b` compatible with the transition morphisms. -/
structure LimitSystem (b : A) (J : Type w) [Preorder J] where
  /-- The stage `T_j`. -/
  stage : J → A
  /-- The structure morphism `T_j ⟶ b`. -/
  toBase : ∀ j, stage j ⟶ b
  /-- The transition morphism `T_j ⟶ T_i` for `i ≤ j`. -/
  transition : ∀ {i j : J}, i ≤ j → (stage j ⟶ stage i)
  /-- The transition morphisms lie over `b`. -/
  transition_toBase : ∀ {i j : J} (h : i ≤ j), transition h ≫ toBase i = toBase j
  /-- The transition morphisms compose. -/
  transition_comp : ∀ {i j k : J} (h : i ≤ j) (h' : j ≤ k),
    transition h' ≫ transition h = transition (h.trans h')
  /-- The vertex `T`. -/
  limit : A
  /-- The structure morphism `T ⟶ b`. -/
  limitToBase : limit ⟶ b
  /-- The projection `T ⟶ T_j`. -/
  proj : ∀ j, limit ⟶ stage j
  /-- The projections lie over `b`. -/
  proj_toBase : ∀ j, proj j ≫ toBase j = limitToBase
  /-- The projections are compatible with the transition morphisms. -/
  proj_transition : ∀ {i j : J} (h : i ≤ j), proj j ≫ transition h = proj i

namespace LimitSystem

variable {P} {b : A} {J : Type w} [Preorder J] (S : LimitSystem (A := A) b J)

/-- The transition map `Hom(k_i^*X, k_i^*Y) ⟶ Hom(k_j^*X, k_j^*Y)` for `i ≤ j`. -/
def trans (P : PullbackData A D) (X Y : D b) (i j : J) (h : i ≤ j) :
    ((P.pull (S.toBase i)).obj X ⟶ (P.pull (S.toBase i)).obj Y) →
      ((P.pull (S.toBase j)).obj X ⟶ (P.pull (S.toBase j)).obj Y) :=
  P.factorHom (S.transition_toBase h)

/-- The map `Hom(k_j^*X, k_j^*Y) ⟶ Hom(k^*X, k^*Y)` to the vertex. -/
def projHom (P : PullbackData A D) (X Y : D b) (j : J) :
    ((P.pull (S.toBase j)).obj X ⟶ (P.pull (S.toBase j)).obj Y) →
      ((P.pull S.limitToBase).obj X ⟶ (P.pull S.limitToBase).obj Y) :=
  P.factorHom (S.proj_toBase j)

/-- **`Hom(k^*X, k^*Y)` is the filtered colimit of the `Hom(k_j^*X, k_j^*Y)`**, in the
elementwise form `DCAG.IsStagesColimit`. -/
def IsColim (P : PullbackData A D) (X Y : D b) : Prop :=
  DCAG.IsStagesColimit (S.trans P X Y) (S.projHom P X Y)

variable {S}

section Coherent

variable (hP : P.IsCoherent)
include hP

/-- The maps to the vertex are compatible with the transition maps. -/
theorem projHom_trans (X Y : D b) {i j : J} (h : i ≤ j)
    (φ : (P.pull (S.toBase i)).obj X ⟶ (P.pull (S.toBase i)).obj Y) :
    S.projHom P X Y j (S.trans P X Y i j h φ) = S.projHom P X Y i φ :=
  (factorHom_comp hP (S.proj_transition h) (S.transition_toBase h) (S.proj_toBase j)
    (S.proj_toBase i) φ).symm

end Coherent

end LimitSystem

end CategoryTheory.PullbackData

end
