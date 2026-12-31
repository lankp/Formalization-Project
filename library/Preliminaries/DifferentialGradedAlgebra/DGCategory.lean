/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DGA/DGCategory.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Differential graded categories

A differential graded category over a commutative ring `R` has complexes of `R`-modules as
morphisms, with an `R`-bilinear composition that satisfies the Leibniz rule and closed identities of
degree `0`. It has a category of complexes `Comp A`, whose morphisms are the closed morphisms of
degree `0`, and a homotopy category `K A`, whose morphisms are the cohomology classes of degree `0`.
A functor of differential graded categories induces functors on both.

## Main definitions

* `DGCategory`: differential graded categories
* `DGCategory.Comp`, `DGCategory.K`: the category of complexes and the homotopy category
* `DGCategory.compToK`: the functor `Comp A ⥤ K A`
* `DGCategory.DGFunctor`: functors of differential graded categories
* `DGCategory.DGFunctor.onComp`, `DGCategory.DGFunctor.onK`: the induced functors

## Implementation notes

Composition takes an equality `m + n = k` of degrees as an argument, so that no morphism is moved
along an equality of degrees.

## References

* [Stacks Project, Section 22.26](https://stacks.math.columbia.edu/tag/09L4)
-/

@[expose] public section

open CategoryTheory

universe v u

/-- A differential graded category over a commutative ring `R`: the morphisms from `x` to `y` form a
complex of `R`-modules, the composition is graded, `R`-bilinear, associative and satisfies the
Leibniz rule, and the identities are closed of degree `0`. -/
@[stacks 09L5]
structure DGCategory (R : Type*) [CommRing R] where
  /-- The objects. -/
  Obj : Type u
  /-- The morphisms of degree `n` from `x` to `y`. -/
  Hom : Obj → Obj → ℤ → Type v
  /-- The morphisms of degree `n` form an abelian group. -/
  addCommGroup : ∀ x y n, AddCommGroup (Hom x y n)
  /-- The morphisms of degree `n` form an `R`-module. -/
  module : ∀ x y n, @Module R (Hom x y n) _ (addCommGroup x y n).toAddCommMonoid
  /-- The differential, raising degree by one. -/
  d : ∀ {x y n}, Hom x y n → Hom x y (n + 1)
  /-- The differential is additive. -/
  d_add : ∀ {x y n} (f g : Hom x y n), d (f + g) = d f + d g
  /-- The differential is `R`-linear. -/
  d_smul : ∀ {x y n} (r : R) (f : Hom x y n), d (r • f) = r • d f
  /-- The differential has square zero. -/
  d_d : ∀ {x y n} (f : Hom x y n), d (d f) = 0
  /-- The composite of a morphism of degree `m` with one of degree `n`, in degree `k = m + n`. -/
  comp : ∀ {x y z} {m n k : ℤ}, m + n = k → Hom y z m → Hom x y n → Hom x z k
  /-- Composition is additive in the first argument. -/
  comp_add_left : ∀ {x y z} {m n k : ℤ} (h : m + n = k) (g₁ g₂ : Hom y z m) (f : Hom x y n),
    comp h (g₁ + g₂) f = comp h g₁ f + comp h g₂ f
  /-- Composition is additive in the second argument. -/
  comp_add_right : ∀ {x y z} {m n k : ℤ} (h : m + n = k) (g : Hom y z m) (f₁ f₂ : Hom x y n),
    comp h g (f₁ + f₂) = comp h g f₁ + comp h g f₂
  /-- Composition is `R`-linear in the first argument. -/
  comp_smul_left : ∀ {x y z} {m n k : ℤ} (h : m + n = k) (r : R) (g : Hom y z m) (f : Hom x y n),
    comp h (r • g) f = r • comp h g f
  /-- Composition is `R`-linear in the second argument. -/
  comp_smul_right : ∀ {x y z} {m n k : ℤ} (h : m + n = k) (r : R) (g : Hom y z m) (f : Hom x y n),
    comp h g (r • f) = r • comp h g f
  /-- The Leibniz rule `d (g ∘ f) = d g ∘ f + (-1)^m • g ∘ d f` for `g` of degree `m`. -/
  leibniz : ∀ {x y z} {m n k : ℤ} (h : m + n = k) (g : Hom y z m) (f : Hom x y n),
    d (comp h g f)
      = comp (by lia : (m + 1) + n = k + 1) (d g) f
        + (-1 : R)^(m.natAbs) • comp (by lia : m + (n + 1) = k + 1) g (d f)
  /-- Associativity of composition. -/
  assoc : ∀ {w x y z} {l m n p q r : ℤ}
    (h₁ : m + n = p) (h₂ : l + p = r) (h₃ : l + m = q) (h₄ : q + n = r)
    (e : Hom y z l) (g : Hom x y m) (f : Hom w x n),
    comp h₂ e (comp h₁ g f) = comp h₄ (comp h₃ e g) f
  /-- The identity morphism, of degree `0`. -/
  id : ∀ x, Hom x x 0
  /-- The identity is a left unit. -/
  id_comp : ∀ {x y} {n : ℤ} (f : Hom x y n), comp (by lia : (0 : ℤ) + n = n) (id y) f = f
  /-- The identity is a right unit. -/
  comp_id : ∀ {x y} {n : ℤ} (f : Hom x y n), comp (by lia : n + (0 : ℤ) = n) f (id x) = f
  /-- The identity is closed. -/
  d_id : ∀ x, d (id x) = 0

attribute [instance] DGCategory.addCommGroup DGCategory.module

namespace DGCategory

variable {R : Type*} [CommRing R] (A : DGCategory R)

/-- Composition with the zero morphism on the left is zero. -/
@[simp] lemma comp_zero_left {x y z : A.Obj} {m n k : ℤ} (h : m + n = k) (f : A.Hom x y n) :
    A.comp h (0 : A.Hom y z m) f = 0 := by
  simpa using (A.comp_add_left h (0 : A.Hom y z m) 0 f).symm

/-- Composition with the zero morphism on the right is zero. -/
@[simp] lemma comp_zero_right {x y z : A.Obj} {m n k : ℤ} (h : m + n = k) (g : A.Hom y z m) :
    A.comp h g (0 : A.Hom x y n) = 0 := by
  simpa using (A.comp_add_right h g (0 : A.Hom x y n) 0).symm

/-- Composition is compatible with subtraction in the first argument. -/
lemma comp_sub_left {x y z : A.Obj} {m n k : ℤ} (h : m + n = k)
    (g₁ g₂ : A.Hom y z m) (f : A.Hom x y n) :
    A.comp h (g₁ - g₂) f = A.comp h g₁ f - A.comp h g₂ f :=
  map_sub (AddMonoidHom.mk' (fun g ↦ A.comp h g f) fun a b ↦ A.comp_add_left h a b f) g₁ g₂

/-- Composition is compatible with subtraction in the second argument. -/
lemma comp_sub_right {x y z : A.Obj} {m n k : ℤ} (h : m + n = k)
    (g : A.Hom y z m) (f₁ f₂ : A.Hom x y n) :
    A.comp h g (f₁ - f₂) = A.comp h g f₁ - A.comp h g f₂ :=
  map_sub (AddMonoidHom.mk' (fun f ↦ A.comp h g f) fun a b ↦ A.comp_add_right h g a b) f₁ f₂

/-- The differential sends `0` to `0`. -/
lemma d_zero {x y : A.Obj} {n : ℤ} : A.d (0 : A.Hom x y n) = 0 := by
  simpa using (A.d_add (0 : A.Hom x y n) 0).symm

/-- The differential with values in degree `n`, for `m + 1 = n`. -/
def d' {x y : A.Obj} {m n : ℤ} (e : m + 1 = n) (f : A.Hom x y m) : A.Hom x y n := e ▸ A.d f

/-- The differential with values in degree `n`, as an additive map. -/
private def d'Hom {x y : A.Obj} {m n : ℤ} (e : m + 1 = n) : A.Hom x y m →+ A.Hom x y n :=
  AddMonoidHom.mk' (A.d' e) (by subst e; exact A.d_add)

/-- A closed morphism of degree `0`. -/
@[stacks 09L7 "category of complexes"]
abbrev Cocycle (x y : A.Obj) : Type _ := { f : A.Hom x y 0 // A.d f = 0 }

/-- The composite of two cocycles. -/
def compCocycle {x y z : A.Obj} (g : A.Cocycle y z) (f : A.Cocycle x y) : A.Cocycle x z :=
  ⟨A.comp (show (0 : ℤ) + 0 = 0 by lia) g.1 f.1, by
    rw [A.leibniz, g.2, f.2, A.comp_zero_left, A.comp_zero_right, smul_zero, add_zero]⟩

/-- The composite of a closed morphism `g` of degree `0` with a boundary is a boundary. -/
lemma comp_dboundary_right {x y z : A.Obj} (g : A.Hom y z 0) (hg : A.d g = 0) (h : A.Hom x y (-1)) :
    A.comp (show (0 : ℤ) + 0 = 0 by lia) g (A.d' (show (-1 : ℤ) + 1 = 0 by lia) h)
      = A.d' (show (-1 : ℤ) + 1 = 0 by lia)
          (A.comp (show (0 : ℤ) + (-1) = -1 by lia) g h) := by
  have hL := A.leibniz (show (0 : ℤ) + (-1) = -1 by lia) g h
  simp only [d']
  rw [hL, hg, A.comp_zero_left, show ((-1 : R) ^ (Int.natAbs 0)) = 1 by norm_num, one_smul]
  abel

/-- The composite of a boundary with a closed morphism `f` of degree `0` is a boundary. -/
lemma comp_dboundary_left {x y z : A.Obj} (f : A.Hom x y 0) (hf : A.d f = 0) (h : A.Hom y z (-1)) :
    A.comp (show (0 : ℤ) + 0 = 0 by lia) (A.d' (show (-1 : ℤ) + 1 = 0 by lia) h) f
      = A.d' (show (-1 : ℤ) + 1 = 0 by lia)
          (A.comp (show (-1 : ℤ) + 0 = -1 by lia) h f) := by
  have hL := A.leibniz (show (-1 : ℤ) + 0 = -1 by lia) h f
  simp only [d']
  rw [hL, hf, A.comp_zero_right, smul_zero]
  abel

/-- The category of complexes of `A`: the objects are those of `A` and the morphisms are the closed
morphisms of degree `0` [Stacks, Tag 09L7]. -/
@[stacks 09L7 "category of complexes"]
def Comp (A : DGCategory R) : Type _ := A.Obj

/-- The category structure on `Comp A`. -/
@[sga "4½ Etat_0 1.2.1" "more general", stacks 09L7 "category of complexes"]
instance instCategoryComp : Category (A.Comp) where
  Hom x y := A.Cocycle (x : A.Obj) (y : A.Obj)
  id x := ⟨A.id x, A.d_id x⟩
  comp f g := A.compCocycle g f
  id_comp f := Subtype.ext (A.comp_id f.1)
  comp_id f := Subtype.ext (A.id_comp f.1)
  assoc f g h := Subtype.ext (A.assoc rfl rfl rfl rfl h.1 g.1 f.1)

/-- Two cocycles are homotopic if their difference is a boundary. -/
def Homotopic {x y : A.Obj} (f g : A.Cocycle x y) : Prop :=
  ∃ h : A.Hom x y (-1), f.1 - g.1 = A.d' (show (-1 : ℤ) + 1 = 0 by lia) h

/-- Every cocycle is homotopic to itself. -/
lemma homotopic_refl {x y : A.Obj} (f : A.Cocycle x y) : A.Homotopic f f := by
  refine ⟨0, ?_⟩
  rw [show (0 : A.Hom x y (-1)) = (0 : A.Hom x y (-1)) - 0 by simp]
  simp [d', A.d_zero]

/-- Homotopy of cocycles is symmetric. -/
lemma homotopic_symm {x y : A.Obj} {f g : A.Cocycle x y} (hfg : A.Homotopic f g) :
    A.Homotopic g f := by
  obtain ⟨h, hh⟩ := hfg
  refine ⟨-h, ?_⟩
  have := map_neg (A.d'Hom (show (-1 : ℤ) + 1 = 0 by lia)) h
  rw [d'Hom, AddMonoidHom.mk'_apply] at this
  rw [this, ← hh]
  abel

/-- Homotopy of cocycles is transitive. -/
lemma homotopic_trans {x y : A.Obj} {f g k : A.Cocycle x y}
    (hfg : A.Homotopic f g) (hgk : A.Homotopic g k) : A.Homotopic f k := by
  obtain ⟨h₁, hh₁⟩ := hfg
  obtain ⟨h₂, hh₂⟩ := hgk
  refine ⟨h₁ + h₂, ?_⟩
  have := map_add (A.d'Hom (show (-1 : ℤ) + 1 = 0 by lia)) h₁ h₂
  rw [d'Hom, AddMonoidHom.mk'_apply] at this
  rw [this, ← hh₁, ← hh₂]
  abel

/-- Homotopy as an equivalence relation on the cocycles from `x` to `y`. -/
instance homotopySetoid (x y : A.Obj) : Setoid (A.Cocycle x y) where
  r := A.Homotopic
  iseqv := ⟨A.homotopic_refl, A.homotopic_symm, A.homotopic_trans⟩

/-- Composition of cocycles respects homotopy in the second argument. -/
lemma compCocycle_homotopic_right {x y z : A.Obj} (g : A.Cocycle y z) {f₁ f₂ : A.Cocycle x y}
    (hf : A.Homotopic f₁ f₂) : A.Homotopic (A.compCocycle g f₁) (A.compCocycle g f₂) := by
  obtain ⟨h, hh⟩ := hf
  refine ⟨A.comp (show (0 : ℤ) + (-1) = -1 by lia) g.1 h, ?_⟩
  simp only [compCocycle]
  rw [← A.comp_sub_right, hh, ← A.comp_dboundary_right g.1 g.2 h]

/-- Composition of cocycles respects homotopy in the first argument. -/
lemma compCocycle_homotopic_left {x y z : A.Obj} {g₁ g₂ : A.Cocycle y z} (f : A.Cocycle x y)
    (hg : A.Homotopic g₁ g₂) : A.Homotopic (A.compCocycle g₁ f) (A.compCocycle g₂ f) := by
  obtain ⟨h, hh⟩ := hg
  refine ⟨A.comp (show (-1 : ℤ) + 0 = -1 by lia) h f.1, ?_⟩
  simp only [compCocycle]
  rw [← A.comp_sub_left, hh, ← A.comp_dboundary_left f.1 f.2 h]

/-- The homotopy category of `A`: the objects are those of `A` and the morphisms are the cohomology
classes of degree `0` [Stacks, Tag 09L7]. -/
@[sga "4½ Etat_0 1.2.2", stacks 09L7 "homotopy category"]
def K (A : DGCategory R) : Type _ := A.Obj

/-- Morphisms of `K A` are homotopy classes of cocycles. -/
@[sga "4 XVII 2.2.8" "absolute (non-fibered)", stacks 09L7 "homotopy category"]
abbrev HomotopyClass (x y : A.Obj) : Type _ := Quotient (A.homotopySetoid x y)

/-- The composite of homotopy classes. -/
@[sga "4½ Etat_0 1.2.2"]
def compK {x y z : A.Obj} (g : A.HomotopyClass y z) (f : A.HomotopyClass x y) :
    A.HomotopyClass x z :=
  Quotient.map₂ (fun g f ↦ A.compCocycle g f)
    (fun _ g₂ hg f₁ _ hf ↦
      A.homotopic_trans (A.compCocycle_homotopic_left f₁ hg)
        (A.compCocycle_homotopic_right g₂ hf)) g f

/-- The category structure on `K A`. -/
@[sga "4½ Etat_0 1.2.2" "more general", stacks 09L7 "homotopy category"]
instance instCategoryK : Category (A.K) where
  Hom x y := A.HomotopyClass (x : A.Obj) (y : A.Obj)
  id x := Quotient.mk _ ⟨A.id x, A.d_id x⟩
  comp f g := A.compK g f
  id_comp {x y} f :=
    Quotient.inductionOn f fun f ↦ congrArg (Quotient.mk _) (Subtype.ext (A.comp_id f.1))
  comp_id {x y} f :=
    Quotient.inductionOn f fun f ↦ congrArg (Quotient.mk _) (Subtype.ext (A.id_comp f.1))
  assoc {w x y z} f g h := by
    refine Quotient.inductionOn₃ f g h (fun f g h ↦ ?_)
    simp only [compK, Quotient.map₂_mk]
    exact congrArg (Quotient.mk _) (Subtype.ext (A.assoc rfl rfl rfl rfl h.1 g.1 f.1))

/-- A functor of differential graded categories: a map on objects and `R`-linear maps of complexes
on morphisms, compatible with composition and identities. -/
@[stacks 09L6]
structure DGFunctor {R : Type*} [CommRing R] (A B : DGCategory R) where
  /-- The map on objects. -/
  obj : A.Obj → B.Obj
  /-- The map on morphisms of degree `n`. -/
  map : ∀ {x y : A.Obj} {n : ℤ}, A.Hom x y n → B.Hom (obj x) (obj y) n
  /-- `F` is additive on morphisms. -/
  map_add : ∀ {x y : A.Obj} {n : ℤ} (f g : A.Hom x y n), map (f + g) = map f + map g
  /-- `F` is `R`-linear on morphisms. -/
  map_smul : ∀ {x y : A.Obj} {n : ℤ} (r : R) (f : A.Hom x y n), map (r • f) = r • map f
  /-- `F` commutes with the differential. -/
  map_d : ∀ {x y : A.Obj} {n : ℤ} (f : A.Hom x y n), map (A.d f) = B.d (map f)
  /-- `F` preserves composition. -/
  map_comp : ∀ {x y z : A.Obj} {m n k : ℤ} (h : m + n = k) (g : A.Hom y z m) (f : A.Hom x y n),
    map (A.comp h g f) = B.comp h (map g) (map f)
  /-- `F` preserves identities. -/
  map_id : ∀ x : A.Obj, map (A.id x) = B.id (obj x)

/-- A functor of differential graded categories sends `0` to `0`. -/
lemma DGFunctor.map_zero {A B : DGCategory R} (F : DGFunctor A B) {x y : A.Obj} {n : ℤ} :
    F.map (0 : A.Hom x y n) = 0 := by
  simpa using (F.map_add (0 : A.Hom x y n) 0).symm

/-- The image of a cocycle is a cocycle. -/
lemma DGFunctor.map_cocycle {A B : DGCategory R} (F : DGFunctor A B) {x y : A.Obj}
    (f : A.Cocycle x y) : B.d (F.map f.1) = 0 := by
  rw [← F.map_d, f.2, F.map_zero]

/-- The image of a cocycle, as a cocycle. -/
def DGFunctor.mapCocycle {A B : DGCategory R} (F : DGFunctor A B) {x y : A.Obj}
    (f : A.Cocycle x y) : B.Cocycle (F.obj x) (F.obj y) :=
  ⟨F.map f.1, F.map_cocycle f⟩

/-- The functor `Comp A ⥤ Comp B` induced by `F`. -/
def DGFunctor.onComp {A B : DGCategory R} (F : DGFunctor A B) : A.Comp ⥤ B.Comp where
  obj x := F.obj x
  map f := F.mapCocycle f
  map_id x := Subtype.ext (F.map_id x)
  map_comp f g := Subtype.ext (F.map_comp _ g.1 f.1)

/-- The map on homotopy classes induced by `F`. -/
def DGFunctor.mapHomotopyClass {A B : DGCategory R} (F : DGFunctor A B) {x y : A.Obj}
    (f : A.HomotopyClass x y) : B.HomotopyClass (F.obj x) (F.obj y) :=
  Quotient.map (fun f ↦ F.mapCocycle f)
    (fun f₁ f₂ hf ↦ by
      obtain ⟨h, hh⟩ := hf
      refine ⟨F.map h, ?_⟩
      have : (F.mapCocycle f₁).1 - (F.mapCocycle f₂).1 = F.map (f₁.1 - f₂.1) := by
        simp only [DGFunctor.mapCocycle]
        rw [show f₁.1 - f₂.1 = f₁.1 + (-1 : R) • f₂.1 by rw [neg_one_smul, sub_eq_add_neg],
          F.map_add, F.map_smul, neg_one_smul]
        abel
      rw [this, hh]
      simp only [d']
      rw [F.map_d]) f

/-- The functor `K A ⥤ K B` induced by `F`. -/
def DGFunctor.onK {A B : DGCategory R} (F : DGFunctor A B) : A.K ⥤ B.K where
  obj x := F.obj x
  map f := F.mapHomotopyClass f
  map_id x := congrArg (Quotient.mk _) (Subtype.ext (F.map_id x))
  map_comp f g :=
    Quotient.inductionOn₂ f g fun f g ↦
      congrArg (Quotient.mk _) (Subtype.ext (F.map_comp _ g.1 f.1))

/-- The functor `Comp A ⥤ K A` that sends a cocycle to its homotopy class. -/
@[sga "4½ Etat_0 1.2.2"]
def compToK (A : DGCategory R) : A.Comp ⥤ A.K where
  obj x := x
  map f := Quotient.mk _ f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functors induced by a functor `F` of differential graded categories commute with the
functors `Comp ⥤ K`. -/
@[stacks 09L8]
theorem compToK_comp_onK {A B : DGCategory R} (F : DGFunctor A B) :
    compToK A ⋙ F.onK = F.onComp ⋙ compToK B :=
  rfl

end DGCategory
