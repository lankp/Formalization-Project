/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Preadditive/RetractsOfFiniteFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Morphisms out of a generator, on retracts of finite free objects

Let `C` be a preadditive category with finite biproducts, `O` an object of `C`, `R` a
commutative ring and `ρ : R →+* End O` a ring isomorphism. Then `Hom(O, M)` is an `R`-module,
`r • s = ρ r ≫ s`, functorially in `M`. On the retracts of finite biproducts of copies of `O`
this functor is fully faithful with finite projective values, and it is compatible with base
change along an additive functor `F` with `F O ≅ O'`.

## Main definitions

* `CategoryTheory.IsRetractOfFiniteFree`: an object is a retract of `O^{⊕n}` for some `n`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v w u u'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {R : Type w} [CommRing R]

/-! ### The module of morphisms out of `O` -/

variable (O : C) (ρ : R →+* End O)

/-! ### Retracts of finite free objects -/

/-- An object is a *retract of a finite free object* when it is a retract of `O^{⊕n}`, the
biproduct of `n` copies of `O`, for some `n`. -/
def IsRetractOfFiniteFree [HasFiniteBiproducts C] (O M : C) : Prop :=
  ∃ (n : ℕ) (i : M ⟶ ⨁ fun _ : Fin n => O) (p : (⨁ fun _ : Fin n => O) ⟶ M), i ≫ p = 𝟙 M

variable {O} in
/-- Being a retract of a finite free object is invariant under isomorphism. -/
lemma IsRetractOfFiniteFree.of_iso [HasFiniteBiproducts C] {M N : C}
    (h : IsRetractOfFiniteFree O M) (e : M ≅ N) : IsRetractOfFiniteFree O N := by
  obtain ⟨n, i, p, hip⟩ := h
  exact ⟨n, e.inv ≫ i, p ≫ e.hom, by simp [reassoc_of% hip]⟩

/-- `O` itself is a retract of a finite free object. -/
lemma isRetractOfFiniteFree_self [HasFiniteBiproducts C] : IsRetractOfFiniteFree O O :=
  ⟨1, biproduct.ι (fun _ : Fin 1 => O) 0, biproduct.π _ 0, biproduct.ι_π_self _ _⟩

/-! ### Lifting morphisms, homotopies and homotopy equivalences -/

/-- Extension of scalars is additive. -/
instance _root_.ModuleCat.extendScalars_additive {R : Type u} {S : Type w} [CommRing R] [CommRing S]
    (f : R →+* S) : (ModuleCat.extendScalars.{u, w, max w v} f).Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts
    (ModuleCat.extendScalars.{u, w, max w v} f)
  exact Functor.additive_of_preservesBinaryBiproducts _

/-! ### Natural transformations between additive functors on retracts -/

section BaseChangeIso

variable {C : Type u} [Category.{w + 1} C] [Preadditive C] {R : Type w} [CommRing R]
  {O : C} {ρ : R →+* End O} {D : Type u'} [Category.{w + 1} D] [Preadditive D]
  {R' : Type w} [CommRing R']
  {O' : D} (ρ' : R' →+* End O') (hρ' : Function.Bijective ρ')
  (F : C ⥤ D) [hF : F.Additive] (e : F.obj O ≅ O') [HasFiniteBiproducts C]

/-- Extension of scalars between rings in the universe `w` on modules in the universe `w + 1` is
additive. -/
local instance extendScalars_additive_succ {R₁ R₂ : Type w} [CommRing R₁] [CommRing R₂]
    (f : R₁ →+* R₂) : (ModuleCat.extendScalars.{w, w, w + 1} f).Additive :=
  ModuleCat.extendScalars_additive.{w + 1, w, w} f

/-- `F` carries retracts of finite free objects to retracts of finite free objects. -/
lemma IsRetractOfFiniteFree.map [HasFiniteBiproducts D] (e : F.obj O ≅ O') {M : C}
    (hM : IsRetractOfFiniteFree O M) : IsRetractOfFiniteFree O' (F.obj M) := by
  obtain ⟨n, i, p, hip⟩ := hM
  let b : F.obj (⨁ fun _ : Fin n => O) ≅ ⨁ fun _ : Fin n => O' :=
    F.mapBiproduct _ ≪≫ biproduct.mapIso fun _ => e
  exact ⟨n, F.map i ≫ b.hom, b.inv ≫ F.map p, by simp [← F.map_comp, hip]⟩

end BaseChangeIso

end CategoryTheory
