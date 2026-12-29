/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/IdealSheafPowers.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.RingTheory.Ideal.Operations
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedDegreeColimits
public import Preliminaries.Tags.StacksAttribute

/-!
# Powers of a sheaf of ideals and the associated graded algebra

Let `R` be a sheaf of rings on a site and let `𝓘 ⊆ R` be a sheaf submodule of the free rank-one
module, that is, a sheaf of ideals.  Its `n`-th power `𝓘ⁿ` is the sheaf of ideals whose sections
over an object are the sections lying, locally on a covering sieve, in the `n`-th power of the
ideal of sections.  The powers decrease, the zeroth is everything, the first is `𝓘`, and they
multiply: `𝓘ⁿ · 𝓘ᵐ ⊆ 𝓘ⁿ⁺ᵐ`.

Extending the family by the zero sheaf of ideals in negative degrees makes `⨁_n 𝓘ⁿ` a sheaf of
`ℤ`-graded `R`-algebras, concentrated in nonnegative degrees, whose multiplication is the
multiplication of sections of `R`.

## Main definitions

* `SheafOfModules.zeroIdealSheaf`: the zero sheaf of ideals.
* `SheafOfModules.idealSheafPow`: the `n`-th power of a sheaf of ideals, for `n : ℕ`.
* `SheafOfModules.idealSheafZPow`: the same family extended by zero in negative degrees.

## Main results

* `SheafOfModules.mem_idealSheafPow_of_mem_pow`: a section of the `n`-th power of the ideal of
  sections is a section of the `n`-th power of the sheaf of ideals.
* `SheafOfModules.mem_idealSheafPow_zero`, `SheafOfModules.idealSheafPow_one` and
  `SheafOfModules.idealSheafPow_antitone`: the zeroth power is everything, the first power is
  `𝓘` itself, and the powers decrease.
* `SheafOfModules.idealSheafZPow_of_neg`: in negative degrees the extended family is the zero
  sheaf of ideals, so the graded algebra is concentrated in nonnegative degrees.

## Implementation notes

The power is defined by its membership sieve rather than as an infimum of sheaf submodules.
Membership of `x` in `𝓘ⁿ` over `X` is covering of the sieve of all `f : W ⟶ X` whose restriction
of `x` lies in `𝓘(W)ⁿ`; that this is a sieve is the fact that a restriction map is a ring
homomorphism and therefore carries `𝓘(W)ⁿ` into `𝓘(W')ⁿ`.  Defining the power this way makes all
four properties above local statements about the ideals of sections, which the infimum
description does not: with the infimum, multiplicativity of the family is a statement about an
arbitrary sheaf submodule containing the sectionwise powers and has no sectionwise proof.

Every statement below is phrased with the sections of the structure sheaf in the ring
`ToType (R.obj.obj X)` and with the ideals of sections as `Ideal (ToType (R.obj.obj X))`,
through `SheafOfModules.idealAt`, rather than with the sections of the free rank-one module;
the two agree, but only the first carries the ring structure that the powers and their products
are stated in.  The fields of the sheaf submodules built below are therefore always filled by a
previously stated lemma rather than proved in place.

Commutativity of the sections of `R` is carried as the hypothesis `hcomm` rather than by taking
`R` to be a sheaf of commutative rings, because `SheafOfModules` is indexed by a `RingCat`-valued
sheaf.  It is used exactly twice: for the right-hand scalar law of the multiplication, and for
the degree-zero case of `mul_mem_idealAt_pow_add`, where the second factor is an arbitrary
section of `R` and the first has to be absorbed by a left ideal.  Both are instances of the
observation recorded in the implementation notes of
`Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedDegreeColimits`: the two
scalar laws of
a bilinear map of sheaves of modules already force the commutators of `R` to act trivially, so
the notion is faithful exactly in the commutative case.

The zero sheaf of ideals is constructed explicitly rather than taken to be the bottom element of
the lattice of sheaf submodules: that element is an infimum, and identifying its sections with
`0` is the same separatedness argument with the construction in the way.

## References

* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public section

open CategoryTheory Opposite

universe t v u

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

/-! ### Sheaves of ideals through their ideals of sections -/

section Generalities

/-- The ideal of sections of a sheaf of ideals over an object of the site. -/
abbrev idealAt (I : (unit R).Submodule) (X : Cᵒᵖ) : Ideal (ToType (R.obj.obj X)) := I.obj X

/-- Two sheaf submodules of the structure sheaf with the same ideals of sections agree. -/
theorem idealSheaf_ext {I K : (unit R).Submodule} (h : ∀ X : Cᵒᵖ, idealAt I X = idealAt K X) :
    I = K :=
  SheafOfModules.Submodule.ext (PresheafOfModules.Submodule.ext h)

/-- Restriction of sections along a composite is the composite of the restrictions. -/
theorem structureMap_comp_apply {X Y Z : Cᵒᵖ} (g : X ⟶ Y) (h : Y ⟶ Z)
    (x : ToType (R.obj.obj X)) :
    (R.obj.map (g ≫ h)).hom x = (R.obj.map h).hom ((R.obj.map g).hom x) := by
  rw [R.obj.map_comp]
  rfl

/-- Restriction of sections carries the ideal of sections of a sheaf of ideals into the ideal of
sections over the smaller object. -/
theorem map_mem_idealAt {I : (unit R).Submodule} {X Y : Cᵒᵖ} (g : X ⟶ Y)
    {x : ToType (R.obj.obj X)} (hx : x ∈ idealAt I X) :
    (R.obj.map g).hom x ∈ idealAt I Y :=
  I.map_mem g hx

/-- **Membership in a sheaf of ideals is local.** -/
theorem mem_idealAt_of_sieve (I : (unit R).Submodule) {X : Cᵒᵖ} (s : ToType (R.obj.obj X))
    (T : Sieve X.unop) (hT : T ∈ J X.unop)
    (h : ∀ ⦃W : C⦄ (f : W ⟶ X.unop), T f → (R.obj.map f.op).hom s ∈ idealAt I (op W)) :
    s ∈ idealAt I X :=
  I.isSheaf s (J.superset_covering (fun _ f hf => h f hf) hT)

/-- **A section of the structure sheaf which vanishes locally vanishes.** -/
theorem eq_zero_of_locally_zero {X : Cᵒᵖ} (s : ToType (R.obj.obj X))
    (T : Sieve X.unop) (hT : T ∈ J X.unop)
    (h : ∀ ⦃W : C⦄ (f : W ⟶ X.unop), T f → (R.obj.map f.op).hom s = 0) : s = 0 :=
  (unit R).isSheaf.isSeparated X.unop T hT s 0 (fun _ f hf => by
    rw [show ((unit R).val.presheaf.map f.op) s = (R.obj.map f.op).hom s from rfl, h f hf,
      show ((unit R).val.presheaf.map f.op) 0 = (R.obj.map f.op).hom 0 from rfl, map_zero])

/-- A section of the zero ideal of sections is zero. -/
theorem eq_zero_of_mem_bot {X : Cᵒᵖ} {s : ToType (R.obj.obj X)}
    (hs : s ∈ (⊥ : Ideal (ToType (R.obj.obj X)))) : s = 0 :=
  Submodule.mem_bot _ |>.mp hs

/-- The zero ideal of sections is stable under restriction. -/
theorem map_mem_bot {X Y : Cᵒᵖ} (g : X ⟶ Y) {x : ToType (R.obj.obj X)}
    (hx : x ∈ (⊥ : Ideal (ToType (R.obj.obj X)))) :
    (R.obj.map g).hom x ∈ (⊥ : Ideal (ToType (R.obj.obj Y))) := by
  rw [eq_zero_of_mem_bot hx, map_zero]
  exact zero_mem _

/-- Membership in the zero ideal of sections is local. -/
theorem mem_bot_of_sieve {X : Cᵒᵖ} (s : ToType (R.obj.obj X)) (T : Sieve X.unop)
    (hT : T ∈ J X.unop)
    (h : ∀ ⦃W : C⦄ (f : W ⟶ X.unop), T f →
      (R.obj.map f.op).hom s ∈ (⊥ : Ideal (ToType (R.obj.obj (op W))))) :
    s ∈ (⊥ : Ideal (ToType (R.obj.obj X))) :=
  (Submodule.mem_bot _).2 (eq_zero_of_locally_zero s T hT fun _ f hf => eq_zero_of_mem_bot (h f hf))

/-- **The zero sheaf of ideals.**  Its ideal of sections over every object is zero. -/
def zeroIdealSheaf : (unit R).Submodule where
  obj X := (⊥ : Ideal (ToType (R.obj.obj X)))
  map {_ _} g {_} hx := map_mem_bot g hx
  isSheaf {_} s hs := mem_bot_of_sieve s _ hs (fun _ _f hf => hf)

/-- The ideal of sections of the zero sheaf of ideals over every object is zero. -/
theorem idealAt_zeroIdealSheaf (X : Cᵒᵖ) :
    idealAt (zeroIdealSheaf (R := R)) X = ⊥ :=
  rfl

end Generalities

/-! ### Powers of the ideals of sections -/

section Sections

variable {I : (unit R).Submodule}

/-- Every section lies in the zeroth power of the ideal of sections. -/
private theorem mem_idealAt_pow_zero {I : (unit R).Submodule} {X : Cᵒᵖ}
    (x : ToType (R.obj.obj X)) : x ∈ idealAt I X ^ 0 := by
  rw [Submodule.pow_zero, Ideal.one_eq_top]
  exact Submodule.mem_top

/-- **Restriction of sections respects the powers of the ideal of sections**: it carries
`𝓘(X)ⁿ` into `𝓘(Y)ⁿ`. -/
theorem map_mem_idealAt_pow {X Y : Cᵒᵖ} (g : X ⟶ Y) (n : ℕ) {x : ToType (R.obj.obj X)}
    (hx : x ∈ idealAt I X ^ n) : (R.obj.map g).hom x ∈ idealAt I Y ^ n := by
  induction n generalizing x with
  | zero => exact mem_idealAt_pow_zero _
  | succ n ih =>
    rw [Submodule.pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun y z hy hz => ?_)
    · rw [map_mul, Submodule.pow_succ]
      exact Submodule.mul_mem_mul (ih ha) (map_mem_idealAt g hb)
    · rw [map_add]
      exact add_mem hy hz

end Sections

/-! ### Powers of a sheaf of ideals -/

section Powers

variable (I : (unit R).Submodule)

/-- The sieve of objects over which a local section of the structure sheaf restricts into the
`n`-th power of the ideal of sections of a sheaf of ideals. -/
def powSieve (n : ℕ) {X : Cᵒᵖ} (x : ToType (R.obj.obj X)) : Sieve X.unop where
  arrows W f := (R.obj.map f.op).hom x ∈ idealAt I (op W) ^ n
  downward_closed := by
    intro W W' f hf g
    have h : ((g ≫ f).op : X ⟶ op W') = f.op ≫ g.op := rfl
    change (R.obj.map ((g ≫ f).op)).hom x ∈ _
    rw [h, structureMap_comp_apply]
    exact map_mem_idealAt_pow g.op n hf

/-- An arrow `f : W ⟶ X` lies in the membership sieve of `x` for the `n`-th power exactly when the
restriction of `x` along `f` lies in `𝓘(W)ⁿ`. -/
theorem mem_powSieve_iff (n : ℕ) {X : Cᵒᵖ} (x : ToType (R.obj.obj X)) {W : C} (f : W ⟶ X.unop) :
    powSieve I n x f ↔ (R.obj.map f.op).hom x ∈ idealAt I (op W) ^ n :=
  Iff.rfl

/-- Restricting a section pulls back its membership sieve. -/
theorem powSieve_map (n : ℕ) {X Y : Cᵒᵖ} (g : X ⟶ Y) (x : ToType (R.obj.obj X)) :
    powSieve I n ((R.obj.map g).hom x) = (powSieve I n x).pullback g.unop := by
  refine Sieve.ext (fun W f => ?_)
  have h : ((f ≫ g.unop).op : X ⟶ op W) = g ≫ f.op := rfl
  change (R.obj.map f.op).hom ((R.obj.map g).hom x) ∈ _ ↔
    (R.obj.map ((f ≫ g.unop).op)).hom x ∈ _
  rw [h, structureMap_comp_apply]

/-- The membership condition of the `n`-th power is stable under addition. -/
theorem powSieve_add_mem (n : ℕ) {X : Cᵒᵖ} {x y : ToType (R.obj.obj X)}
    (hx : powSieve I n x ∈ J X.unop) (hy : powSieve I n y ∈ J X.unop) :
    powSieve I n (x + y) ∈ J X.unop :=
  J.superset_covering (fun W f hf => by
    change (R.obj.map f.op).hom (x + y) ∈ _
    rw [map_add]
    exact add_mem hf.1 hf.2) (J.intersection_covering hx hy)

/-- The zero section satisfies the membership condition of the `n`-th power. -/
theorem powSieve_zero_mem (n : ℕ) (X : Cᵒᵖ) :
    powSieve I n (0 : ToType (R.obj.obj X)) ∈ J X.unop :=
  J.superset_covering (fun W f _ => by
    change (R.obj.map f.op).hom 0 ∈ _
    rw [map_zero]
    exact zero_mem _) (J.top_mem X.unop)

/-- The membership condition of the `n`-th power is stable under multiplication by a section of
the structure sheaf. -/
theorem powSieve_mul_mem (n : ℕ) {X : Cᵒᵖ} (r : ToType (R.obj.obj X))
    {x : ToType (R.obj.obj X)} (hx : powSieve I n x ∈ J X.unop) :
    powSieve I n (r * x) ∈ J X.unop :=
  J.superset_covering (fun W f hf => by
    change (R.obj.map f.op).hom (r * x) ∈ _
    rw [map_mul, ← smul_eq_mul]
    exact Submodule.smul_mem _ _ hf) hx

/-- The membership condition of the `n`-th power is stable under restriction. -/
theorem powSieve_map_mem (n : ℕ) {X Y : Cᵒᵖ} (g : X ⟶ Y) {x : ToType (R.obj.obj X)}
    (hx : powSieve I n x ∈ J X.unop) :
    powSieve I n ((R.obj.map g).hom x) ∈ J Y.unop := by
  rw [powSieve_map]
  exact J.pullback_stable g.unop hx

/-- The membership condition of the `n`-th power is local. -/
theorem powSieve_local (n : ℕ) {X : Cᵒᵖ} (s : ToType (R.obj.obj X)) (T : Sieve X.unop)
    (hT : T ∈ J X.unop)
    (h : ∀ ⦃W : C⦄ (f : W ⟶ X.unop), T f → powSieve I n ((R.obj.map f.op).hom s) ∈ J W) :
    powSieve I n s ∈ J X.unop :=
  J.transitive hT (powSieve I n s) (fun {W} {f} hf => by
    have h' := h f hf
    rwa [powSieve_map] at h')

/-- **The `n`-th power of a sheaf of ideals.**  Its sections over an object are the sections of
the structure sheaf which, locally on a covering sieve, lie in the `n`-th power of the ideal of
sections. -/
def idealSheafPow (n : ℕ) : (unit R).Submodule where
  obj X :=
    { carrier := {x | powSieve I n x ∈ J X.unop}
      add_mem' := fun {_ _} hx hy => powSieve_add_mem I n hx hy
      zero_mem' := powSieve_zero_mem I n X
      smul_mem' := fun r {_} hx => powSieve_mul_mem I n r hx }
  map {_ _} g {_} hx := powSieve_map_mem I n g hx
  isSheaf {_} s hs := powSieve_local I n s _ hs (fun _ _f hf => hf)

/-- A section lies in the `n`-th power of a sheaf of ideals exactly when its membership sieve for
the `n`-th power is covering. -/
theorem mem_idealSheafPow_iff (n : ℕ) {X : Cᵒᵖ} (x : ToType (R.obj.obj X)) :
    x ∈ idealAt (idealSheafPow I n) X ↔ powSieve I n x ∈ J X.unop :=
  Iff.rfl

/-- A section lying in the `n`-th power of the ideal of sections lies in the `n`-th power of the
sheaf of ideals. -/
theorem mem_idealSheafPow_of_mem_pow (n : ℕ) {X : Cᵒᵖ} {x : ToType (R.obj.obj X)}
    (hx : x ∈ idealAt I X ^ n) : x ∈ idealAt (idealSheafPow I n) X :=
  J.superset_covering (fun _ f _ => map_mem_idealAt_pow f.op n hx) (J.top_mem X.unop)

/-- **The first power of a sheaf of ideals is the sheaf of ideals itself.** -/
theorem idealSheafPow_one : idealSheafPow I 1 = I := by
  refine idealSheaf_ext (fun X => le_antisymm (fun x hx => ?_) (fun x hx => ?_))
  · refine mem_idealAt_of_sieve I x _ hx (fun W f hf => ?_)
    rwa [← Submodule.pow_one (idealAt I (op W))]
  · refine mem_idealSheafPow_of_mem_pow I 1 ?_
    rwa [Submodule.pow_one]

end Powers

/-! ### The family of powers indexed by the integers -/

section ZPow

variable (I : (unit R).Submodule)

/-- The powers of a sheaf of ideals, indexed by the integers: the `n`-th power in degree
`n ≥ 0`, and the zero sheaf of ideals in negative degrees. -/
def idealSheafZPow (n : ℤ) : (unit R).Submodule :=
  if 0 ≤ n then idealSheafPow I n.toNat else zeroIdealSheaf

/-- In a nonnegative degree `n` the integer-indexed family of powers is the power of exponent
`n.toNat`. -/
theorem idealSheafZPow_of_nonneg {n : ℤ} (hn : 0 ≤ n) :
    idealSheafZPow I n = idealSheafPow I n.toNat :=
  ite_eq_left_of_eq_true _ _ (eq_true hn)

/-- **In negative degrees the integer-indexed family of powers is the zero sheaf of ideals.** -/
theorem idealSheafZPow_of_neg {n : ℤ} (hn : n < 0) : idealSheafZPow I n = zeroIdealSheaf :=
  ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hn))

/-- At a natural number `n` the integer-indexed family of powers is the `n`-th power. -/
theorem idealSheafZPow_natCast (n : ℕ) : idealSheafZPow I (n : ℤ) = idealSheafPow I n := by
  rw [idealSheafZPow_of_nonneg I (Int.natCast_nonneg n), Int.toNat_natCast]

/-- In degree one the integer-indexed family of powers is the sheaf of ideals itself. -/
theorem idealSheafZPow_one : idealSheafZPow I 1 = I := by
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, idealSheafZPow_natCast, idealSheafPow_one]

end ZPow

end SheafOfModules

end
