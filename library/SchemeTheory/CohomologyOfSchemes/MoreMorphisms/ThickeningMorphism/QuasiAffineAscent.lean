/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/ThickeningMorphism/QuasiAffineAscent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.Pushout.Affine
public import SchemeTheory.MoreOnMorphisms.Pushout.SchemePushout
public import SchemeTheory.MoreOnMorphisms.ThickeningAffineFiniteType
public import SchemeTheory.MoreOnMorphisms.ThickeningMorphism.Affine
public import SchemeTheory.MoreOnMorphisms.ThickeningMorphism.Filtration
public import SchemeTheory.MorphismsOfSchemes.Affine.QuasiAffine
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral

/-!
# Functions on first-order thickenings

Let `k : Y ⟶ Y'` be a first-order thickening of schemes.  Its kernel is an ideal of square zero on
affine opens.  This gives rules for powers of functions that agree on `Y`, and for lifting functions
from a basic open.  A thickening of a quasi-compact locally Noetherian scheme is of finite order.

## Main results

* `pow_sub_pow_of_sub_mem`: `aⁿ⁺¹ - bⁿ⁺¹ = (n + 1) aⁿ (a - b)` modulo an ideal of square zero.
* `exists_pow_mul_sub_eq_zero`: the comparison of two lifts.
* `isFiniteOrderThickening_of_isThickening`: thickenings of Noetherian schemes.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 06AD
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace DCAG.Thickenings

universe u

/-! ### Square-zero ideals -/

/-- If `a - b` and `x` lie in an ideal of square zero, then `a x = b x`. -/
theorem mul_left_eq_of_sub_mem {R : Type*} [CommRing R] {I : Ideal R}
    (hI : ∀ x ∈ I, ∀ y ∈ I, x * y = 0) {a b x : R} (hab : a - b ∈ I) (hx : x ∈ I) :
    a * x = b * x :=
  sub_eq_zero.mp ((sub_mul a b x).symm.trans (hI _ hab _ hx))

/-- If `a - b` and `x` lie in an ideal of square zero, then `aⁿ x = bⁿ x`. -/
theorem pow_mul_left_eq_of_sub_mem {R : Type*} [CommRing R] {I : Ideal R}
    (hI : ∀ x ∈ I, ∀ y ∈ I, x * y = 0) {a b : R} (hab : a - b ∈ I) :
    ∀ (n : ℕ) {x : R}, x ∈ I → a ^ n * x = b ^ n * x := by
  intro n
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    rw [pow_succ, pow_succ, mul_assoc, mul_assoc, mul_left_eq_of_sub_mem hI hab hx]
    exact ih (I.mul_mem_left b hx)

/-- If `a - b` lies in an ideal of square zero, then `aⁿ⁺¹ - bⁿ⁺¹ = (n + 1) aⁿ (a - b)`. -/
theorem pow_sub_pow_of_sub_mem {R : Type*} [CommRing R] {I : Ideal R}
    (hI : ∀ x ∈ I, ∀ y ∈ I, x * y = 0) {a b : R} (hab : a - b ∈ I) :
    ∀ n : ℕ, a ^ (n + 1) - b ^ (n + 1) = ((n : R) + 1) * a ^ n * (a - b) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    linear_combination (norm := (push_cast; ring))
      a * ih - pow_mul_left_eq_of_sub_mem hI hab (n + 1) hab

/-! ### The kernel of a first-order thickening -/

/-- Two functions on an affine open that are zero on a first-order thickening have product zero. -/
theorem mul_eq_zero_of_isFirstOrderThickening {Y Y' : Scheme.{u}} {k : Y ⟶ Y'}
    (hk : IsFirstOrderThickening k) {U : Y'.Opens} (hU : IsAffineOpen U) {x y : Γ(Y', U)}
    (hx : (k.app U) x = 0) (hy : (k.app U) y = 0) : x * y = 0 := by
  have : IsClosedImmersion k := hk.1
  have hker : k.ker.ideal ⟨U, hU⟩ = RingHom.ker (k.app U).hom := Scheme.Hom.ker_apply k ⟨U, hU⟩
  have hx' : x ∈ k.ker.ideal ⟨U, hU⟩ := hker ▸ RingHom.mem_ker.mpr hx
  have hy' : y ∈ k.ker.ideal ⟨U, hU⟩ := hker ▸ RingHom.mem_ker.mpr hy
  have hsq : k.ker * k.ker = ⊥ := by rw [← sq]; exact hk.2
  have h2 : x * y ∈ (k.ker * k.ker).ideal ⟨U, hU⟩ := Ideal.mul_mem_mul hx' hy'
  rw [hsq] at h2
  simpa using h2

/-- On an affine open the kernel of a first-order thickening has square zero. -/
theorem forall_mul_eq_zero_of_isFirstOrderThickening {Y Y' : Scheme.{u}} {k : Y ⟶ Y'}
    (hk : IsFirstOrderThickening k) {U : Y'.Opens} (hU : IsAffineOpen U) :
    ∀ x ∈ RingHom.ker (k.app U).hom, ∀ y ∈ RingHom.ker (k.app U).hom, x * y = 0 :=
  fun _ hx _ hy ↦ mul_eq_zero_of_isFirstOrderThickening hk hU
    (RingHom.mem_ker.mp hx) (RingHom.mem_ker.mp hy)

/-! ### Morphisms and restriction of functions -/

/-- The inverse image of functions is compatible with restriction. -/
theorem app_restrict {Y Y' : Scheme.{u}} (k : Y ⟶ Y') {U V : Y'.Opens} (h : V ≤ U)
    (h' : k ⁻¹ᵁ V ≤ k ⁻¹ᵁ U) (s : Γ(Y', U)) :
    (k.app V) (s |_ V) = (k.app U s) |_ (k ⁻¹ᵁ V) := by
  simp [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict]

/-! ### Restriction of functions -/

/-- The restriction of functions is compatible with differences. -/
theorem restrict_sub {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) (x y : Γ(X, U)) :
    (x - y) |_ V = x |_ V - y |_ V :=
  map_sub (X.presheaf.map (homOfLE h).op).hom x y

/-- The restriction of functions is compatible with products. -/
theorem restrict_mul {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) (x y : Γ(X, U)) :
    (x * y) |_ V = x |_ V * y |_ V :=
  map_mul (X.presheaf.map (homOfLE h).op).hom x y

/-- The restriction of functions is compatible with powers. -/
theorem restrict_pow {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) (x : Γ(X, U)) (n : ℕ) :
    (x ^ n) |_ V = (x |_ V) ^ n :=
  map_pow (X.presheaf.map (homOfLE h).op).hom x n

/-- The restriction of functions is compatible with natural numbers. -/
theorem restrict_natCast {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) (n : ℕ) :
    ((n : Γ(X, U))) |_ V = (n : Γ(X, V)) :=
  map_natCast (X.presheaf.map (homOfLE h).op).hom n

/-- The restriction of zero is zero. -/
theorem restrict_zero {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) :
    ((0 : Γ(X, U))) |_ V = 0 :=
  map_zero (X.presheaf.map (homOfLE h).op).hom

/-- The basic open of the restriction of `f` to `V` is the intersection of `V` with the basic open
of `f`. -/
theorem basicOpen_restrict_eq {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) (f : Γ(X, U)) :
    X.basicOpen (f |_ V) = V ⊓ X.basicOpen f :=
  Scheme.basicOpen_res X f (homOfLE h).op

/-- If `aᵖ z = 0` and `p ≤ K`, then `aᴷ z = 0`. -/
theorem pow_mul_eq_zero_of_le {R : Type*} [CommRing R] {a z : R} {p K : ℕ} (h : p ≤ K)
    (hz : a ^ p * z = 0) : a ^ K * z = 0 := by
  rw [← Nat.sub_add_cancel h, pow_add, mul_assoc, hz, mul_zero]

/-! ### Functions on a basic open -/

/-- On a compact open, a function that is zero on the basic open of `f` is killed by a power of `f`.
-/
theorem exists_pow_mul_eq_zero_of_res_eq_zero {X : Scheme.{u}} {U V : X.Opens}
    (hU : IsCompact U.1) (x f : Γ(X, U)) (hVU : V ≤ U) (hV : V = X.basicOpen f)
    (H : x |_ V = 0) : ∃ n : ℕ, f ^ n * x = 0 := by
  subst hV
  exact exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact X hU x f H

/-- On an affine open, a function on the basic open of `f` becomes the restriction of a function
after multiplication with a power of `f`. -/
theorem exists_eq_pow_mul_of_isAffineOpen' {X : Scheme.{u}} {U V : X.Opens}
    (hU : IsAffineOpen U) (f : Γ(X, U)) (hVU : V ≤ U) (hV : V = X.basicOpen f) (x : Γ(X, V)) :
    ∃ (n : ℕ) (y : Γ(X, U)), y |_ V = (f |_ V) ^ n * x := by
  subst hV
  exact exists_eq_pow_mul_of_isAffineOpen X U hU f x

/-! ### Differences of lifts -/

variable {Y Y' : Scheme.{u}} {k : Y ⟶ Y'}

/-- Let `x` and `y` be functions on an affine open that agree on `Y`, and `gx`, `gy` functions that
are zero on `Y`.  If on the basic open of `x` they are `xᵐ (x - z)` and `yᵐ (y - z)` for a function
`z` that agrees with `x` and `y` on `Y`, then a power of `x` kills `xᵐ (x - y) - (gx - gy)`. -/
theorem exists_pow_mul_sub_eq_zero (hk : IsFirstOrderThickening k) {P Q : Y'.Opens}
    (hP : IsAffineOpen P) (hQP : Q ≤ P) (x y gx gy : Γ(Y', P)) (z : Γ(Y', Q)) (m : ℕ)
    (hQ : Q = Y'.basicOpen x)
    (hxy : (k.app P) (x - y) = 0)
    (hεy : (k.app Q) (y |_ Q - z) = 0)
    (hgx : gx |_ Q = (x |_ Q) ^ m * (x |_ Q - z))
    (hgy : gy |_ Q = (y |_ Q) ^ m * (y |_ Q - z)) :
    ∃ q : ℕ, x ^ q * (x ^ m * (x - y) - (gx - gy)) = 0 := by
  refine exists_pow_mul_eq_zero_of_res_eq_zero hP.isCompact _ x hQP hQ ?_
  have hQaff : IsAffineOpen Q := by rw [hQ]; exact hP.basicOpen x
  have hsq := forall_mul_eq_zero_of_isFirstOrderThickening hk hQaff
  have hd : x |_ Q - y |_ Q ∈ RingHom.ker (k.app Q).hom := by
    refine RingHom.mem_ker.mpr ?_
    rw [← restrict_sub hQP, app_restrict k hQP (k.preimage_mono hQP) (x - y), hxy,
      restrict_zero]
  have key : (y |_ Q) ^ m * (y |_ Q - z) = (x |_ Q) ^ m * (y |_ Q - z) :=
    (pow_mul_left_eq_of_sub_mem hsq hd m (RingHom.mem_ker.mpr hεy)).symm
  simp only [restrict_sub hQP, restrict_mul hQP, restrict_pow hQP]
  rw [hgx, hgy, key]
  ring

/-! ### Thickenings of Noetherian schemes -/

/-- A thickening `X ⟶ X'` with `X'` quasi-compact and locally Noetherian is of finite order. -/
theorem isFiniteOrderThickening_of_isThickening {X X' : Scheme.{u}} {i : X ⟶ X'}
    (hi : IsThickening i) [CompactSpace X'] [IsLocallyNoetherian X'] :
    IsFiniteOrderThickening i := by
  have hfg : ∀ U : X'.affineOpens, (i.ker.ideal U).FG := by
    intro U
    have _ : IsNoetherianRing Γ(X', U.1) := IsLocallyNoetherian.component_noetherian U
    exact IsNoetherian.noetherian _
  exact ⟨hi.1, exists_pow_eq_bot_of_fg_of_support_eq_top hfg hi.support_ker_eq_top⟩

end DCAG.Thickenings
