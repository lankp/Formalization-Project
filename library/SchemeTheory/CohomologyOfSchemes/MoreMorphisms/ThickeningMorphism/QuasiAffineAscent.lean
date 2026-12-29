/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/ThickeningMorphism/QuasiAffineAscent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.ThickeningMorphism.Affine
public import SchemeTheory.MoreOnMorphisms.ThickeningAffineFiniteType
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import Mathlib.AlgebraicGeometry.Noetherian
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The ascent of quasi-affineness along a thickening

Let `k : Y ⟶ Y'` be a thickening — a closed immersion that is surjective on points — with `Y`
quasi-affine. Quasi-affineness of `Y'` is a statement about the *global functions* of `Y'`: by
`AlgebraicGeometry.Scheme.IsQuasiAffine.of_forall_exists_mem_basicOpen` it is enough that every
point lie in an affine nonvanishing locus of one. The affine opens of `Y` and `Y'` correspond
(`DCAG.Thickenings.isAffineOpen_iff_isAffineOpen_preimage`, [Stacks Project, Tag 06AD] read over
an open), so what has to be produced is, for an affine basic open `Y_r` of `Y`, a global function
on `Y'` whose nonvanishing locus pulls back to `Y_r` — the property
`DCAG.Thickenings.AffineBasicOpenLifts` of
`library/SchemeTheory/MoreOnMorphisms/ThickeningMorphism/Affine.lean`.

This file proves that property for a **first-order** thickening, with no Noetherian hypothesis,
and draws the consequences: along the filtration by the powers of the ideal sheaf it gives the
property for a thickening of finite order, hence the ascent of quasi-affineness along one; and
over a Noetherian scheme every thickening is of finite order, which closes
[Stacks Project, Tag 0B7K].

## The proof of the first-order case

It is the Čech argument of the source's proof of [Stacks Project, Tag 09MS] at `L = 𝒪`, carried
out by hand, with no cohomology group formed anywhere. A quasi-affine scheme has a finite cover by
affine basic opens of global functions whose pairwise intersections are again affine
(`DCAG.Thickenings.exists_finite_affine_basicOpen_cover` — the intersection of two basic opens
is the basic open of the product). Over each member `U i` of the matching cover of `Y'` the
function `r` lifts to `b i`, because the map on sections of a closed immersion over an affine open
is surjective, and over the open matching `Y_r` it lifts to `c`. The difference `b i - c` lies in
the kernel over the nonvanishing locus of `b i`, which is that open; a power of `b i` times it is
therefore the restriction of a section of `𝒪_{Y'}` over `U i`
(`AlgebraicGeometry.exists_eq_pow_mul_of_isAffineOpen`), and a further power of `b i` puts that
section into the kernel, by the same localization statement read on the closed subscheme. Finitely
many members make the exponent `M` uniform. The two descriptions of the cocycle `b i - b j` over
an overlap then force a power of `b i` to annihilate `b i ^ M (b i - b j) - (G i - G j)`
(`DCAG.Thickenings.exists_pow_mul_sub_eq_zero`), uniformly in the pair; and with `K` that
exponent and `N = K + M + 1`, the corrected sections `b i ^ N - N b i ^ K G i` agree on the
overlaps (`DCAG.Thickenings.corrected_lift_eq`). They glue to a global function on `Y'` whose
image downstairs is `r ^ N`, and `Y_{r ^ N} = Y_r`.

Square-zeroness of the kernel enters exactly twice, through
`DCAG.Thickenings.mul_eq_zero_of_isFirstOrderThickening`: multiplication by the two local lifts
agrees on the kernel (`DCAG.Thickenings.pow_mul_left_eq_of_sub_mem`), and the `N`th power obeys
the derivation rule `DCAG.Thickenings.pow_sub_pow_of_sub_mem`. This is why no analogue of
[Stacks Project, Tag 01XR] in degree one, and so none of [Stacks Project, Tag 09MR], is needed:
the cohomology class obstructing the lift of `r` is never formed, only the Čech cocycle
representing it, and the cocycle is handled by the two localization statements above.

## Main results

* `DCAG.Thickenings.isFiniteOrderThickening_of_isThickening`: a thickening of a quasi-compact
  locally Noetherian scheme is of finite order.

## Where the general case of part (9) of [Stacks Project, Tag 09ZV] is proved

Part (9) is stated for arbitrary thickenings, and a thickening need not be of finite order: the
kernel ideal sheaf of a surjective closed immersion consists of nilpotents, but with no bound on
their order when the ambient scheme is not locally Noetherian. The results in *this* file
therefore give part (9) only over a locally Noetherian ambient scheme, and the filtration argument
cannot do better: if an ideal sheaf `𝒥 ⊆ ℐ` and the quotient `ℐ / 𝒥` are both nilpotent then so
is `ℐ`, so no finite chain of first-order steps joins `Y` to `Y'`.

The general case is the limit argument of [Stacks Project, Tag 09MW] — write `Y'` as a limit of
schemes of finite type over `ℤ` with affine transition morphisms, where the ideal sheaf *is* of
finite order, and descend — and it is carried out in
`StacksFrontier/AlgebraicGeometry/MoreMorphisms/ThickeningMorphism/QuasiAffineLimit.lean`, using the
finite-order results below at the stages. That file holds the unconditional statements:
`DCAG.Thickenings.isQuasiAffine_of_isThickening`,
`DCAG.Thickenings.isQuasiAffine_iff_of_isThickening` ([Stacks Project, Tag 0B7L]) and
`DCAG.Thickenings.isQuasiAffineHom_left_iff_right` (part (9)).

## References

* [Stacks Project, Tag 09ZV](https://stacks.math.columbia.edu/tag/09ZV)
* [Stacks Project, Tag 0B7K](https://stacks.math.columbia.edu/tag/0B7K)
* [Stacks Project, Tag 0B7L](https://stacks.math.columbia.edu/tag/0B7L)
* [Stacks Project, Tag 09MS](https://stacks.math.columbia.edu/tag/09MS)
* [Stacks Project, Tag 09MW](https://stacks.math.columbia.edu/tag/09MW)
* [Stacks Project, Tag 06AD](https://stacks.math.columbia.edu/tag/06AD)
* [Stacks Project, Tag 01XR](https://stacks.math.columbia.edu/tag/01XR)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace DCAG.Thickenings

universe u

/-! ### Square-zero ideals -/

/-- Multiplication by two elements congruent modulo a square-zero ideal agrees on that ideal. -/
theorem mul_left_eq_of_sub_mem {R : Type*} [CommRing R] {I : Ideal R}
    (hI : ∀ x ∈ I, ∀ y ∈ I, x * y = 0) {a b x : R} (hab : a - b ∈ I) (hx : x ∈ I) :
    a * x = b * x :=
  sub_eq_zero.mp ((sub_mul a b x).symm.trans (hI _ hab _ hx))

/-- Powers of two elements congruent modulo a square-zero ideal agree on that ideal. -/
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

/-- The derivation rule for a power modulo a square-zero ideal: if `a - b` lies in a square-zero
ideal then `aⁿ⁺¹ - bⁿ⁺¹ = (n + 1) aⁿ (a - b)`. -/
theorem pow_sub_pow_of_sub_mem {R : Type*} [CommRing R] {I : Ideal R}
    (hI : ∀ x ∈ I, ∀ y ∈ I, x * y = 0) {a b : R} (hab : a - b ∈ I) :
    ∀ n : ℕ, a ^ (n + 1) - b ^ (n + 1) = ((n : R) + 1) * a ^ n * (a - b) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    linear_combination (norm := (push_cast; ring))
      a * ih - pow_mul_left_eq_of_sub_mem hI hab (n + 1) hab

/-! ### The kernel of a first-order thickening over an affine open -/

/-- **The kernel ideal of a first-order thickening is square-zero over every affine open.** -/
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

/-- The kernel of the map on sections over an affine open, as an ideal that
`DCAG.Thickenings.mul_eq_zero_of_isFirstOrderThickening` makes square-zero. -/
theorem forall_mul_eq_zero_of_isFirstOrderThickening {Y Y' : Scheme.{u}} {k : Y ⟶ Y'}
    (hk : IsFirstOrderThickening k) {U : Y'.Opens} (hU : IsAffineOpen U) :
    ∀ x ∈ RingHom.ker (k.app U).hom, ∀ y ∈ RingHom.ker (k.app U).hom, x * y = 0 :=
  fun _ hx _ hy => mul_eq_zero_of_isFirstOrderThickening hk hU
    (RingHom.mem_ker.mp hx) (RingHom.mem_ker.mp hy)

/-! ### Naturality of the map on sections -/

/-- The map on sections of a morphism commutes with restriction to a smaller open. -/
theorem app_restrict {Y Y' : Scheme.{u}} (k : Y ⟶ Y') {U V : Y'.Opens} (h : V ≤ U)
    (h' : k ⁻¹ᵁ V ≤ k ⁻¹ᵁ U) (s : Γ(Y', U)) :
    (k.app V) (s |_ V) = (k.app U s) |_ (k ⁻¹ᵁ V) := by
  simp [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict]

/-! ### Restriction of sections is a ring homomorphism

The restriction notation `|_` hides the map of the presheaf behind a definition, so the generic
`map_mul`, `map_sub` and `map_pow` do not rewrite through it; these are the four instances needed
below. -/

/-- Restriction of sections respects subtraction. -/
theorem restrict_sub {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) (x y : Γ(X, U)) :
    (x - y) |_ V = x |_ V - y |_ V :=
  map_sub (X.presheaf.map (homOfLE h).op).hom x y

/-- Restriction of sections respects multiplication. -/
theorem restrict_mul {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) (x y : Γ(X, U)) :
    (x * y) |_ V = x |_ V * y |_ V :=
  map_mul (X.presheaf.map (homOfLE h).op).hom x y

/-- Restriction of sections respects powers. -/
theorem restrict_pow {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) (x : Γ(X, U)) (n : ℕ) :
    (x ^ n) |_ V = (x |_ V) ^ n :=
  map_pow (X.presheaf.map (homOfLE h).op).hom x n

/-- Restriction of sections respects the natural numbers. -/
theorem restrict_natCast {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) (n : ℕ) :
    ((n : Γ(X, U))) |_ V = (n : Γ(X, V)) :=
  map_natCast (X.presheaf.map (homOfLE h).op).hom n

/-- Restriction of sections respects zero. -/
theorem restrict_zero {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) :
    ((0 : Γ(X, U))) |_ V = 0 :=
  map_zero (X.presheaf.map (homOfLE h).op).hom

/-- The nonvanishing locus of a restricted section, in the restriction notation. -/
theorem basicOpen_restrict_eq {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) (f : Γ(X, U)) :
    X.basicOpen (f |_ V) = V ⊓ X.basicOpen f :=
  Scheme.basicOpen_res X f (homOfLE h).op

/-- Raising the exponent of an annihilating power. -/
theorem pow_mul_eq_zero_of_le {R : Type*} [CommRing R] {a z : R} {p K : ℕ} (h : p ≤ K)
    (hz : a ^ p * z = 0) : a ^ K * z = 0 := by
  rw [← Nat.sub_add_cancel h, pow_add, mul_assoc, hz, mul_zero]

/-! ### Variants of the two localization statements over an affine open -/

/-- `AlgebraicGeometry.exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact` with the
nonvanishing locus presented by an equation, so that no open has to be rewritten inside a type. -/
theorem exists_pow_mul_eq_zero_of_res_eq_zero {X : Scheme.{u}} {U V : X.Opens}
    (hU : IsCompact U.1) (x f : Γ(X, U)) (hVU : V ≤ U) (hV : V = X.basicOpen f)
    (H : x |_ V = 0) : ∃ n : ℕ, f ^ n * x = 0 := by
  subst hV
  exact exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact X hU x f H

/-- `AlgebraicGeometry.exists_eq_pow_mul_of_isAffineOpen` with the nonvanishing locus presented by
an equation, so that no open has to be rewritten inside a type. -/
theorem exists_eq_pow_mul_of_isAffineOpen' {X : Scheme.{u}} {U V : X.Opens}
    (hU : IsAffineOpen U) (f : Γ(X, U)) (hVU : V ≤ U) (hV : V = X.basicOpen f) (x : Γ(X, V)) :
    ∃ (n : ℕ) (y : Γ(X, U)), y |_ V = (f |_ V) ^ n * x := by
  subst hV
  exact exists_eq_pow_mul_of_isAffineOpen X U hU f x

/-! ### The two steps of the cocycle computation -/

variable {Y Y' : Scheme.{u}} {k : Y ⟶ Y'}

/-- **A power of a local lift kills the cocycle.** Over an affine open `P` of the ambient scheme,
let `x` and `y` be two sections agreeing modulo the kernel, let `gx` and `gy` be sections of the
kernel, and let `z` be a section over the nonvanishing locus `P_x` with `x - z` and `y - z` in the
kernel there. If `gx` and `gy` are, over `P_x`, the `m`th powers of `x` and `y` times `x - z` and
`y - z`, then some power of `x` annihilates `xᵐ(x - y) - (gx - gy)`.

This is the Čech computation of the proof of [Stacks Project, Tag 09MS] in the square-zero case,
carried out on one member of the cover: the two local lifts differ by a section of the kernel,
which is a module over the structure sheaf of the closed subscheme because the kernel is
square-zero, so multiplication by `x` and by `y` agree on it. -/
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

/-! ### The finite-order case, and the ascent of quasi-affineness -/

/-- **A thickening of a quasi-compact locally Noetherian scheme is of finite order.** The kernel
ideal sheaf of a thickening has full support, hence lies in the nilradical, and on a locally
Noetherian scheme it is finitely generated over each affine open, so a power of it vanishes over
each; quasi-compactness makes the exponent uniform.

This is `DCAG.Thickenings.isFiniteOrderThickening_of_isThickening_of_isNoetherianRing` with the
affineness of the ambient scheme relaxed to quasi-compactness, which is all its proof uses. -/
theorem isFiniteOrderThickening_of_isThickening {X X' : Scheme.{u}} {i : X ⟶ X'}
    (hi : IsThickening i) [CompactSpace X'] [IsLocallyNoetherian X'] :
    IsFiniteOrderThickening i := by
  have hfg : ∀ U : X'.affineOpens, (i.ker.ideal U).FG := by
    intro U
    have _ : IsNoetherianRing Γ(X', U.1) := IsLocallyNoetherian.component_noetherian U
    exact IsNoetherian.noetherian _
  exact ⟨hi.1, exists_pow_eq_bot_of_fg_of_support_eq_top hfg hi.support_ker_eq_top⟩

end DCAG.Thickenings

end
