/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/HomogeneousLocalization/DegreeZero/Construction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

import Mathlib.Tactic.Push
import Mathlib.Tactic.LinearCombination

public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.Algebra.Module.LocalizedModule.Basic
import Preliminaries.Tags.EgaSgaAttribute

@[expose] public section

/-!
# Degree-zero localization of a graded ring and of a graded module

Let `R` be a commutative ring, let `S = ⨁_{d ≥ 0} S_d` be a graded `R`-algebra (a graded ring
together with a structure map `R → S_0`, so that each `S_d` is an `R`-module), and fix a
homogeneous element `f ∈ S_+` of degree `d ≥ 1`.  Then `S_(f)` denotes the degree-`0` part of
the localization `S_f = S[1/f]`, and for a graded `S`-module `M = ⨁_{n ∈ ℤ} M_n` the object
`M_(f)` denotes the degree-`0` part of `M_f = M ⊗_S S_f`, i.e. the set of fractions `x / f^n`
with `x ∈ M` homogeneous of degree `n * d`.

## Main statements

* `homogeneousLocalization_away_finiteType`: if `S` is of finite type over `R`, then so is `S_(f)`.
* `moduleLocalization_away_finite`: if moreover `M` is a finite graded `S`-module, then `M_(f)` is
  a finite `S_(f)`-module.

## Conventions

* "Ring" means commutative ring with `1`; "of finite type over `R`" means finitely generated as an
  `R`-algebra (`Algebra.FiniteType R _`), and a "finite `S`-module" means finitely generated as an
  `S`-module (`Module.Finite S _`).
* The graded ring `S` is graded by `ℕ` (degrees `≥ 0`) while a graded module `M` is graded by `ℤ`
  (all integers).  This matches the index convention of `HomogeneousLocalization` in Mathlib.
* The hypothesis that `f ∈ S_+` is homogeneous guarantees `deg f = d ≥ 1`.

## Formalization notes

The grading of the `R`-algebra `S` is a family `𝒜 : ℕ → Submodule R S` carrying a `GradedAlgebra 𝒜`
instance, which packages `S = ⨁_d 𝒜 d`, `1 ∈ 𝒜 0` and `𝒜 i * 𝒜 j ⊆ 𝒜 (i + j)`.  Because each `𝒜 i`
is an `R`-submodule and `1 ∈ 𝒜 0`, the structure map `r ↦ algebraMap R S r` automatically lands in
`𝒜 0 = S_0`.

A graded `S`-module `M = ⨁_{n ∈ ℤ} M_n` is a family `ℳ : ℤ → Submodule R M` together with
`DirectSum.Decomposition ℳ` (expressing `M = ⨁_n ℳ n`) and `SetLike.GradedSMul 𝒜 ℳ` (the
compatibility `𝒜 i · ℳ j ⊆ ℳ (i +ᵥ j)`); this is the setup used by Mathlib's
`HomogeneousSubmodule 𝒜 ℳ`.  Since `𝒜` is indexed by `ℕ` and `ℳ` by `ℤ`, `SetLike.GradedSMul`
requires a `VAdd ℕ ℤ`, which Mathlib does not provide; we supply the canonical one,
`n +ᵥ z = (n : ℤ) + z`, as a `local instance`, so that the compatibility reads
`S_i · M_j ⊆ M_{i + j}`.

`S_(f)` is `HomogeneousLocalization.Away 𝒜 f`, which carries a canonical
`Algebra (𝒜 0) (Away 𝒜 f)` structure (`g ↦ g/1`); composing the structure map `R → 𝒜 0` with it
gives the `R`-algebra structure on `S_(f)`.  `M_f` is `LocalizedModule (Submonoid.powers f) M`,
which Mathlib equips with a module structure over `Localization (powers f) = S_f`; since `S_(f)` is
a subring of `S_f`, restriction of scalars makes `M_f` a module over `S_(f)`.

`M_(f)` is realized as `MLoc`, the `S_(f)`-submodule of `M_f` *spanned* by the degree-`0` fractions
`x / f^n` with `x ∈ ℳ (n • d)`.  Taking the span makes `MLoc` a well-formed `S_(f)`-submodule for
any choice of `f` and `d`, with no closure proof needed in the definition.  When `f` really is
homogeneous of degree `d ≥ 1` the span is faithful: the set of such fractions is then already an
`S_(f)`-submodule — closed under addition via common denominators,
`x/f^n + y/f^m = (x f^m + y f^n)/f^{n+m}`, with the degrees adding up precisely because
`deg f = d`, and closed under multiplication by the degree-`0` ring `S_(f)` — so its span equals
itself.  That faithfulness, which holds only under `f ∈ 𝒜 d` and `1 ≤ d`, is recorded as
`mem_MLoc_iff`.
-/

@[expose] public section

open DirectSum

/-- The `VAdd ℕ ℤ` used to express the grading compatibility
`S_i · M_j ⊆ M_{i + j}`: `n +ᵥ z = (n : ℤ) + z`.  We make this a `local instance`
(Mathlib does not provide a `VAdd ℕ ℤ`), so it is in scope only within this file
and does not pollute the global instance database. -/
local instance instVAddNatInt : VAdd ℕ ℤ where
  vadd n z := (n : ℤ) + z

@[simp]
theorem vadd_nat_int (n : ℕ) (z : ℤ) : n +ᵥ z = (n : ℤ) + z :=
  rfl

section GradedSetup

variable {R S M : Type*}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
-- The grading family of the graded `R`-algebra `S`.
variable (𝒜 : ℕ → Submodule R S) [GradedAlgebra 𝒜]
-- The grading family of the graded `S`-module `M`: `DirectSum.Decomposition ℳ`
-- gives `M = ⨁_n ℳ n`, and `SetLike.GradedSMul 𝒜 ℳ` gives
-- `𝒜 i · ℳ j ⊆ ℳ (i +ᵥ j) = ℳ ((i : ℤ) + j)`.
variable (ℳ : ℤ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
-- A homogeneous element `f ∈ S_d` of degree `d = deg f ≥ 1`.
variable (f : S) (d : ℕ)

/-- The degree-zero localization `S_(f)`: for a graded ring `S` and a homogeneous
element `f` of degree `d ≥ 1`, the degree-`0` part of the localization
`S_f = S[1/f]`, which is Mathlib's `HomogeneousLocalization.Away 𝒜 f`. -/
@[ega "II 2.2.1",
  ega "II 2.2.7" "S_(f), special case",
  ega "II 8.2.1" "special case",
  sga "6 VI 2.3.2" "special case"]
abbrev SLoc : Type _ :=
  HomogeneousLocalization.Away 𝒜 f

-- The `R`-algebra structure on `S_(f)` is `HomogeneousLocalization.instAlgebra`, in
-- `library/Preliminaries/CommutativeAlgebra/HomogeneousLocalization/BaseAlgebra.lean`: the
-- composite of the
-- structure map `R → 𝒜 0` with the canonical algebra map `𝒜 0 → S_(f)`, `g ↦ g/1`, which is the
-- unique `R`-algebra structure on `S_(f)` compatible with the canonical `𝒜 0`-algebra structure
-- (`HomogeneousLocalization.algebraMap_eq_fromZeroRingHom_comp`). It is stated there for an
-- arbitrary submonoid rather than only the powers of `f`, and its scalar action is Mathlib's
-- `HomogeneousLocalization.instSMul` definitionally, which a `RingHom.toAlgebra` here was not.

/-- The scalar tower `R → 𝒜 0 → S`.  The `𝒜 0`-action on `S` is `x • s = ↑x * s`
(the subring action), and `r • x` in `𝒜 0` has carrier `algebraMap R S r * ↑x`,
so associativity is just `mul_assoc`/`smul_mul_assoc`. -/
instance instTowerRA0S : IsScalarTower R (𝒜 0) S := by
  refine ⟨fun r x s => ?_⟩
  have e1 : (r • x) • s = ((r • x : 𝒜 0) : S) * s := smul_eq_mul _ _
  have e2 : x • s = (x : S) * s := smul_eq_mul _ _
  rw [e1, e2]
  have e3 : ((r • x : 𝒜 0) : S) = r • (x : S) := rfl
  rw [e3, smul_mul_assoc]

/-- The localized module `M_f = M[1/f]` (localization of `M` at the powers of
`f`); Mathlib makes it a module over `Localization (powers f) = S_f`. -/
@[ega "0 1.2.3", ega "I 1.3.1"]
abbrev MLocAll : Type _ :=
  LocalizedModule (Submonoid.powers f) M

/-- `M_f` is a module over `S_(f)`, by restriction of scalars along the
canonical ring homomorphism `S_(f) → S_f` (`HomogeneousLocalization.Away 𝒜 f` is
a subring of `Localization (powers f)`).  This uses Mathlib's existing module
instance `Module (Localization (powers f)) (LocalizedModule (powers f) M)`. -/
noncomputable instance instModuleSLocMLocAll : Module (SLoc 𝒜 f) (MLocAll f (M := M)) :=
  Module.compHom (LocalizedModule (Submonoid.powers f) M)
    (algebraMap (HomogeneousLocalization.Away 𝒜 f) (Localization (Submonoid.powers f)))

end GradedSetup
