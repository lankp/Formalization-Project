/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/HomogeneousLocalization/DegreeZero/Construction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.GradedMulAction
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Degree-zero localization of graded rings and modules

Let `S` be an `ℕ`-graded `R`-algebra, `M` a `ℤ`-graded `S`-module and `f ∈ S`. The part `S_(f)` of
degree `0` of `S_f` is `HomogeneousLocalization.Away 𝒜 f`, abbreviated `SLoc`. The module `M_f`,
abbreviated `MLocAll`, is a module over it.
-/

@[expose] public section

open DirectSum

/-- The action of `ℕ` on `ℤ` by addition. -/
local instance instVAddNatInt : VAdd ℕ ℤ where
  vadd n z := (n : ℤ) + z

/-- The action of `ℕ` on `ℤ` is addition. -/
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

/-- The degree-zero localization `S_(f)`: for a graded ring `S` and a homogeneous element `f` of
degree `d ≥ 1`, the degree-`0` part of the localization `S_f = S[1/f]`, which is Mathlib's
`HomogeneousLocalization.Away 𝒜 f`. -/
@[ega "II 2.2.1",
  ega "II 2.2.7" "S_(f), special case",
  ega "II 8.2.1" "special case",
  sga "6 VI 2.3.2" "special case"]
abbrev SLoc : Type _ :=
  HomogeneousLocalization.Away 𝒜 f

/-- The scalar tower `R → 𝒜 0 → S`.  The `𝒜 0`-action on `S` is `x • s = ↑x * s` (the subring
action), and `r • x` in `𝒜 0` has carrier `algebraMap R S r * ↑x`, so associativity is just
`mul_assoc`/`smul_mul_assoc`. -/
instance instTowerRA0S : IsScalarTower R (𝒜 0) S := by
  refine ⟨fun r x s ↦ ?_⟩
  have e1 : (r • x) • s = ((r • x : 𝒜 0) : S) * s := smul_eq_mul _ _
  have e2 : x • s = (x : S) * s := smul_eq_mul _ _
  rw [e1, e2]
  have e3 : ((r • x : 𝒜 0) : S) = r • (x : S) := rfl
  rw [e3, smul_mul_assoc]

/-- The localized module `M_f = M[1/f]` (localization of `M` at the powers of `f`); Mathlib makes it
a module over `Localization (powers f) = S_f`. -/
@[ega "0 1.2.3", ega "I 1.3.1"]
abbrev MLocAll : Type _ :=
  LocalizedModule (Submonoid.powers f) M

/-- The module `M_f` over `S_(f)`, by restriction of scalars along `S_(f) → S_f`. -/
noncomputable instance instModuleSLocMLocAll : Module (SLoc 𝒜 f) (MLocAll f (M := M)) :=
  Module.compHom (LocalizedModule (Submonoid.powers f) M)
    (algebraMap (HomogeneousLocalization.Away 𝒜 f) (Localization (Submonoid.powers f)))

end GradedSetup
