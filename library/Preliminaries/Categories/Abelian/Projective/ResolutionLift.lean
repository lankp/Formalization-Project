/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Abelian/Projective/ResolutionLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Lifting a projective resolution into an arbitrary resolution

Mathlib's `CategoryTheory.ProjectiveResolution.lift` and
`CategoryTheory.ProjectiveResolution.liftHomotopy` lift a morphism `f : Y ⟶ Z` to a chain map
between projective resolutions of `Y` and of `Z`, and show that the lift is unique up to
homotopy. Both are stated with *both* sides a `ProjectiveResolution`, but inspecting their proofs
shows that the projectivity of the **target** is never used: the source contributes the
projectivity of its terms, through `Projective.factorThru` and
`CategoryTheory.ShortComplex.Exact.liftFromProjective`, and the target contributes only its
exactness, through `ProjectiveResolution.exact₀` and `ProjectiveResolution.exact_succ`. Neither
`Q.projective` nor any consequence of it appears.

This file records the resulting hypothesis weakening: the target may be an arbitrary resolution,
that is, an arbitrary `ℕ`-indexed chain complex `Q` together with a quasi-isomorphism
`ε : Q ⟶ Z[0]`, with no projectivity assumed. The homotopy statements weaken the source as well,
to an arbitrary chain complex of projective objects, since they never use its augmentation. The
generalized declarations are named after the Mathlib ones with a prime; Mathlib's versions are
the special case `ε = Q.π`.

The exactness of such a target, which Mathlib derives as a method of `ProjectiveResolution`, is
re-derived here for a bare augmented complex, in the `ChainComplex` namespace.

## Main results

* `ChainComplex.exact₀_and_epi_of_quasiIso` and `ChainComplex.exact_succ_of_quasiIso`: the
  exactness of `… → Q₁ → Q₀ → Z → 0` carried by a quasi-isomorphism `ε : Q ⟶ Z[0]`.

## Implementation notes

The projectivity of the source is taken as the instance-implicit `[∀ n, Projective (P.X n)]`,
which makes Mathlib's statements literal special cases, since `ProjectiveResolution.projective` is
already an instance. No boundedness hypothesis is needed: the complexes are indexed by `ℕ`, which
is exactly the bounded-below condition that the inductive argument consumes.

Two places need care, both instances of the same phenomenon: `((ChainComplex.single₀ C).obj Z).X 0`
is equal to `Z` only by default-transparency unfolding of the `if` in
`HomologicalComplex.single`. Mathlib covers for this with
`set_option backward.isDefEq.respectTransparency false` on `liftFZero` and `liftFOne`; here the
spelling is changed instead, which removes the need for it.

* `liftFZero'` factors `(R.π ≫ (ChainComplex.single₀ C).map f).f 0` rather than the equal
  `R.π.f 0 ≫ f`, so that the codomain of the morphism being factored is spelled
  `((ChainComplex.single₀ C).obj Z).X 0`, which is how `Epi (ε.f 0)` is stated. Instance search
  runs below default transparency, so with the other spelling the `Epi` hypothesis of
  `Projective.factorThru` cannot be synthesized at all.
* For the same reason `simp` cannot apply `ProjectiveResolution.complex_d_comp_π_f_zero_assoc` to
  `R.complex.d 1 0 ≫ R.π.f 0 ≫ f`, so the side condition of `liftFOne'` is discharged by an
  explicit rewrite chain that stays at the `((ChainComplex.single₀ C).map f).f 0` spelling.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits

universe v u v₂ u₂

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {Z : C} {Q : ChainComplex C ℕ}

/-- The augmentation of a chain complex kills the image of the differential out of degree `1`:
if `ε : Q ⟶ Z[0]` then `Q.d 1 0 ≫ ε.f 0 = 0`. -/
@[reassoc (attr := simp)]
lemma d_one_zero_comp_f_zero (ε : Q ⟶ (ChainComplex.single₀ C).obj Z) :
    Q.d 1 0 ≫ ε.f 0 = 0 := by
  rw [← ε.comm 1 0, HomologicalComplex.single_obj_d, comp_zero]

/-- If `ε : Q ⟶ Z[0]` is a quasi-isomorphism then `Q₁ → Q₀ → Z` is exact and `Q₀ → Z` is an
epimorphism; that is, `Z` is the cokernel of `Q.d 1 0`. This is the degree-zero half of the
exactness of `… → Q₁ → Q₀ → Z → 0`. -/
lemma exact₀_and_epi_of_quasiIso (ε : Q ⟶ (ChainComplex.single₀ C).obj Z) [QuasiIso ε] :
    (ShortComplex.mk _ _ (d_one_zero_comp_f_zero ε)).Exact ∧ Epi (ε.f 0) := by
  have h : ShortComplex.QuasiIso
      ((HomologicalComplex.shortComplexFunctor' C (ComplexShape.down ℕ) 1 0 0).map ε) :=
    (ChainComplex.quasiIsoAt₀_iff ε).mp inferInstance
  exact (ShortComplex.quasiIso_iff_of_zeros'
    ((HomologicalComplex.shortComplexFunctor' C (ComplexShape.down ℕ) 1 0 0).map ε)
    (Q.shape 0 0 (by simp)) rfl rfl).mp h

/-- The augmentation of a resolution is an epimorphism in degree zero. -/
instance epi_f_zero_of_quasiIso (ε : Q ⟶ (ChainComplex.single₀ C).obj Z) [QuasiIso ε] :
    Epi (ε.f 0) :=
  (exact₀_and_epi_of_quasiIso ε).2

end ChainComplex

end
