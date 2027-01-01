/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/PseudoCoherent/Relative/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.RingTheory.FiniteType
public import Preliminaries.MoreOnAlgebra.Homology.PseudoCoherent

/-!
# Pseudo-coherence relative to a base ring

Let `A` be a finite-type algebra over a commutative ring `R`. An object of `D(A)` is
`m`-pseudo-coherent *relative to `R`* when, after restriction of scalars along a polynomial
presentation of `A` over `R`, it is `m`-pseudo-coherent over that polynomial algebra; it is
pseudo-coherent relative to `R` when this holds for every `m`. The corresponding notions for
a module are obtained by placing it in degree zero.

## Main definitions

* `PseudoCoherence.IsRelativelyPseudoCoherentFrom`: objects of `D(A)` that are `m`-pseudo-coherent
  over every polynomial ring over `R` that presents `A` ([Stacks, Tag 065I], (1));
* `PseudoCoherence.IsRelativelyPseudoCoherent`: the same for all `m` ([Stacks, Tag 065I], (2));
* `PseudoCoherence.IsModuleRelativelyPseudoCoherentFrom`: the first notion for a module in degree
  zero ([Stacks, Tag 065I], (3));
* `PseudoCoherence.IsModuleRelativelyPseudoCoherent`: the second notion for a module in degree zero
  ([Stacks, Tag 065I], (4)).

## References

* [The Stacks Project, Definition 15.82.4 (065I)](https://stacks.math.columbia.edu/tag/065I)
* [The Stacks Project, Lemma 15.82.3 (065H)](https://stacks.math.columbia.edu/tag/065H)
-/

@[expose] public section

open CategoryTheory

namespace PseudoCoherence

universe u v

attribute [local instance] HasDerivedCategory.standard

/-- Fixed-degree pseudo-coherence is invariant under an isomorphism in the derived category. -/
lemma isPseudoCoherentFrom_iso_iff {R : Type u} [Ring R]
    {K L : DerivedCategory (ModuleCat.{v} R)} (e : K ≅ L) (m : ℤ) :
    DCAG.PseudoCoherence.IsPseudoCoherentFrom K m ↔
      DCAG.PseudoCoherence.IsPseudoCoherentFrom L m :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- An object of `D(A)` is `m`-pseudo-coherent relative to `R` if its restriction of scalars along
every finite polynomial presentation of `A` over `R` is `m`-pseudo-coherent ([Stacks, Tag 065I]). It
is equivalent to require this of one presentation, by
`PseudoCoherence.isPseudoCoherentFrom_polynomialPresentation_independent`. -/
@[stacks 065I "(1)"]
def IsRelativelyPseudoCoherentFrom
    {R : Type u} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] (K : DerivedCategory (ModuleCat.{u} A)) (m : ℤ) : Prop :=
  ∀ (n : ℕ) (f : MvPolynomial (Fin n) R →ₐ[R] A), Function.Surjective f →
    DCAG.PseudoCoherence.IsPseudoCoherentFrom
      ((ModuleCat.restrictScalars.{u} f.toRingHom).mapDerivedCategory.obj K) m

/-- Relative `m`-pseudo-coherence is invariant under an isomorphism in the derived category. -/
lemma IsRelativelyPseudoCoherentFrom.of_iso
    {R : Type u} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] {K L : DerivedCategory (ModuleCat.{u} A)} (e : K ≅ L) (m : ℤ)
    (h : IsRelativelyPseudoCoherentFrom (R := R) K m) :
    IsRelativelyPseudoCoherentFrom (R := R) L m := fun n f hf ↦
  DCAG.PseudoCoherence.IsPseudoCoherentFrom.of_iso (h n f hf)
    ((ModuleCat.restrictScalars f.toRingHom).mapDerivedCategory.mapIso e)

/-- Stacks 065I (2). An object of `D(A)` is pseudo-coherent relative to `R` if it is
`m`-pseudo-coherent relative to `R` for every integer `m`. -/
@[stacks 065I "(2)"]
def IsRelativelyPseudoCoherent
    {R : Type u} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] (K : DerivedCategory (ModuleCat.{u} A)) : Prop :=
  ∀ m : ℤ, IsRelativelyPseudoCoherentFrom (R := R) K m

/-- Stacks 065I (3). An `A`-module is `m`-pseudo-coherent relative to `R` if the object
concentrated in degree zero that it determines has that property. -/
@[stacks 065I "(3)"]
def IsModuleRelativelyPseudoCoherentFrom
    {R : Type u} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] (M : Type u) [AddCommGroup M] [Module A M] (m : ℤ) : Prop :=
  IsRelativelyPseudoCoherentFrom (R := R)
    ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A M)) m

/-- Stacks 065I (4). An `A`-module is pseudo-coherent relative to `R` if the object
concentrated in degree zero that it determines has that property. -/
@[stacks 065I "(4)"]
def IsModuleRelativelyPseudoCoherent
    {R : Type u} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] (M : Type u) [AddCommGroup M] [Module A M] : Prop :=
  IsRelativelyPseudoCoherent (R := R)
    ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A M))

end PseudoCoherence
