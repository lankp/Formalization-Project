/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/PseudoCoherent/Relative/Noetherian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Presentation

/-!
# Relative pseudo-coherence over a Noetherian base

Let `A` be a finite-type algebra over a Noetherian commutative ring `R`. Relative
pseudo-coherence from a fixed degree is characterized by bounded-above cohomology together with
finiteness of cohomology from that degree onward. Relative pseudo-coherence is characterized by
bounded-above finite cohomology in every degree, and an `A`-module is relatively pseudo-coherent
exactly when it is finite.

## Main results

* `PseudoCoherence.relativePseudoCoherent_iff_boundedAbove_finite_homology` (Stacks 067F): the
  three characterizations of relative pseudo-coherence over a Noetherian base.

## References

* [The Stacks Project, Lemma 15.82.15 (067F)](https://stacks.math.columbia.edu/tag/067F)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.PseudoCoherence

namespace PseudoCoherence

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Restriction of scalars along a ring hom `S →+* T` is finite over `S` iff it is finite over `T`,
provided `T` is finite over `S`. -/
private lemma finite_restrict_iff_of_finite
    {S T N : Type*} [CommRing S] [CommRing T] [AddCommGroup N]
    (f : S →+* T) (hf : f.Finite) [Module T N] :
    @Module.Finite S N _ _ (Module.compHom N f) ↔ Module.Finite T N := by
  let : Algebra S T := f.toAlgebra
  let : Module S N := Module.compHom N f
  have : IsScalarTower S T N := ⟨fun s t n ↦ by
    change (f s * t) • n = f s • t • n
    exact mul_smul _ _ _⟩
  have : Module.Finite S T := hf
  exact ⟨fun _ ↦ Module.Finite.of_restrictScalars_finite S T N, fun _ ↦ Module.Finite.trans T N⟩

private lemma isZero_restrictScalars_iff
    {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (N : ModuleCat T) :
    IsZero ((ModuleCat.restrictScalars f).obj N) ↔ IsZero N :=
  ModuleCat.isZero_iff_subsingleton.trans (ModuleCat.isZero_iff_subsingleton (M := N)).symm

/-- The cohomology of a restriction of scalars is zero exactly when the cohomology is. -/
private lemma isZero_homology_restrictScalars_iff
    {P A : Type u} [CommRing P] [CommRing A] (f : P →+* A)
    (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} P) i).obj
      ((ModuleCat.restrictScalars.{u} f).mapDerivedCategory.obj K)) ↔
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K) := by
  exact ((mapDerivedCategoryCompHomologyFunctorIso
    (ModuleCat.restrictScalars.{u} f) i).app K).isZero_iff.trans (isZero_restrictScalars_iff f _)

/-- The cohomology of a restriction of scalars along a surjection is finite exactly when the
cohomology is. -/
private lemma finite_homology_restrictScalars_iff
    {P A : Type u} [CommRing P] [CommRing A] (f : P →+* A) (hf : Function.Surjective f)
    (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :
    Module.Finite P ((DerivedCategory.homologyFunctor (ModuleCat.{u} P) i).obj
      ((ModuleCat.restrictScalars.{u} f).mapDerivedCategory.obj K)) ↔
      Module.Finite A ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K) := by
  let : Module P ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K) := Module.compHom _ f
  exact (Module.Finite.equiv_iff ((mapDerivedCategoryCompHomologyFunctorIso
    (ModuleCat.restrictScalars.{u} f) i).app K).toLinearEquiv).trans
      (finite_restrict_iff_of_finite
        (N := (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K) f
        (RingHom.Finite.of_surjective _ hf))

/-- For a finite-type algebra over a Noetherian ring, `m`-pseudo-coherence relative to the base is
`m`-pseudo-coherence. -/
private lemma relativePseudoCoherentFrom_iff
    {R : Type u} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [IsNoetherianRing R] [Algebra.FiniteType R A]
    (K : DerivedCategory (ModuleCat.{u} A)) (m : ℤ) :
    IsRelativelyPseudoCoherentFrom (R := R) K m ↔ IsPseudoCoherentFrom K m := by
  obtain ⟨n, α, hα⟩ :=
    (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := R) (S := A)).mp inferInstance
  have := Algebra.FiniteType.isNoetherianRing R A
  let KR := (ModuleCat.restrictScalars.{u} α.toRingHom).mapDerivedCategory.obj K
  have hrelKR : IsRelativelyPseudoCoherentFrom (R := R) K m ↔ IsPseudoCoherentFrom KR m :=
    ⟨fun h ↦ h n α hα, fun h ↦
      (isPseudoCoherentFrom_polynomialPresentation_independent.{u, u, u} K m).1.mp ⟨n, α, hα, h⟩⟩
  rw [hrelKR, (pseudoCoherent_iff_boundedAbove_finite_homology KR m
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} _) 0).obj KR)).1,
    (pseudoCoherent_iff_boundedAbove_finite_homology K m
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).obj K)).1]
  exact and_congr
    (exists_congr fun _ ↦ forall₂_congr fun i _ ↦
      isZero_homology_restrictScalars_iff α.toRingHom K i)
    (forall₂_congr fun i _ ↦ finite_homology_restrictScalars_iff α.toRingHom hα K i)

/-- Stacks 067F. For a finite-type algebra over a Noetherian ring, relative
pseudo-coherence from degree `m` means bounded-above finite homology in degrees at least `m`;
relative pseudo-coherence means bounded-above finite homology in every degree; and relative
pseudo-coherence of a module is equivalent to its finiteness. -/
@[stacks 067F]
theorem relativePseudoCoherent_iff_boundedAbove_finite_homology
    {R : Type u} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [IsNoetherianRing R] [Algebra.FiniteType R A]
    (K : DerivedCategory (ModuleCat.{u} A)) (m : ℤ)
    (M : Type u) [AddCommGroup M] [Module A M] :
    (IsRelativelyPseudoCoherentFrom (R := R) K m ↔
      (∃ b : ℤ, ∀ i : ℤ, b < i →
        IsZero ((DerivedCategory.homologyFunctor
          (ModuleCat.{u} A) i).obj K)) ∧
      ∀ i : ℤ, m ≤ i →
        Module.Finite A ((DerivedCategory.homologyFunctor
          (ModuleCat.{u} A) i).obj K)) ∧
    (IsRelativelyPseudoCoherent (R := R) K ↔
      (∃ b : ℤ, ∀ i : ℤ, b < i →
        IsZero ((DerivedCategory.homologyFunctor
          (ModuleCat.{u} A) i).obj K)) ∧
      ∀ i : ℤ,
        Module.Finite A ((DerivedCategory.homologyFunctor
          (ModuleCat.{u} A) i).obj K)) ∧
    (IsModuleRelativelyPseudoCoherent (R := R) (A := A) M ↔
      Module.Finite A M) := by
  have := Algebra.FiniteType.isNoetherianRing R A
  have hall (L : DerivedCategory (ModuleCat.{u} A)) :
      IsRelativelyPseudoCoherent (R := R) L ↔ IsPseudoCoherent L := by
    rw [IsRelativelyPseudoCoherent, pseudoCoherent_iff_all L]
    exact forall_congr' fun n ↦ relativePseudoCoherentFrom_iff L n
  rw [relativePseudoCoherentFrom_iff K m, hall K,
    show IsModuleRelativelyPseudoCoherent (R := R) (A := A) M ↔
      IsModulePseudoCoherent (R := A) M from
      hall ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A M))]
  exact pseudoCoherent_iff_boundedAbove_finite_homology K m M

end PseudoCoherence
