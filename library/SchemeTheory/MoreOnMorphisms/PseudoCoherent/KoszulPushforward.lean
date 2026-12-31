/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/KoszulPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Presentation
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion

/-!
# Pseudo-coherence of a polynomial algebra over another

## Main results

* `DCAG.PseudoCoherence.isModuleRelativelyPseudoCoherent_mvPolynomial_self`: a polynomial algebra in
  finitely many variables is pseudo-coherent relative to the base ring, as a module over itself.
* `DCAG.PseudoCoherence.isModulePseudoCoherentFrom_mvPolynomial_of_surjective`: for a surjection
  `R[x₁, …, x_N] → R[y₁, …, yₙ]` of `R`-algebras, the target is an `m`-pseudo-coherent module for
  all `m`.
* `AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFrom_some_iff_forall_of_transport_fin`:
  independence of the closed immersion into an affine space, if pushforward along closed immersions
  of affine spaces preserves and reflects `m`-pseudo-coherence.

## References

* [Stacks Project, Tag 09VC](https://stacks.math.columbia.edu/tag/09VC)
* [Stacks Project, Tag 09VA](https://stacks.math.columbia.edu/tag/09VA)
* [Stacks Project, Tag 065H](https://stacks.math.columbia.edu/tag/065H)
* [Stacks Project, Tag 065G](https://stacks.math.columbia.edu/tag/065G)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace PseudoCoherence

open DCAG.PseudoCoherence

universe v u

attribute [local instance] HasDerivedCategory.standard

/-- An object of `D(R)` given by a bounded complex of finite free modules is `m`-pseudo-coherent for
all `m`. -/
public theorem isPseudoCoherentFrom_of_isBoundedFiniteFree_iso {R : Type u} [Ring R]
    {E : CochainComplex (ModuleCat.{v} R) ℤ} {K : DerivedCategory (ModuleCat.{v} R)}
    (hE : IsBoundedFiniteFree E) (e : DerivedCategory.Q.obj E ≅ K) (m : ℤ) :
    IsPseudoCoherentFrom K m :=
  ⟨E, hE, e.hom, fun _ _ ↦ inferInstance, inferInstance⟩

/-- A finite free module in degree zero is `m`-pseudo-coherent for all `m`. -/
public theorem isPseudoCoherentFrom_single_of_finiteFree {R : Type u} [Ring R]
    (P : ModuleCat.{v} R) [Module.Finite R P] [Module.Free R P] (m : ℤ) :
    IsPseudoCoherentFrom ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj P) m :=
  isPseudoCoherentFrom_of_isBoundedFiniteFree_iso (isBoundedFiniteFree_single P 0)
    ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{v} R) 0).symm.app P) m

/-- A polynomial algebra in finitely many variables is `m`-pseudo-coherent relative to the base
ring, as a module over itself, for all `m`. -/
public theorem isModuleRelativelyPseudoCoherentFrom_mvPolynomial_self (R : Type u) [CommRing R]
    (n : ℕ) (m : ℤ) :
    IsModuleRelativelyPseudoCoherentFrom (R := R) (A := MvPolynomial (Fin n) R)
      (MvPolynomial (Fin n) R) m := by
  set A := MvPolynomial (Fin n) R
  have h := isPseudoCoherentFrom_polynomialPresentation_independent.{u, u, u} (R := R) (A := A)
    ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) m
  intro N α hα
  refine h.1.mp ⟨n, AlgHom.id R A, fun x ↦ ⟨x, rfl⟩, ?_⟩ N α hα
  exact DCAG.PseudoCoherence.IsPseudoCoherentFrom.of_iso
    (isPseudoCoherentFrom_single_of_finiteFree _ m)
    (((ModuleCat.restrictScalars.{u} (AlgHom.id R A).toRingHom).mapDerivedCategorySingleFunctor
      0).app (ModuleCat.of A A)).symm

/-- A polynomial algebra in finitely many variables is pseudo-coherent relative to the base ring, as
a module over itself. -/
public theorem isModuleRelativelyPseudoCoherent_mvPolynomial_self (R : Type u) [CommRing R]
    (n : ℕ) :
    IsModuleRelativelyPseudoCoherent (R := R) (A := MvPolynomial (Fin n) R)
      (MvPolynomial (Fin n) R) :=
  fun m ↦ isModuleRelativelyPseudoCoherentFrom_mvPolynomial_self R n m

/-- Let `R[x₁, …, x_N] → R[y₁, …, yₙ]` be a surjection of `R`-algebras.  Then `R[y₁, …, yₙ]` is an
`m`-pseudo-coherent module over `R[x₁, …, x_N]` for all `m`. -/
public theorem isModulePseudoCoherentFrom_mvPolynomial_of_surjective {R : Type u} [CommRing R]
    {n N : ℕ} (α : MvPolynomial (Fin N) R →ₐ[R] MvPolynomial (Fin n) R)
    (hα : Function.Surjective α) (m : ℤ) :
    @IsModulePseudoCoherentFrom (MvPolynomial (Fin N) R) _ _ (MvPolynomial (Fin n) R) _
      (Module.compHom _ α.toRingHom) m := by
  set A := MvPolynomial (Fin n) R
  let _ : Module (MvPolynomial (Fin N) R) A := Module.compHom A α.toRingHom
  exact DCAG.PseudoCoherence.IsPseudoCoherentFrom.of_iso
    (isModuleRelativelyPseudoCoherentFrom_mvPolynomial_self R n m N α hα)
    (((ModuleCat.restrictScalars.{u} α.toRingHom).mapDerivedCategorySingleFunctor 0).app
      (ModuleCat.of A A))

end PseudoCoherence

namespace AlgebraicGeometry.Scheme.Modules

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Let `X ⟶ S` be a morphism of affine schemes locally of finite type, and let pushforward along
the closed immersions of affine spaces over `S` preserve and reflect `m`-pseudo-coherence.  Then the
pushforward of `E` along some closed immersion of `X` into an affine space over `S` is
`m`-pseudo-coherent if and only if those along all are. -/
public theorem isPseudoCoherentFrom_some_iff_forall_of_transport_fin
    {X S : Scheme.{u}} [IsAffine X] [IsAffine S] (f : X ⟶ S) [LocallyOfFiniteType f]
    (E : DerivedCategory X.Modules) (m : ℤ)
    (transport : ∀ {a b : ℕ}
      (p : AffineSpace (ULift.{u} (Fin a)) S ⟶ AffineSpace (ULift.{u} (Fin b)) S)
      [IsClosedImmersion p],
      p ≫ (AffineSpace.over (ULift.{u} (Fin b)) S).hom =
        (AffineSpace.over (ULift.{u} (Fin a)) S).hom →
      ∀ A : DerivedCategory (AffineSpace (ULift.{u} (Fin a)) S).Modules,
        RingedSpace.IsPseudoCoherentFrom
            (X := (AffineSpace (ULift.{u} (Fin a)) S).toRingedSpace) A m ↔
          RingedSpace.IsPseudoCoherentFrom
            (X := (AffineSpace (ULift.{u} (Fin b)) S).toRingedSpace)
            ((pushforward p).mapDerivedCategory.obj A) m) :
    (∃ (n : ℕ) (i : X ⟶ AffineSpace (ULift.{u} (Fin n)) S),
      IsClosedImmersion i ∧
        i ≫ (AffineSpace.over (ULift.{u} (Fin n)) S).hom = f ∧
          IsPseudoCoherentFromAfterPushforward i E m) ↔
      (∀ (n : ℕ) (i : X ⟶ AffineSpace (ULift.{u} (Fin n)) S),
        IsClosedImmersion i →
          i ≫ (AffineSpace.over (ULift.{u} (Fin n)) S).hom = f →
            IsPseudoCoherentFromAfterPushforward i E m) := by
  refine ⟨?_, exists_isPseudoCoherentFromAfterPushforward_of_forall f E m⟩
  rintro ⟨n, i, hi, hiover, hPi⟩ n' j hj hjover
  have := hi
  have := hj
  obtain ⟨k, l, hk, hl, hko, hlo, hkl⟩ :=
    AffineSpace.exists_isClosedImmersion_fin_add i hiover j hjover
  have := hk
  have := hl
  rw [isPseudoCoherentFromAfterPushforward_iff] at hPi
  rw [isPseudoCoherentFromAfterPushforward_iff]
  rw [transport k hko] at hPi
  have h₁ : RingedSpace.IsPseudoCoherentFrom
      (X := (AffineSpace (ULift.{u} (Fin (n + n'))) S).toRingedSpace)
      ((pushforward (i ≫ k)).mapDerivedCategory.obj E) m :=
    hPi.of_iso ((mapDerivedCategoryPushforwardComp i k).app E)
  have h₂ : RingedSpace.IsPseudoCoherentFrom
      (X := (AffineSpace (ULift.{u} (Fin (n + n'))) S).toRingedSpace)
      ((pushforward (j ≫ l)).mapDerivedCategory.obj E) m :=
    h₁.of_iso ((DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
      (pushforwardCongr hkl)).app E)
  exact (transport l hlo _).2
    (h₂.of_iso ((mapDerivedCategoryPushforwardComp j l).app E).symm)

end AlgebraicGeometry.Scheme.Modules
