/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/PseudoCoherent/Relative/TorIndependentBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DistinguishedOfIso
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorUniverse
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Composition
public import Preliminaries.MoreOnAlgebra.Tor.IndependenceBaseChange

/-!
# Relative pseudo-coherence under Tor-independent base change

Let `A` be a finite-type algebra over a commutative ring `R` and let `R'` be an `R`-algebra
Tor independent from `A` over `R`. Derived extension of scalars from `A` to `R' ⊗[R] A`
carries relative `m`-pseudo-coherence over `R` to relative `m`-pseudo-coherence over `R'`, and
likewise for relative pseudo-coherence.

## Main results

* `PseudoCoherence.derivedExtensionScalars_preserves_relativelyPseudoCoherent_of_torIndependent`:
  derived extension of scalars along `A → R' ⊗[R] A` preserves relative `m`-pseudo-coherence
  and relative pseudo-coherence when `A` and `R'` are Tor independent over `R`.

## References

* [The Stacks Project, Lemma 15.82.7 (067A)](https://stacks.math.columbia.edu/tag/067A)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct
open CochainComplex.DerivedExtensionScalars
open RingTheory.TorIndependence
open DCAG.PseudoCoherence

namespace PseudoCoherence

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The total derived extension-of-scalars functor along `f` preserves `m`-pseudo-coherence for
every `m`, and pseudo-coherence. -/
private lemma totalDerivedExtensionScalars_preserves_pseudoCoherent
    {R : Type u} {A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
    (K : DerivedCategory (ModuleCat.{u} R)) :
    (∀ m : ℤ, IsPseudoCoherentFrom K m →
        IsPseudoCoherentFrom ((totalDerivedExtensionScalars.{u, u, u} f).functor.obj K) m) ∧
      (IsPseudoCoherent K →
        IsPseudoCoherent ((totalDerivedExtensionScalars.{u, u, u} f).functor.obj K)) :=
  baseChange_preserves_pseudoCoherent f (totalDerivedExtensionScalars.{u, u, u} f).comparison
    (totalDerivedExtensionScalars.{u, u, u} f).isLeftDerived K

/-- The base change of the `R`-module `S` to the polynomial ring over `R` is the polynomial ring
over `S`. -/
private noncomputable def polynomialBaseChangeModuleIso
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] (n : ℕ) : letI :=
      (MvPolynomial.map (σ := Fin n) (algebraMap R S)).toAlgebra
      (ModuleCat.extendScalars (algebraMap R (MvPolynomial (Fin n) R))).obj
        (ModuleCat.of R S) ≅
      ModuleCat.of (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) S) := by
  letI := (MvPolynomial.map (σ := Fin n) (algebraMap R S)).toAlgebra
  let P := MvPolynomial (Fin n) R
  let e := (Algebra.TensorProduct.comm R P S).toRingEquiv.trans
    (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) R S).toRingEquiv
  let le : P ⊗[R] S ≃ₗ[P] MvPolynomial (Fin n) S :=
    { e.toAddEquiv with
      map_smul' := by
        intro p z
        induction z using TensorProduct.inductionOn with
        | tmul q s =>
            change e ((p * q) ⊗ₜ[R] s) = _
            dsimp [e]
            rw [MvPolynomial.algebraTensorAlgEquiv_tmul,
              MvPolynomial.algebraTensorAlgEquiv_tmul, map_mul]
            simp only [Algebra.smul_def]
            ac_rfl
        | add x y hx hy =>
            rw [smul_add]
            change e (p • x + p • y) = p • e (x + y)
            rw [map_add, map_add, smul_add]
            exact congrArg₂ (· + ·) hx hy }
  exact extendScalarsAlgebraMapObjIso (ModuleCat.of R S) ≪≫ le.toModuleIso

/-- Restricting the `P`-module `A` to `R` along an `R`-algebra structure on `P` recovers `A`. -/
private def restrictScalarsLinearEquiv (R P A : Type u) [CommRing R] [CommRing P] [CommRing A]
    [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A] :
    (ModuleCat.restrictScalars (algebraMap R P)).obj (ModuleCat.of P A) ≃ₗ[R] A :=
  { toFun := fun a ↦ (a : A)
    invFun := fun a ↦ (a : (ModuleCat.restrictScalars (algebraMap R P)).obj
      (ModuleCat.of P A))
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun r a ↦ IsScalarTower.algebraMap_smul P r (show A from a) }

/-- The module `A ⊗[R] M` over `P`, regarded over `R`, is the tensor product of `A` and `M` over
`R`. -/
private noncomputable def restrictTensorIso
    {R P A : Type u} [CommRing R] [CommRing P] [CommRing A]
    [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
    (M : ModuleCat.{u} R) :
    (ModuleCat.restrictScalars (algebraMap R P)).obj (ModuleCat.of P (A ⊗[R] M)) ≅
      (tensorLeft ((ModuleCat.restrictScalars (algebraMap R P)).obj
        (ModuleCat.of P A))).obj M := by
  let eA := restrictScalarsLinearEquiv R P A
  let X := (ModuleCat.restrictScalars (algebraMap R P)).obj
    (ModuleCat.of P (A ⊗[R] M))
  let Y := (tensorLeft ((ModuleCat.restrictScalars (algebraMap R P)).obj
    (ModuleCat.of P A))).obj M
  let e₀ : X ≃ₗ[R] ModuleCat.of R (A ⊗[R] M) :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := by
        intro r z
        induction z using TensorProduct.inductionOn with
        | tmul a m =>
            change ((algebraMap R P r) • a) ⊗ₜ[R] m = (r • a) ⊗ₜ[R] m
            rw [IsScalarTower.algebraMap_smul P r a]
        | add x y hx hy =>
            change (algebraMap R P r) • (x + y) = r • (x + y)
            rw [smul_add, smul_add]
            exact congrArg₂ (fun x y ↦ x + y) hx hy }
  let e₁ : ModuleCat.of R (A ⊗[R] M) ≃ₗ[R] Y :=
    (TensorProduct.congr eA.symm (LinearEquiv.refl R M))
  exact (e₀.trans e₁).toModuleIso

/-- The functor `M ↦ A ⊗[P] (P ⊗[R] M)` is the functor `M ↦ A ⊗[R] M`. -/
private noncomputable def cancelPolynomialBaseChangeNatIso
    {R P A : Type u} [CommRing R] [CommRing P] [CommRing A]
    [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A] :
    ModuleCat.extendScalars (algebraMap R P) ⋙ tensorLeft (ModuleCat.of P A) ⋙
      ModuleCat.restrictScalars (algebraMap R P) ≅
      tensorLeft ((ModuleCat.restrictScalars (algebraMap R P)).obj (ModuleCat.of P A)) := by
  refine NatIso.ofComponents (fun M ↦ ?_) ?_
  · exact ((ModuleCat.restrictScalars (algebraMap R P)).mapIso
        ((tensorLeft (ModuleCat.of P A)).mapIso (extendScalarsAlgebraMapObjIso M))) ≪≫
      ((ModuleCat.restrictScalars (algebraMap R P)).mapIso
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R P P A M).toModuleIso) ≪≫
      restrictTensorIso M
  · intro M N f
    apply ModuleCat.hom_ext
    ext z
    induction z using TensorProduct.inductionOn with
    | tmul a m =>
        induction m using TensorProduct.inductionOn with
        | tmul p x => rfl
        | add x y hx hy =>
            have h := TensorProduct.tmul_add (R := P)
              (N := (ModuleCat.extendScalars (algebraMap R P)).obj M) a x y
            refine Eq.trans (congrArg _ h) (Eq.trans ?_ (congrArg _ h).symm)
            exact Eq.trans (LinearMap.map_add _ _ _)
              (Eq.trans (congrArg₂ (· + ·) hx hy) (Eq.symm (LinearMap.map_add _ _ _)))
    | add x y hx hy =>
        exact Eq.trans (LinearMap.map_add _ _ _)
          (Eq.trans (congrArg₂ (· + ·) hx hy) (Eq.symm (LinearMap.map_add _ _ _)))

/-- If the restriction to `R` of a complex of `P`-modules has zero homology in degree `i`, so has
the complex. -/
private lemma isZero_homology_of_restrictScalars {R P : Type u} [CommRing R] [CommRing P]
    (f : R →+* P) (C : ChainComplex (ModuleCat.{u} P) ℕ) (i : ℕ)
    (h : IsZero ((((ModuleCat.restrictScalars f).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj C).homology i)) : IsZero (C.homology i) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  change Subsingleton ((ModuleCat.restrictScalars f).obj (C.homology i))
  exact ModuleCat.isZero_iff_subsingleton.mp
    (h.of_iso (ShortComplex.mapHomologyIso (C.sc i) (ModuleCat.restrictScalars f)).symm)

/-- If `Tor_i^R(A, S) = 0`, then the tensor product of `A` with a projective resolution of `S` has
zero homology in degree `i`. -/
private lemma isZero_homology_tensorLeft_projectiveResolution (R P A S : Type u) [CommRing R]
    [CommRing P] [CommRing A] [CommRing S] [Algebra R P] [Algebra R A] [Algebra R S] [Algebra P A]
    [IsScalarTower R P A] (i : ℕ)
    (h : IsZero (((Tor (ModuleCat.{u} R) i).obj (ModuleCat.of R A)).obj (ModuleCat.of R S))) :
    IsZero ((((tensorLeft ((ModuleCat.restrictScalars (algebraMap R P)).obj
      (ModuleCat.of P A))).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (projectiveResolution (ModuleCat.of R S)).complex).homology i) := by
  have hz : IsZero (((tensorLeft ((ModuleCat.restrictScalars (algebraMap R P)).obj
      (ModuleCat.of P A))).leftDerived i).obj (ModuleCat.of R S)) :=
    IsZero.of_iso h (((Tor (ModuleCat R) i).mapIso
      (restrictScalarsLinearEquiv R P A).toModuleIso).app (ModuleCat.of R S))
  exact hz.of_iso ((projectiveResolution (ModuleCat.of R S)).isoLeftDerivedObj
    (tensorLeft ((ModuleCat.restrictScalars (algebraMap R P)).obj (ModuleCat.of P A))) i).symm

/-- If `A` and `S` are Tor-independent over `R`, then `A` and `S[x₁, …, xₙ]` are Tor-independent
over `R[x₁, …, xₙ]`. -/
private lemma torIndependent_polynomial_baseChange_sameUniverse
    (R A S : Type u) [CommRing R] [CommRing A] [CommRing S]
    [Algebra R A] [Algebra R S] (n : ℕ)
    (α : MvPolynomial (Fin n) R →ₐ[R] A)
    (h : TorIndependent R A S) :
    letI : Algebra (MvPolynomial (Fin n) R) A := α.toRingHom.toAlgebra
    letI : Algebra (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) S) :=
      (MvPolynomial.map (algebraMap R S)).toAlgebra
    TorIndependent (MvPolynomial (Fin n) R) A (MvPolynomial (Fin n) S) := by
  let : Algebra (MvPolynomial (Fin n) R) A := α.toRingHom.toAlgebra
  let : Algebra (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) S) :=
    (MvPolynomial.map (algebraMap R S)).toAlgebra
  rw [torIndependent_iff_isZero_tor] at h ⊢
  intro i hi
  let P := MvPolynomial (Fin n) R
  let F := ModuleCat.extendScalars (algebraMap R P)
  have : Module.Free R P := inferInstance
  let : PreservesFiniteLimits F :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat
      (RingHom.flat_algebraMap_iff.mpr inferInstance)
  let : F.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (ModuleCat.extendRestrictScalarsAdj (algebraMap R P))
  let Q₀ := projectiveResolution (ModuleCat.of R S)
  let Q := F.mapProjectiveResolution Q₀
  let eTor := ((Tor (ModuleCat P) i).obj (ModuleCat.of P A)).mapIso
    (polynomialBaseChangeModuleIso (R := R) (S := S) n)
  refine IsZero.of_iso (IsZero.of_iso (isZero_homology_of_restrictScalars (algebraMap R P) _ i ?_)
    (Q.isoLeftDerivedObj (tensorLeft (ModuleCat.of P A)) i)) eTor.symm
  let e₁ := HomologicalComplex.homologyMapIso
    ((NatIso.mapHomologicalComplex
      (cancelPolynomialBaseChangeNatIso (R := R) (P := P) (A := A))
      (ComplexShape.down ℕ)).app Q₀.complex) i
  exact (isZero_homology_tensorLeft_projectiveResolution R P A S i (h i hi)).of_iso e₁

/-- If `A` and `S` are Tor-independent over `R`, then `A` and `S[x₁, …, xₙ]` are Tor-independent
over `R[x₁, …, xₙ]`. -/
private lemma torIndependent_polynomial_baseChange
    {R : Type u} {A : Type u} {S : Type u} [CommRing R] [CommRing A] [CommRing S]
    [Algebra R A] [Algebra R S] (n : ℕ)
    (α : MvPolynomial (Fin n) R →ₐ[R] A)
    (h : TorIndependent R A S) :
    letI : Algebra (MvPolynomial (Fin n) R) A := α.toRingHom.toAlgebra
    letI : Algebra (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) S) :=
      (MvPolynomial.map (algebraMap R S)).toAlgebra
    TorIndependent (MvPolynomial (Fin n) R) A (MvPolynomial (Fin n) S) :=
  torIndependent_polynomial_baseChange_sameUniverse R A S n α h

/-- The base change of a polynomial presentation of `A` over `R` to `R'`. -/
private noncomputable def polynomialPresentationBaseChange
    {R : Type u} {A : Type u} {R' : Type u} [CommRing R] [CommRing A] [CommRing R']
    [Algebra R A] [Algebra R R'] (n : ℕ) (α : MvPolynomial (Fin n) R →ₐ[R] A) :
    MvPolynomial (Fin n) R' →ₐ[R'] R' ⊗[R] A :=
  (Algebra.TensorProduct.map (AlgHom.id R' R') α).comp
    (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) R R').symm.toAlgHom

private lemma polynomialPresentationBaseChange_map
    {R : Type u} {A : Type u} {R' : Type u} [CommRing R] [CommRing A] [CommRing R']
    [Algebra R A] [Algebra R R'] (n : ℕ) (α : MvPolynomial (Fin n) R →ₐ[R] A)
    (p : MvPolynomial (Fin n) R) :
    polynomialPresentationBaseChange n α (MvPolynomial.map (algebraMap R R') p) =
      (1 : R') ⊗ₜ[R] α p := by
  simp [polynomialPresentationBaseChange]

private lemma polynomialPresentationBaseChange_surjective
    {R : Type u} {A : Type u} {R' : Type u} [CommRing R] [CommRing A] [CommRing R']
    [Algebra R A] [Algebra R R'] (n : ℕ) (α : MvPolynomial (Fin n) R →ₐ[R] A)
    (hα : Function.Surjective α) :
    Function.Surjective (polynomialPresentationBaseChange (R' := R') n α) :=
  (Algebra.FiniteType.baseChangeAux_surj R' hα).comp
    (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) R R').symm.surjective

/-- A tensor product `R' ⊗ A` is the pushout of `A` along `P → P'` if `R → A` factors through `P`
and `P'` is the base change of `P`. -/
private lemma isPushout_of_isScalarTower {R A R' P P' A' : Type u} [CommRing R] [CommRing A]
    [CommRing R'] [CommRing P] [CommRing P'] [CommRing A'] [Algebra R A] [Algebra R R']
    [Algebra R P] [Algebra R P'] [Algebra R A'] [Algebra P A] [Algebra R' P'] [Algebra R' A']
    [Algebra A A'] [Algebra P P'] [Algebra P' A'] [Algebra P A'] [IsScalarTower R P A]
    [IsScalarTower R P P'] [IsScalarTower R R' P'] [IsScalarTower R R' A'] [IsScalarTower R A A']
    [IsScalarTower P P' A'] [IsScalarTower P A A'] [IsScalarTower R' P' A']
    [Algebra.IsPushout R P R' P'] [Algebra.IsPushout R A R' A'] : Algebra.IsPushout P A P' A' := by
  have : IsScalarTower R P A' := IsScalarTower.of_algebraMap_eq (fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R A A', IsScalarTower.algebraMap_apply P A A',
      ← IsScalarTower.algebraMap_apply R P A])
  have : IsScalarTower R P' A' := IsScalarTower.of_algebraMap_eq (fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R R' A', IsScalarTower.algebraMap_apply R' P' A',
      ← IsScalarTower.algebraMap_apply R R' P'])
  exact (Algebra.IsPushout.comp_iff R P (T := A) R' P' (T' := A')).1 inferInstance

/-- Let `P' → A'` be the pushout of `P → A` along a Tor-independent `P → P'`.  If the restriction of
`K` to `P` is `m`-pseudo-coherent, then so is the restriction to `P'` of the derived base change of
`K` to `A'`. -/
private lemma isPseudoCoherentFrom_restrictScalars_derivedExtensionScalars {P A P' A' : Type u}
    [CommRing P] [CommRing A] [CommRing P'] [CommRing A'] [Algebra P A] [Algebra P P']
    [Algebra A A'] [Algebra P' A'] [Algebra P A'] [IsScalarTower P P' A'] [IsScalarTower P A A']
    [Algebra.IsPushout P A P' A'] (hTor : TorIndependent P A P')
    (K : DerivedCategory (ModuleCat.{u} A)) (m : ℤ)
    (hK : IsPseudoCoherentFrom
      ((ModuleCat.restrictScalars (algebraMap P A)).mapDerivedCategory.obj K) m) :
    IsPseudoCoherentFrom ((ModuleCat.restrictScalars (algebraMap P' A')).mapDerivedCategory.obj
      ((derivedExtensionScalarsGeneral.{u, u, u} (algebraMap A A')).functor.obj K)) m := by
  let Dg := totalDerivedExtensionScalars.{u, u, u} (algebraMap P P')
  let Dh := derivedExtensionScalarsGeneral.{u, u, u} (algebraMap A A')
  have hcomp := @isIso_derivedBaseChangeComparison_of_torIndependent.{u, u, u,
      u, u} P A P' A' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hTor
    Dg.functor Dh.functor Dg.comparison Dh.comparison Dg.isLeftDerived Dh.isLeftDerived
  let comparison := @derivedBaseChangeComparison.{u, u, u, u, u}
      P A P' A' _ _ _ _ _ _ _ _ (algebraMap P A) (algebraMap P P') (algebraMap A A')
      (algebraMap P' A')
      (IsScalarTower.algebraMap_eq P A A' ▸ IsScalarTower.algebraMap_eq P P' A')
      Dg.functor Dh.functor Dg.comparison Dh.comparison Dg.isLeftDerived Dh.isLeftDerived
  have : IsIso comparison.2.1 := hcomp
  exact IsPseudoCoherentFrom.of_iso
    ((totalDerivedExtensionScalars_preserves_pseudoCoherent (algebraMap P P') _).1 m hK)
    (asIso (comparison.2.1.app K))

/-- A Tor-independent base change preserves relative `m`-pseudo-coherence for every integer `m`,
as well as relative pseudo-coherence. See also [SGA, 6 III 1.10], [SGA, 6 III 4.7]. See also
[SGA, 6 III 1.8]. -/
@[stacks 067A]
theorem derivedExtensionScalars_preserves_relativelyPseudoCoherent_of_torIndependent
    {R : Type u} {A : Type u} {R' : Type u}
    [CommRing R] [CommRing A] [CommRing R']
    [Algebra R A] [Algebra R R'] [Algebra.FiniteType R A]
    (K : DerivedCategory (ModuleCat.{u} A))
    (hTor : TorIndependent R A R') :
    let A' := R' ⊗[R] A
    letI : Algebra R' A' := Algebra.TensorProduct.leftAlgebra
    let f : A →+* A' := Algebra.TensorProduct.includeRight.toRingHom
    (∀ m : ℤ, IsRelativelyPseudoCoherentFrom (R := R) K m →
      IsRelativelyPseudoCoherentFrom (R := R')
        ((derivedExtensionScalarsGeneral.{u, u, u} f).functor.obj K)
          m) ∧
      (IsRelativelyPseudoCoherent (R := R) K →
        IsRelativelyPseudoCoherent (R := R')
          ((derivedExtensionScalarsGeneral.{u, u, u} f).functor.obj
            K)) := by
  intro A' f
  obtain ⟨n, α, hα⟩ :=
    (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := R) (S := A)).mp inferInstance
  let P := MvPolynomial (Fin n) R
  let P' := MvPolynomial (Fin n) R'
  let β := polynomialPresentationBaseChange (R' := R') n α
  let : Algebra P A := α.toRingHom.toAlgebra
  let : Algebra P P' := MvPolynomial.algebraMvPolynomial
  have hPP' : ∀ p : P, algebraMap P P' p = MvPolynomial.map (algebraMap R R') p :=
    fun p ↦ congrFun (congrArg DFunLike.coe MvPolynomial.algebraMap_def) p
  let : Algebra A A' := Algebra.TensorProduct.rightAlgebra
  let : Algebra P' A' := β.toRingHom.toAlgebra
  let : Algebra P A' := (β.toRingHom.comp (algebraMap P P')).toAlgebra
  have : IsScalarTower P P' A' := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : IsScalarTower P A A' := IsScalarTower.of_algebraMap_eq (fun p ↦ by
    change β (algebraMap P P' p) = (1 : R') ⊗ₜ[R] α p
    rw [hPP', polynomialPresentationBaseChange_map])
  have : IsScalarTower R P A := IsScalarTower.of_algebraMap_eq (fun r ↦ (α.commutes r).symm)
  have : IsScalarTower R P P' := IsScalarTower.of_algebraMap_eq (fun r ↦ by
    rw [hPP']; simp [P, P', MvPolynomial.algebraMap_eq])
  have : IsScalarTower R' P' A' := IsScalarTower.of_algebraMap_eq (fun r ↦ (β.commutes r).symm)
  have : Algebra.IsPushout P A P' A' := isPushout_of_isScalarTower (R := R) (R' := R')
  have hfrom : ∀ m : ℤ, IsRelativelyPseudoCoherentFrom (R := R) K m →
      IsRelativelyPseudoCoherentFrom (R := R')
        ((derivedExtensionScalarsGeneral.{u, u, u} f).functor.obj K) m := fun m hK ↦
    (isPseudoCoherentFrom_polynomialPresentation_independent.{u, u, u} (R := R') _ m).1.1
      ⟨n, β, polynomialPresentationBaseChange_surjective n α hα,
        isPseudoCoherentFrom_restrictScalars_derivedExtensionScalars (P := P) (P' := P')
          (by exact torIndependent_polynomial_baseChange n α hTor) K m (hK n α hα)⟩
  exact ⟨hfrom, fun hK m ↦ hfrom m (hK m)⟩

end PseudoCoherence
