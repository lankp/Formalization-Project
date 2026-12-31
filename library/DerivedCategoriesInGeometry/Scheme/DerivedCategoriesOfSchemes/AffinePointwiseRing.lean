/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/AffinePointwiseRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePointwiseCriterion
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePointwiseLocalModel

/-!
# Pointwise base change over a pushout square of rings

Let `R → A → A'`, `R → R' → A'` be a pushout square of rings, `M` a complex of `A`-modules, `N` one
of `A'`-modules and `ψ₀ : A' ⊗_A M ⟶ N`. Suppose that for every prime of `A'` the base change map on
cohomology `H^n(M ⊗ᴸ_R R') ⊗_{A ⊗_R R'} A' ⟶ H^n(N)` of the square of local rings at `ψ₀`
(`RingTheory.TorIndependence.ringBaseChangeCohomologyMap`, [Stacks, Tag 0DJ7]) is invertible in
every degree. Then for every quasi-isomorphism `π : P ⟶ M` from a K-flat complex of `R`-modules the
map `R' ⊗_R P ⟶ N`, `1 ⊗ x ↦ ψ₀(1 ⊗ π x)`, is a quasi-isomorphism ([Stacks, Tag 0DJ8], (1) ⇒ (2),
for rings).

## Main results

* `RingTheory.TorIndependence.bijective_localizedModule_map_of_isIso_local`: the model map at one
  prime.
* `RingTheory.TorIndependence.quasiIso_of_bijective_localizedModule_map`: the conclusion from all
  primes.

## References

* [Stacks Project, Tag 0DJ7](https://stacks.math.columbia.edu/tag/0DJ7)
* [Stacks Project, Tag 0DJ8](https://stacks.math.columbia.edu/tag/0DJ8)
* [Stacks Project, Tag 00HN](https://stacks.math.columbia.edu/tag/00HN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct ChangeOfRings
open CochainComplex.DerivedExtensionScalars

universe u

namespace RingTheory.TorIndependence

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Every `R`-algebra `R'` is a quotient of a flat `R`-algebra `R₀`, and has a K-flat resolution
over `R₀`. -/
theorem exists_flat_surjective_kFlat_resolution (R R' : Type u) [CommRing R] [CommRing R']
    [Algebra R R'] :
    ∃ (R₀ : Type u) (_ : CommRing R₀) (_ : Algebra R R₀) (_ : Algebra R₀ R')
      (_ : IsScalarTower R R₀ R') (_ : Module.Flat R R₀) (F : CochainComplex (ModuleCat.{u} R₀) ℤ)
      (ε : F ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} R₀) 0).obj (ModuleCat.of R₀ R')),
      Function.Surjective (algebraMap R₀ R') ∧ F.KFlat ∧ QuasiIso ε := by
  let : Algebra (MvPolynomial R' R) R' :=
    (MvPolynomial.aeval (R := R) (fun x : R' ↦ x)).toRingHom.toAlgebra
  have : IsScalarTower R (MvPolynomial R' R) R' :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      ((MvPolynomial.aeval (R := R) (fun x : R' ↦ x)).commutes r).symm
  obtain ⟨F, ε, hF, -, hε, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u, u}
    ((CochainComplex.singleFunctor (ModuleCat.{u} (MvPolynomial R' R)) 0).obj
      (ModuleCat.of (MvPolynomial R' R) R'))
  exact ⟨MvPolynomial R' R, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, F, ε, fun x ↦ ⟨MvPolynomial.X x, MvPolynomial.aeval_X _ x⟩, hF, hε⟩

variable {R A R' A' R₀ : Type u}
  [CommRing R] [CommRing A] [CommRing R'] [CommRing A'] [CommRing R₀]
  [Algebra R A] [Algebra R R'] [Algebra R A'] [Algebra A A'] [Algebra R' A']
  [IsScalarTower R A A'] [IsScalarTower R R' A']
  [Algebra R R₀] [Algebra R₀ R'] [IsScalarTower R R₀ R'] [Module.Flat R R₀]

local notation "B₀" => A ⊗[R] R₀

/-- Let `q` be a prime of `A'` and `B` the localization of `A'` at `q`. If the base change map on
cohomology in degree `n` is invertible for a square `R₁ → A₁ → B`, `R₁ → R'₁ → B` of localizations,
then the cohomology of the model map in degree `n` becomes bijective after localization at `q`. -/
theorem bijective_localizedModule_map_of_isIso_local
    (hsurj : Function.Surjective (algebraMap R₀ R'))
    (hpush : Function.Bijective (baseChangeTensorRingMap (R := R) (A := A) (R' := R') (A' := A')))
    {F : CochainComplex (ModuleCat.{u} R₀) ℤ}
    (ε : F ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} R₀) 0).obj (ModuleCat.of R₀ R'))
    (hF : F.KFlat) [QuasiIso ε]
    (M : CochainComplex (ModuleCat.{u} A) ℤ) (N : CochainComplex (ModuleCat.{u} A') ℤ)
    (ψ₀ : ((ModuleCat.extendScalars (algebraMap A A')).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj M ⟶ N)
    (q : Ideal A') [q.IsPrime]
    (B R₁ A₁ R'₁ : Type u) [CommRing B] [CommRing R₁] [CommRing A₁] [CommRing R'₁]
    [Algebra A' B] [Algebra A B] [Algebra R B] [Algebra R' B] [IsScalarTower A A' B]
    [IsScalarTower R' A' B] [IsScalarTower R A B] [IsScalarTower R R' B]
    [IsLocalization.AtPrime B q]
    [Algebra R₁ A₁] [Algebra R₁ R'₁] [Algebra R₁ B] [Algebra A₁ B] [Algebra R'₁ B]
    [IsScalarTower R₁ A₁ B] [IsScalarTower R₁ R'₁ B]
    [Algebra R R₁] [Algebra A A₁] [Algebra R' R'₁] [Algebra R A₁] [Algebra R R'₁]
    [IsScalarTower R A A₁] [IsScalarTower R R₁ A₁] [IsScalarTower A A₁ B] [IsScalarTower R' R'₁ B]
    [IsScalarTower R R₁ R'₁] [IsScalarTower R R' R'₁]
    (U : Submonoid R) [IsLocalization U R₁] (W : Submonoid A) [IsLocalization W A₁]
    (V : Submonoid R') [IsLocalization V R'₁]
    (hloc₁ : letI := (baseChangeTensorRingMap (R := R₁) (A := A₁) (R' := R'₁) (A' := B)).toAlgebra
      ∃ S : Submonoid (A₁ ⊗[R₁] R'₁), IsLocalization S B)
    {M₁ : CochainComplex (ModuleCat.{u} A₁) ℤ}
    (eM : ((baseChangeFunctor A A₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj M ≅ M₁)
    {Z : CochainComplex (ModuleCat.{u} B) ℤ}
    (ζ : N ⟶ ((ModuleCat.restrictScalars (algebraMap A' B)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj Z)
    (hζ : ∀ i, IsLocalizedModule q.primeCompl (ζ.f i).hom)
    (α : ((ModuleCat.extendScalars (algebraMap A B)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj M ⟶ Z)
    (hα : ∀ i (m : M.X i), (α.f i).hom ((1 : B) ⊗ₜ[A,algebraMap A B] m) =
      (ζ.f i).hom ((ψ₀.f i).hom ((1 : A') ⊗ₜ[A,algebraMap A A'] m)))
    (α₁ : ((ModuleCat.extendScalars (algebraMap A₁ B)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj M₁ ⟶ Z)
    (hα₁ : ∀ i (m : M.X i), (α₁.f i).hom ((1 : B) ⊗ₜ[A₁,algebraMap A₁ B]
      (eM.hom.f i).hom ((1 : A₁) ⊗ₜ[A] m)) = (α.f i).hom ((1 : B) ⊗ₜ[A,algebraMap A B] m))
    (n : ℤ)
    (hiso : IsIso (ringBaseChangeCohomologyMap (R := R₁) (R' := R'₁) (DerivedCategory.Q.obj M₁)
      (DerivedCategory.Q.obj Z) (alphaH A₁ B M₁ ≫ DerivedCategory.Q.map α₁) n)) :
    Function.Bijective (LocalizedModule.map (q.comap (modelRingMap R A R' A' R₀)).primeCompl
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} B₀) n).map
        (DerivedCategory.Q.map (modelKappa (R := R) (A := A) (R' := R') (A' := A') (R₀ := R₀)
          ε M N ψ₀))).hom) :=
  bijective_localizedModule_map_of_isLocalizedModule (R := R) (A := A) (R' := R') (A' := A')
    (R₀ := R₀) ε n q B hsurj hpush M N ψ₀ Z ζ hζ α hα
    ((isIso_local_iff_isLocalizedModule_modelKappa U W V hsurj ε hF hloc₁ eM α α₁ hα₁ n).1 hiso)

/-- If the cohomology of the model map becomes bijective after localization at every prime of `A'`,
then the map `κ₀ : R' ⊗_R P ⟶ N`, `1 ⊗ x ↦ ψ₀(1 ⊗ π x)`, is a quasi-isomorphism. -/
theorem quasiIso_of_bijective_localizedModule_map
    (hsurj : Function.Surjective (algebraMap R₀ R'))
    (hpush : Function.Bijective (baseChangeTensorRingMap (R := R) (A := A) (R' := R') (A' := A')))
    {F : CochainComplex (ModuleCat.{u} R₀) ℤ}
    (ε : F ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} R₀) 0).obj (ModuleCat.of R₀ R'))
    (hF : F.KFlat) [QuasiIso ε]
    (M : CochainComplex (ModuleCat.{u} A) ℤ) (N : CochainComplex (ModuleCat.{u} A') ℤ)
    (ψ₀ : ((ModuleCat.extendScalars (algebraMap A A')).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj M ⟶ N)
    (h : ∀ (n : ℤ) (q : Ideal A') [q.IsPrime], Function.Bijective
      (LocalizedModule.map (q.comap (modelRingMap R A R' A' R₀)).primeCompl
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} B₀) n).map
          (DerivedCategory.Q.map (modelKappa (R := R) (A := A) (R' := R') (A' := A') (R₀ := R₀)
            ε M N ψ₀))).hom))
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (hP : P.KFlat)
    (π : P ⟶ ((ModuleCat.restrictScalars (algebraMap R A)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj M) [QuasiIso π]
    (κ₀ : ((ModuleCat.extendScalars (algebraMap R R')).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P ⟶
      ((ModuleCat.restrictScalars (algebraMap R' A')).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj N)
    (hκ : ∀ n (x : P.X n), (κ₀.f n).hom ((1 : R') ⊗ₜ[R,algebraMap R R'] x) =
      (ψ₀.f n).hom ((1 : A') ⊗ₜ[A,algebraMap A A'] (show M.X n from (π.f n).hom x))) :
    QuasiIso κ₀ :=
  quasiIso_of_bijective_cohomologyComparisonMap M N ψ₀ P hP π κ₀ hκ fun n ↦
    bijective_cohomologyComparisonMap_of_localizations ε hF n hsurj hpush M N ψ₀
      fun q _ ↦ h n q

section RingMaps

variable {R A R' B : Type u} [CommRing R] [CommRing A] [CommRing R'] [CommRing B]

/-- For a commutative square of ring maps `R → A → B`, `R → R' → B` and `ψ : K ⊗ᴸ_A B ⟶ E`: the base
change map on cohomology `H^n(K ⊗ᴸ_R R') ⊗_{A ⊗_R R'} B ⟶ H^n(E)` at `ψ` is invertible.  Reducible,
so that the results for algebras apply. -/
abbrev IsIsoBaseChange (r : R →+* A) (s : R →+* R') (a : A →+* B) (b : R' →+* B)
    (h : a.comp r = b.comp s) (K : DerivedCategory (ModuleCat.{u} A))
    (E : DerivedCategory (ModuleCat.{u} B))
    (ψ : (totalDerivedExtensionScalars.{u, u, u} a).functor.obj K ⟶ E) (n : ℤ) : Prop :=
  letI := r.toAlgebra
  letI := s.toAlgebra
  letI := (a.comp r).toAlgebra
  letI := a.toAlgebra
  letI := b.toAlgebra
  letI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R R' B := IsScalarTower.of_algebraMap_eq' h
  IsIso (ringBaseChangeCohomologyMap (R := R) (R' := R') K E ψ n)

/-- For a commutative square of ring maps `R → A → B`, `R → R' → B`: the ring `B` is a localization
of `A ⊗_R R'`.  Reducible, so that the results for algebras apply. -/
abbrev IsTensorLocalization (r : R →+* A) (s : R →+* R') (a : A →+* B) (b : R' →+* B)
    (h : a.comp r = b.comp s) : Prop :=
  letI := r.toAlgebra
  letI := s.toAlgebra
  letI := (a.comp r).toAlgebra
  letI := a.toAlgebra
  letI := b.toAlgebra
  letI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R R' B := IsScalarTower.of_algebraMap_eq' h
  letI := (baseChangeTensorRingMap (R := R) (A := A) (R' := R') (A' := B)).toAlgebra
  ∃ M : Submonoid (A ⊗[R] R'), IsLocalization M B

end RingMaps

end RingTheory.TorIndependence
