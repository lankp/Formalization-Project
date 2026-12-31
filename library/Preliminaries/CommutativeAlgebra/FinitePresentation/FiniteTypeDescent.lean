/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/FinitePresentation/FiniteTypeDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.TensorProduct.Quotient
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Descent of the fibres of a finite type algebra

Let `A → B` be of finite type and let `L` be a Noetherian `A`-algebra. There are a subring `A₀ ⊆ A`
of finite type over `ℤ` and an `A₀`-algebra `B₀` of finite type with `B ⊗_A L = B₀ ⊗_{A₀} L`, and
one `A₀` serves two such algebras `L`.

## Main definitions

* `Ideal.residueFieldAlgebra`: the extension `κ(𝔭) → κ(𝔭')` of residue fields along a ring map, as
  an algebra.
-/

@[expose] public section

open scoped TensorProduct

universe u

attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

/-!
### Base change of a quotient
-/

/-- The scalar tower `A → A[X] ⧸ I → L[X] ⧸ I · L[X]`. -/
theorem isScalarTower_quotient_mvPolynomial (A L : Type*) [CommRing A] [CommRing L]
    [Algebra A L] {σ : Type*} (I : Ideal (MvPolynomial σ A)) :
    IsScalarTower A (MvPolynomial σ A ⧸ I)
      (MvPolynomial σ L ⧸ I.map (algebraMap (MvPolynomial σ A) (MvPolynomial σ L))) :=
  IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply A (MvPolynomial σ A) (MvPolynomial σ A ⧸ I),
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_quotient_map_quotient,
      IsScalarTower.algebraMap_apply A (MvPolynomial σ L)
        (MvPolynomial σ L ⧸ I.map (algebraMap (MvPolynomial σ A) (MvPolynomial σ L))),
      Ideal.Quotient.algebraMap_eq]
    congr 1
    simp [← MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_apply A L (MvPolynomial σ L)]

attribute [local instance] isScalarTower_quotient_mvPolynomial

/-!
### The descent of a presentation to a subalgebra of finite type over `ℤ`
-/

/-!
### Comparison of the fibres
-/

/-!
### Residue field extensions
-/

/-- The residue field extension `κ(𝔭) → κ(𝔭')` induced by a ring map `R → R'` at a prime `𝔭'` of
`R'` and the prime `𝔭` of `R` it lies over. -/
noncomputable abbrev Ideal.residueFieldAlgebra {R R' : Type*} [CommRing R] [CommRing R']
    [Algebra R R'] (p : Ideal R) [p.IsPrime] (p' : Ideal R') [p'.IsPrime] [p'.LiesOver p] :
    Algebra p.ResidueField p'.ResidueField :=
  (Ideal.ResidueField.map p p' (algebraMap R R') (Ideal.over_def p' p)).toAlgebra

attribute [local instance] Ideal.residueFieldAlgebra

/-- The residue field extension `κ(𝔭) → κ(𝔭')` is a map of `R`-algebras. -/
theorem Ideal.isScalarTower_residueField {R R' : Type*} [CommRing R] [CommRing R']
    [Algebra R R'] (p : Ideal R) [p.IsPrime] (p' : Ideal R') [p'.IsPrime] [p'.LiesOver p] :
    IsScalarTower R p.ResidueField p'.ResidueField :=
  .of_algebraMap_eq fun x ↦ by
    simp [RingHom.algebraMap_toAlgebra, IsScalarTower.algebraMap_apply R R' p'.ResidueField]

/-!
### Descent along a faithfully flat map
-/
