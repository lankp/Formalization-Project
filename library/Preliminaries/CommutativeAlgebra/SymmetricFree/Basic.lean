/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SymmetricFree/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Preliminaries.CommutativeAlgebra.SymmetricPower.MonomialBasis
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Sectionwise

/-!
# Symmetric powers of a free presheaf of modules

Let `Q` be a presheaf of modules whose sections have bases with one index set that the restriction
maps respect. Then the presheaf of the symmetric powers of degree `n` has the same property, with
the monomials of degree `n` as index set.

## Main definitions

* `DCAG.SymmetricFree.SectionwiseBasis Q I`: such bases of the sections of `Q`.
* `DCAG.SymmetricFree.SectionwiseBasis.isoFreeObj`: the isomorphism of `Q` with the free presheaf on
  `I`.
* `DCAG.SymmetricFree.SectionwiseBasis.symPowInt`: the bases of the symmetric powers.

## Main results

* `DCAG.SymmetricFree.repr_mapₛₗ`: coordinates along a semilinear map that respects bases.
* `DCAG.SymmetricFree.equivMvPolynomial_mapₛₗ`: `SymmetricAlgebra.equivMvPolynomial` is natural in
  the ring.
* `DCAG.SymmetricFree.symMapₛₗ_basisSymmetricPower`, `repr_symMapₛₗ`: the bases of the symmetric
  powers are compatible with semilinear maps.

## References

* [Stacks Project, Tag 00DN](https://stacks.math.columbia.edu/tag/00DN)
* [Stacks Project, Tag 01CJ](https://stacks.math.columbia.edu/tag/01CJ)
* [Stacks Project, Tag 01CK](https://stacks.math.columbia.edu/tag/01CK)
-/

@[expose] public section

open CategoryTheory Opposite Module PresheafOfModules

universe v u w

namespace DCAG.SymmetricFree

/-! ### Coordinates along a ring homomorphism -/

section Coordinates

variable {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
  {M : Type*} [AddCommMonoid M] [Module R M] {N : Type*} [AddCommMonoid N] [Module S N]
  {κ : Type*}

/-- A semilinear map matching two bases index by index transports coordinates along the ring
homomorphism. -/
theorem repr_mapₛₗ (u : M →ₛₗ[φ] N) (b : Basis κ R M) (c : Basis κ S N)
    (h : ∀ i, u (b i) = c i) (m : M) :
    c.repr (u m) = Finsupp.mapRange φ (map_zero φ) (b.repr m) :=
  congrArg (fun g : M →ₛₗ[φ] (κ →₀ S) ↦ g m)
    (b.ext (f₁ := c.repr.toLinearMap.comp u)
      (f₂ := (Finsupp.mapRange.linearMap φ.toSemilinearMap).comp b.repr.toLinearMap)
      fun i ↦ by simp [h i])

end Coordinates

/-! ### Naturality of the monomial basis of a symmetric power -/

section Monomials

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
  {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module S N]
  {κ : Type*}

/-- `SymmetricAlgebra.equivMvPolynomial` on a degree-one generator is the linear form the basis
gives, read in the variables of the polynomial ring. -/
theorem equivMvPolynomial_ι (b : Basis κ R M) (m : M) :
    SymmetricAlgebra.equivMvPolynomial b (SymmetricAlgebra.ι R M m) =
      b.constr R (MvPolynomial.X (R := R)) m := by
  simp [SymmetricAlgebra.equivMvPolynomial]

/-- A `φ`-semilinear map matching two bases index by index induces, on the symmetric algebras, the
coefficientwise map `MvPolynomial.map φ` of the polynomial rings on that index set. -/
theorem equivMvPolynomial_mapₛₗ (u : M →ₛₗ[φ] N) (b : Basis κ R M) (c : Basis κ S N)
    (h : ∀ i, u (b i) = c i) (x : SymmetricAlgebra R M) :
    SymmetricAlgebra.equivMvPolynomial c (SymmetricAlgebra.mapₛₗ φ u x) =
      MvPolynomial.map φ (SymmetricAlgebra.equivMvPolynomial b x) := by
  have key : (SymmetricAlgebra.equivMvPolynomial c).toAlgHom.toRingHom.comp
        (SymmetricAlgebra.mapₛₗ φ u) =
      (MvPolynomial.map φ).comp
        (SymmetricAlgebra.equivMvPolynomial b).toAlgHom.toRingHom := by
    refine SymmetricAlgebra.ringHom_ext (fun r ↦ by simp) fun m ↦ ?_
    simp only [RingHom.comp_apply, SymmetricAlgebra.mapₛₗ_ι]
    change SymmetricAlgebra.equivMvPolynomial c (SymmetricAlgebra.ι S N (u m)) =
      MvPolynomial.map φ (SymmetricAlgebra.equivMvPolynomial b (SymmetricAlgebra.ι R M m))
    rw [equivMvPolynomial_ι, equivMvPolynomial_ι, Basis.constr_apply, Basis.constr_apply,
      repr_mapₛₗ φ u b c h m, Finsupp.sum_mapRange_index (fun a ↦ by simp),
      Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [MvPolynomial.smul_eq_C_mul]
  exact congrFun (congrArg (fun g : SymmetricAlgebra R M →+* MvPolynomial κ S ↦ g.toFun) key) x

/-- The coordinates of a local section of a symmetric power in the monomial basis are the
coefficients of the corresponding polynomial. -/
theorem basisSymmetricPower_repr_apply (b : Basis κ R M) (n : ℕ)
    (x : SymPow.symmetricPower n R M) (d : {d : κ →₀ ℕ | Finsupp.degree d = n}) :
    (SymPow.basisSymmetricPower b n).repr x d =
      (SymmetricAlgebra.equivMvPolynomial b (x : SymmetricAlgebra R M)).coeff
        (d : κ →₀ ℕ) := by
  simp [SymPow.basisSymmetricPower, MvPolynomial.basisHomogeneousSubmodule,
    MvPolynomial.homogeneousSubmoduleEquivFinsupp,
    SymPow.coe_symmetricPowerEquivHomogeneousSubmodule_apply]

/-- Base change of a symmetric power transports monomial coordinates along the ring homomorphism. -/
theorem repr_symMapₛₗ (u : M →ₛₗ[φ] N) (b : Basis κ R M) (c : Basis κ S N)
    (h : ∀ i, u (b i) = c i) (n : ℕ) (x : SymPow.symmetricPower n R M) :
    (SymPow.basisSymmetricPower c n).repr (SymPow.symMapₛₗ n φ u x) =
      Finsupp.mapRange φ (map_zero φ) ((SymPow.basisSymmetricPower b n).repr x) := by
  ext d
  rw [Finsupp.mapRange_apply, basisSymmetricPower_repr_apply, basisSymmetricPower_repr_apply,
    SymPow.symMapₛₗ_coe, equivMvPolynomial_mapₛₗ φ u b c h, MvPolynomial.coeff_map]

/-- Let a semilinear map respect the bases of two modules. Then the induced map of symmetric powers
respects the bases of the monomials. -/
theorem symMapₛₗ_basisSymmetricPower (u : M →ₛₗ[φ] N) (b : Basis κ R M) (c : Basis κ S N)
    (h : ∀ i, u (b i) = c i) (n : ℕ) (d : {d : κ →₀ ℕ | Finsupp.degree d = n}) :
    SymPow.symMapₛₗ n φ u (SymPow.basisSymmetricPower b n d) =
      SymPow.basisSymmetricPower c n d :=
  (SymPow.basisSymmetricPower c n).repr.injective (by
    rw [repr_symMapₛₗ φ u b c h, Basis.repr_self, Basis.repr_self, Finsupp.mapRange_single,
      map_one])

end Monomials

/-! ### Presheaves of modules with a basis compatible with restriction -/

section Sectionwise

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{w}}

/-- The restriction maps of the free presheaf of modules on a constant presheaf of types fix the
tautological basis of its sections. -/
theorem freeObj_const_restrictₛₗ_single (I : Type w) {X Y : Cᵒᵖ} (f : X ⟶ Y) (i : I)
    (r : R.obj X) :
    (freeObj (R := R) ((Functor.const Cᵒᵖ).obj I)).restrictₛₗ f (Finsupp.single i r) =
      Finsupp.single i ((R.map f).hom r) := by
  change (Finsupp.single i r).sum
      (fun j c ↦ (R.map f).hom c • (Finsupp.single j 1 : I →₀ R.obj Y)) =
    Finsupp.single i ((R.map f).hom r)
  rw [Finsupp.sum_single_index (by simp)]
  simp [Finsupp.smul_single]

/-- Bases of the sections of a presheaf of modules, with one index set, that the restriction maps
respect. -/
structure SectionwiseBasis (Q : PresheafOfModules.{w} R) (I : Type w) where
  /-- the basis of the sections over each object of the site -/
  basis (X : Cᵒᵖ) : Basis I (R.obj X) (Q.obj X)
  /-- the bases are matched index by index by the restriction maps -/
  restrictₛₗ_basis {X Y : Cᵒᵖ} (f : X ⟶ Y) (i : I) :
    Q.restrictₛₗ f (basis X i) = basis Y i

namespace SectionwiseBasis

variable {Q : PresheafOfModules.{w} R} {I : Type w} (hQ : SectionwiseBasis Q I)

/-- A presheaf of modules with a `DCAG.SymmetricFree.SectionwiseBasis` indexed by `I` is the free
presheaf of modules on the constant presheaf of types `I`. -/
noncomputable def isoFreeObj : Q ≅ freeObj ((Functor.const Cᵒᵖ).obj I) :=
  isoMk (fun X ↦ (hQ.basis X).repr.toModuleIso) fun {X Y} f ↦
    ModuleCat.hom_ext (Basis.ext (b := hQ.basis X) fun i ↦ by
      change (hQ.basis Y).repr (Q.restrictₛₗ f (hQ.basis X i)) =
        (freeObj (R := R) ((Functor.const Cᵒᵖ).obj I)).restrictₛₗ f
          ((hQ.basis X).repr (hQ.basis X i))
      rw [hQ.restrictₛₗ_basis f i, Basis.repr_self, Basis.repr_self,
        freeObj_const_restrictₛₗ_single, map_one])

end SectionwiseBasis

/-- The free presheaf of modules on a constant presheaf of types has the tautological
`DCAG.SymmetricFree.SectionwiseBasis`. -/
noncomputable def freeObjSectionwiseBasis (I : Type w) :
    SectionwiseBasis (freeObj (R := R) ((Functor.const Cᵒᵖ).obj I)) I where
  basis _ := Finsupp.basisSingleOne
  restrictₛₗ_basis f i := by
    change (freeObj (R := R) ((Functor.const Cᵒᵖ).obj I)).restrictₛₗ f (Finsupp.single i 1) =
      Finsupp.single i 1
    rw [freeObj_const_restrictₛₗ_single, map_one]

end Sectionwise

/-! ### The sectionwise symmetric powers of a free presheaf of modules -/

section Symmetric

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  {Q : PresheafOfModules.{w} (O ⋙ forget₂ _ RingCat)} {I : Type w}

/-- Let the sections of a presheaf of modules be free on a fixed index set, compatibly with
restriction. Then the sections of its symmetric powers are free on the monomials of degree `n` in
that index set. -/
noncomputable def SectionwiseBasis.symPowInt (hQ : SectionwiseBasis Q I) (n : ℕ) :
    SectionwiseBasis (PresheafOfModules.symPowInt.{v, u, w, w} (n : ℤ) Q)
      {d : I →₀ ℕ | Finsupp.degree d = n} where
  basis X := SymPow.basisSymmetricPower (hQ.basis X) n
  restrictₛₗ_basis {X Y} f d :=
    Subtype.ext (congrArg Subtype.val
      (symMapₛₗ_basisSymmetricPower ((O ⋙ forget₂ _ RingCat).map f).hom (Q.restrictₛₗ f)
        (hQ.basis X) (hQ.basis Y) (hQ.restrictₛₗ_basis f) n d))

end Symmetric

end DCAG.SymmetricFree
