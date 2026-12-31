/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteLocallyFreeRank/FieldTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import SchemeTheory.Descent.FpqcAffine
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.AffineTarget
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.Field
public import Preliminaries.MoreOnAlgebra.FiniteLocallyFreeRank.Module
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.Field
public import Mathlib.RingTheory.Finiteness.Descent

/-!
# Finite locally free morphisms of a given rank to the spectrum of a ring

## Main definitions

* `DCAG.Morphisms.specSectionsAlgEquiv`: the global sections of `Spec A` for an `R`-algebra `A`.

## Main results

* `DCAG.Morphisms.isFiniteLocallyFreeOfRank_iff_module_of_specTarget`: an affine morphism `X ⟶ Spec
  R` is finite locally free of rank `d` if and only if `Γ(X, 𝒪_X)` is a finite locally free
  `R`-module of rank `d`.
* `DCAG.Morphisms.isFiniteLocallyFreeOfRank_specMap_iff_module`: the case `X = Spec A`.
* `DCAG.Morphisms.isFiniteLocallyFreeOfRank_iff_finrank_of_specTarget`: the case that `R` is a
  field.

## Implementation notes

The structure of `R`-algebra on `Γ(X, 𝒪_X)` is any one with the given structure map.

## References

* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits TensorProduct

universe u

namespace DCAG.Morphisms

/-- An affine morphism `X ⟶ Spec R` is finite locally free of rank `d` if and only if `Γ(X, 𝒪_X)` is
a finite locally free `R`-module of rank `d`. -/
theorem isFiniteLocallyFreeOfRank_iff_module_of_specTarget {R : CommRingCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ Spec R) [IsAffineHom f] (d : ℕ) [alg : Algebra ↑R ↑Γ(X, ⊤)]
    (halg : algebraMap ↑R ↑Γ(X, ⊤) = ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom) :
    IsFiniteLocallyFreeOfRank f d ↔ Module.IsFiniteLocallyFreeOfRank ↑R ↑Γ(X, ⊤) d := by
  have halg' : alg = ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom.toAlgebra :=
    Algebra.algebra_ext _ _ (DFunLike.congr_fun halg)
  subst halg'
  rw [isFiniteLocallyFreeOfRank_iff, and_iff_right (inferInstance : IsAffineHom f)]
  exact sheafOfModules_isFiniteLocallyFreeOfRank_iff_module f d

/-- For an `R`-algebra `A`, the global sections of `Spec A` as an `R`-algebra are `A`. -/
noncomputable def specSectionsAlgEquiv (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] :
    letI := ((Scheme.ΓSpecIso (.of R)).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap R A))).appTop).hom.toAlgebra
    ↑Γ(Spec (.of A), ⊤) ≃ₐ[R] A :=
  let p : Spec (.of A) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let _ : Algebra R ↑Γ(Spec (.of A), ⊤) :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫ p.appTop).hom.toAlgebra
  let eR : ↑Γ(Spec (.of R), ⊤) ≃+* R := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  let eA : ↑Γ(Spec (.of A), ⊤) ≃+* A := (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
  have hcomp : (algebraMap R A).comp eR.toRingHom = eA.toRingHom.comp p.appTop.hom :=
    congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap R A))).symm
  { __ := eA
    commutes' x := by
      change eA (p.appTop.hom (eR.symm x)) = algebraMap R A x
      have hx := congrArg (fun φ : ↑Γ(Spec (.of R), ⊤) →+* A ↦ φ (eR.symm x)) hcomp
      simpa [RingHom.comp_apply] using hx.symm }

/-- For an `R`-algebra `A`, the morphism `Spec A ⟶ Spec R` is finite locally free of rank `d` if and
only if `A` is a finite locally free `R`-module of rank `d`. -/
theorem isFiniteLocallyFreeOfRank_specMap_iff_module (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] (d : ℕ) :
    IsFiniteLocallyFreeOfRank (Spec.map (CommRingCat.ofHom (algebraMap R A))) d ↔
      Module.IsFiniteLocallyFreeOfRank R A d := by
  let p : Spec (.of A) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let _ : Algebra R ↑Γ(Spec (.of A), ⊤) :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫ p.appTop).hom.toAlgebra
  rw [isFiniteLocallyFreeOfRank_iff_module_of_specTarget p d rfl]
  exact ⟨fun h ↦ Module.IsFiniteLocallyFreeOfRank.of_linearEquiv
      (specSectionsAlgEquiv R A).toLinearEquiv h,
    fun h ↦ Module.IsFiniteLocallyFreeOfRank.of_linearEquiv
      (specSectionsAlgEquiv R A).symm.toLinearEquiv h⟩

/-- An affine morphism `X ⟶ Spec K` for a field `K` is finite locally free of rank `d` if and only
if `Γ(X, 𝒪_X)` has finite dimension `d` over `K`. -/
theorem isFiniteLocallyFreeOfRank_iff_finrank_of_specTarget {K : Type u} [Field K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [IsAffineHom f] (d : ℕ) [Algebra K ↑Γ(X, ⊤)]
    (halg : algebraMap K ↑Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom) :
    IsFiniteLocallyFreeOfRank f d ↔
      (Module.Finite K ↑Γ(X, ⊤) ∧ Module.finrank K ↑Γ(X, ⊤) = d) :=
  (isFiniteLocallyFreeOfRank_iff_module_of_specTarget f d halg).trans
    (Module.isFiniteLocallyFreeOfRank_iff_finrank_eq _ d)

end DCAG.Morphisms

end
