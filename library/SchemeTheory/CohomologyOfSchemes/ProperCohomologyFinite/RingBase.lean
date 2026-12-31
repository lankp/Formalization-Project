/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperCohomologyFinite/RingBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.Basic

/-!
# Coherence of higher direct images from finiteness of cohomology over a ring

Let `A` be a Noetherian ring, `f : X ⟶ Spec A` quasi-compact and quasi-separated and `F` a
quasi-coherent module on `X`.

## Main results

* `ProperCohomologyFinite.isCoherent_rightDerived_of_moduleFinite_cohomology_ringBase`: if `Hⁿ(X,
  F)` is a finite module over `A`, then `Rⁿ f_* F` is coherent.

## References

* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.CoherentTFAE
open DCAG.AlgebraicGeometry.FiniteDirectImageCoherent
open DCAG.Cohomology.AffineBase

universe u

namespace DCAG.AlgebraicGeometry.ProperCohomologyFinite

attribute [local instance] HasDerivedCategory.standard

/-! ### Transport of finiteness along an arbitrary ring map -/

/-- Let `ψ : R → A` be a homomorphism of rings.  An `A`-module which is finite over `R` is finite
over `A`. -/
theorem moduleFinite_of_compHom {R A : Type u} [CommRing R] [CommRing A] (ψ : R →+* A)
    (M : Type u) [AddCommGroup M] [Module A M]
    (h : @Module.Finite R M _ _ (Module.compHom M ψ)) : Module.Finite A M := by
  let _ : Module R M := Module.compHom M ψ
  let _ : Algebra R A := ψ.toAlgebra
  have : IsScalarTower R A M := ⟨fun x a m => by
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    exact mul_smul (ψ x) a m⟩
  have := h
  exact Module.Finite.of_restrictScalars_finite R A M

/-! ### [Stacks, Tag 02O6] over a ring base -/

variable (A : Type u) [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
  [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.QuasiSeparated f]

/-- Let `A` be a Noetherian ring and `f : X ⟶ Spec A` quasi-compact and quasi-separated.  If `Hⁿ(X,
F)` is a finite module over `A`, then `Rⁿ f_* F` is coherent. -/
theorem isCoherent_rightDerived_of_moduleFinite_cohomology_ringBase [IsNoetherianRing A]
    (F : X.Modules) [F.IsQuasicoherent] (n : ℕ)
    (h : Module.Finite A
      ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom).obj
        (((moduleGlobalSections X).rightDerived n).obj F))) :
    (((Scheme.Modules.pushforward f).rightDerived n).obj F).IsCoherent :=
  isCoherent_of_moduleFinite_cohomology f F n
    (moduleFinite_of_compHom (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
      ((ModuleCat.restrictScalars f.appTop.hom).obj
        (((moduleGlobalSections X).rightDerived n).obj F)) h)

end DCAG.AlgebraicGeometry.ProperCohomologyFinite

end
