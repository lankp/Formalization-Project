/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteLocallyFree/RankSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import Preliminaries.CommutativeAlgebra.FiniteLocallyFree.Module
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Restriction
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.Sheaf
public import SchemeTheory.Divisors.Meromorphic.AffineSections
public import Preliminaries.MoreOnAlgebra.PicardUFD.Affine

/-!
# Sections of a finite locally free sheaf on an affine open

The sections of a quasi-coherent finite locally free sheaf of modules over an affine open `U` form a
finite projective module over `Γ(X, U)`. If the sheaf has rank `d`, this module has rank `d` at
every prime.

## Main results

* `AlgebraicGeometry.SheafOfModules.module_finite_and_projective_sections`: the sections over an
  affine open are finite and projective.
* `AlgebraicGeometry.SheafOfModules.rankAtStalk_sections`: their rank.

## References

* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
* [Stacks Project, Tag 00NW](https://stacks.math.columbia.edu/tag/00NW)
* [Stacks Project, Tag 05JM](https://stacks.math.columbia.edu/tag/05JM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry

/-- The global sections of a quasi-coherent sheaf of modules on `Spec R` that is pointwise finite
locally free form a finite projective `R`-module. -/
theorem moduleSpecΓ_finite_and_projective_of_isFiniteLocallyFree
    {R : Type u} [CommRing R] (F : (Spec (CommRingCat.of R)).Modules)
    [F.IsQuasicoherent] (hF : Scheme.Modules.IsFiniteLocallyFree F) :
    Module.Finite R (AlgebraicGeometry.moduleSpecΓFunctor.obj F) ∧
      Module.Projective R (AlgebraicGeometry.moduleSpecΓFunctor.obj F) := by
  let M := AlgebraicGeometry.moduleSpecΓFunctor.obj F
  have hfrom : IsIso (F.fromTildeΓ) :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R := CommRingCat.of R) F
  let e : AlgebraicGeometry.tilde (R := CommRingCat.of R)
      (ModuleCat.of R (AlgebraicGeometry.moduleSpecΓFunctor.obj F)) ≅ F :=
    @asIso _ _ _ _ F.fromTildeΓ hfrom
  have htilde : (AlgebraicGeometry.tilde (R := CommRingCat.of R)
      (ModuleCat.of R (AlgebraicGeometry.moduleSpecΓFunctor.obj F))).IsFiniteLocallyFree := by
    intro x
    obtain ⟨U, hx, I, hI, ⟨eU⟩⟩ := hF x
    exact ⟨U, hx, I, hI, ⟨(Scheme.Modules.restrictFunctor (Scheme.Opens.ι U)).mapIso e ≪≫ eU⟩⟩
  exact Module.finite_and_projective_of_isFiniteLocallyFree
    ((AlgebraicGeometry.isFiniteLocallyFree_tilde_iff R M).mp htilde)

end AlgebraicGeometry

namespace AlgebraicGeometry.SheafOfModules

/-- The sections over an affine open of a quasi-coherent finite locally free sheaf of modules
form a finite projective module over the ring of functions on that open. -/
theorem module_finite_and_projective_sections {X : Scheme.{u}} (F : X.Modules)
    [F.IsQuasicoherent] [IsFiniteLocallyFree.{u, u, u} F] (U : X.affineOpens) :
    Module.Finite Γ(X, U.1) Γ(F, U.1) ∧ Module.Projective Γ(X, U.1) Γ(F, U.1) := by
  have : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  let G := F.restrict U.2.fromSpec
  have hG : Scheme.Modules.IsFiniteLocallyFree G :=
    Scheme.Modules.IsFiniteLocallyFree.restrict U.2.fromSpec
      ((Scheme.Modules.isFiniteLocallyFree_iff F).mpr inferInstance)
  obtain ⟨h₁, h₂⟩ := moduleSpecΓ_finite_and_projective_of_isFiniteLocallyFree G hG
  have : Module.Finite Γ(X, U.1) Γ(G, ⊤) := h₁
  have : Module.Projective Γ(X, U.1) Γ(G, ⊤) := h₂
  have e := affineSectionsLinearEquiv F U.2
  exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩

/-- The sections over an affine open of a quasi-coherent sheaf of modules that is finite locally
free of rank `d` form a module of rank `d` at every prime. -/
theorem rankAtStalk_sections {X : Scheme.{u}} (F : X.Modules)
    [F.IsQuasicoherent] (d : ℕ) [IsFiniteLocallyFreeOfRank.{u, u, u} F d]
    (U : X.affineOpens) :
    ∀ p : PrimeSpectrum Γ(X, U.1), Module.rankAtStalk Γ(F, U.1) p = d := by
  have : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  let G := F.restrict U.2.fromSpec
  have hG : Scheme.Modules.IsFiniteLocallyFreeOfRank G d :=
    Scheme.Modules.IsFiniteLocallyFreeOfRank.restrict U.2.fromSpec
      (Scheme.Modules.isFiniteLocallyFreeOfRank_of_sheafOfModules F d inferInstance)
  have hfrom : IsIso G.fromTildeΓ :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R := CommRingCat.of Γ(X, U.1)) G
  have hM : Module.IsFiniteLocallyFreeOfRank Γ(X, U.1) (moduleSpecΓFunctor.obj G) d :=
    (AlgebraicGeometry.isFiniteLocallyFreeOfRank_tilde_iff _ _ d).mp
      (Scheme.Modules.IsFiniteLocallyFreeOfRank.of_iso (@asIso _ _ _ _ _ hfrom).symm hG)
  exact fun p ↦
    (congrFun (Module.rankAtStalk_eq_of_equiv (affineSectionsLinearEquiv F U.2)) p).symm.trans
      (Module.rankAtStalk_eq_of_isFiniteLocallyFreeOfRank d hM p)

end AlgebraicGeometry.SheafOfModules

end
