/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteLocallyFreeRank/AffineTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.RingTheory.Localization.Free
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.SpecTarget
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.LocalAtTarget
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.Field
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic

/-!
# Finite locally free morphisms of a given rank to an affine scheme

## Main results

* `DCAG.Morphisms.isFiniteLocallyFreeOfRank_iff_module_of_isAffine`: an affine morphism `X ⟶ S` to
  an affine scheme is finite locally free of rank `d` if and only if `Γ(X, 𝒪_X)` is a finite locally
  free `Γ(S, 𝒪_S)`-module of rank `d`.
* `AlgebraicGeometry.finite_and_finrank_sections_of_isFiniteLocallyFreeOfRank`: over a field, `Γ(X,
  𝒪_X)` is a vector space of dimension `d`.

## References

* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Morphisms

/-- For an affine morphism `X ⟶ Spec R`, the direct image of the structure sheaf is finite locally
free of rank `d` if and only if `Γ(X, 𝒪_X)` is a finite locally free `R`-module of rank `d`. -/
theorem sheafOfModules_isFiniteLocallyFreeOfRank_iff_module {R : CommRingCat.{u}}
    {X : Scheme.{u}} (f : X ⟶ Spec R) [IsAffineHom f] (d : ℕ) :
    letI := ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom.toAlgebra
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (pushforwardStructureSheaf f) d ↔
      Module.IsFiniteLocallyFreeOfRank ↑R ↑Γ(X, ⊤) d := by
  let : Algebra ↑R ↑Γ(X, ⊤) := ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom.toAlgebra
  let M : (Spec R).Modules := pushforwardStructureSheaf f
  have hqc : M.IsQuasicoherent := by
    have := DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit X
    exact DCAG.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom f _
  have : IsIso (Scheme.Modules.fromTildeΓ (R := R) M) :=
    (isQuasicoherent_iff_isIso_fromTildeΓ M).mp hqc
  let e : M ≅ AlgebraicGeometry.tilde (moduleSpecΓFunctor.obj M) :=
    (asIso (Scheme.Modules.fromTildeΓ (R := R) M)).symm
  exact ((Scheme.Modules.isFiniteLocallyFreeOfRank_iff M d).symm.trans
    ⟨.of_iso e, .of_iso e.symm⟩).trans
    (AlgebraicGeometry.isFiniteLocallyFreeOfRank_tilde_iff ↑R ↑(moduleSpecΓFunctor.obj M) d)

/-- An affine morphism `X ⟶ S` to an affine scheme is finite locally free of rank `d` if and only if
`Γ(X, 𝒪_X)` is a finite locally free `Γ(S, 𝒪_S)`-module of rank `d`. -/
theorem isFiniteLocallyFreeOfRank_iff_module_of_isAffine {X S : Scheme.{u}} [IsAffine S]
    (f : X ⟶ S) [IsAffineHom f] (d : ℕ) [alg : Algebra ↑Γ(S, ⊤) ↑Γ(X, ⊤)]
    (halg : algebraMap ↑Γ(S, ⊤) ↑Γ(X, ⊤) = f.appTop.hom) :
    IsFiniteLocallyFreeOfRank f d ↔
      Module.IsFiniteLocallyFreeOfRank ↑Γ(S, ⊤) ↑Γ(X, ⊤) d := by
  have hφ : (Scheme.ΓSpecIso Γ(S, ⊤)).inv ≫ (f ≫ S.isoSpec.hom).appTop = f.appTop := by
    simp only [Scheme.Hom.comp_appTop, Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop,
      Iso.inv_hom_id_assoc]
  obtain rfl : alg =
      ((Scheme.ΓSpecIso Γ(S, ⊤)).inv ≫ (f ≫ S.isoSpec.hom).appTop).hom.toAlgebra := by
    refine Algebra.algebra_ext _ _ fun r ↦ ?_
    rw [hφ]
    exact DFunLike.congr_fun halg r
  have h1 : IsFiniteLocallyFreeOfRank (f ≫ S.isoSpec.hom) d ↔ IsFiniteLocallyFreeOfRank f d :=
    (IsFiniteLocallyFreeOfRank.property d).cancel_right_of_respectsIso f S.isoSpec.hom
  rw [← h1, isFiniteLocallyFreeOfRank_iff, and_iff_right (inferInstance : IsAffineHom _)]
  exact sheafOfModules_isFiniteLocallyFreeOfRank_iff_module (f ≫ S.isoSpec.hom) d

end DCAG.Morphisms

namespace AlgebraicGeometry

/-- The global sections of a scheme finite locally free of rank `r` over a field `k` form a
`k`-vector space of dimension `r`. -/
theorem finite_and_finrank_sections_of_isFiniteLocallyFreeOfRank {k : Type u} [Field k]
    {Z : Scheme.{u}} (p : Z ⟶ Spec (.of k)) (r : ℕ)
    [h : DCAG.Morphisms.IsFiniteLocallyFreeOfRank p r] :
    letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom.toAlgebra
    Module.Finite k Γ(Z, ⊤) ∧ Module.finrank k Γ(Z, ⊤) = r := by
  let : Algebra k Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom.toAlgebra
  have : IsAffineHom p := h.toIsAffineHom
  exact Module.IsFiniteLocallyFreeOfRank.finite_and_finrank_eq
    ((DCAG.Morphisms.sheafOfModules_isFiniteLocallyFreeOfRank_iff_module p r).mp
      h.toIsFiniteLocallyFreeOfRank)

end AlgebraicGeometry

end
