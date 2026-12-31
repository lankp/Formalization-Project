/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DegreeZeroCohomology
public import SchemeTheory.CohomologyOfSchemes.LerayDegeneration
public import SchemeTheory.Schemes.ModuleGlobalSections
public import SchemeTheory.Schemes.ResidueField
public import SchemeTheory.Varieties.ClosedPointFinrank

/-!
# Global sections of a module supported at a closed point

For a closed point $x$ of a scheme $X$ with closed immersion
$i_x \colon \operatorname{Spec}(\kappa(x)) \to X$ and a $\kappa(x)$-vector space $V$, the Leray
spectral sequence of $i_x$ gives $H^0(X, (i_x)_*\widetilde{V}) \cong V$.

## Main results

* `AlgebraicGeometry.nonempty_iso_rightDerived_zero_pushforward_tilde`: the isomorphism.

## References

* [Stacks, Tags 01F2, 01XC, 01HV]
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (x : X)

/-- For a closed point $x$ of a scheme $X$ with closed immersion
$i_x \colon \operatorname{Spec}(\kappa(x)) \to X$ and a $\kappa(x)$-vector space $V$, there is an
isomorphism $H^0(X, (i_x)_*\widetilde{V}) \cong H^0(\operatorname{Spec}(\kappa(x)), \widetilde{V})
\cong V$ of $\Gamma(X, \mathcal{O}_X)$-modules, the ring $\Gamma(X, \mathcal{O}_X)$ acting on $V$
through evaluation at $x$: the Leray spectral sequence of the affine morphism $i_x$ degenerates
(`nonempty_iso_rightDerived_pushforward_of_isAffineHom`). -/
theorem nonempty_iso_rightDerived_zero_pushforward_tilde (hx : IsClosed ({x} : Set X))
    (V : ModuleCat.{u} (X.residueField x)) :
    Nonempty (((moduleGlobalSections X).rightDerived 0).obj
        ((Scheme.Modules.pushforward (X.fromSpecResidueField x)).obj
          ((tilde.functor (X.residueField x)).obj V)) ≅
      (ModuleCat.restrictScalars (X.Γevaluation x).hom).obj V) := by
  have := Scheme.isClosedImmersion_fromSpecResidueField hx
  let N := (tilde.functor (X.residueField x)).obj V
  have : N.IsQuasicoherent := inferInstanceAs (tilde V).IsQuasicoherent
  obtain ⟨e⟩ := nonempty_iso_rightDerived_pushforward_of_isAffineHom (X.fromSpecResidueField x) N 0
  have h : (X.fromSpecResidueField x).appTop.hom =
      ((Scheme.ΓSpecIso (X.residueField x)).inv ≫ Scheme.Hom.appTop
        (𝟙 (Spec (X.residueField x)))).hom.comp (X.Γevaluation x).hom := by
    have h1 := congrArg Scheme.Hom.appTop (Scheme.fromSpecResidueField_toSpecΓ x)
    rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop] at h1
    have h2 : (X.fromSpecResidueField x).appTop =
        X.Γevaluation x ≫ (Scheme.ΓSpecIso (X.residueField x)).inv := by
      rw [Iso.eq_comp_inv, ← cancel_epi (Scheme.ΓSpecIso Γ(X, ⊤)).hom, ← Category.assoc, h1,
        Scheme.ΓSpecIso_naturality]
    rw [h2, Scheme.Hom.id_appTop, Category.comp_id, CommRingCat.hom_comp]
  exact ⟨e.symm ≪≫ (ModuleCat.restrictScalars _).mapIso
      ((moduleGlobalSections (Spec (X.residueField x))).rightDerivedZeroIsoSelf.app N) ≪≫
    ModuleCat.restrictScalarsComp'App _ _ _ h _ ≪≫
    (ModuleCat.restrictScalars (X.Γevaluation x).hom).mapIso
      ((tildeCompGlobalSectionsOverIso (X.residueField x)).app V)⟩

end AlgebraicGeometry
