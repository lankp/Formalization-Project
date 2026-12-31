/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/NumericalIntersections/ChowDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import SchemeTheory.Divisors.RegularSectionCorrespondence

/-!
# An effective Cartier divisor as a zero scheme

## Main results

* `AlgebraicGeometry.isInvertible_sheaf_of_presheaf`: the invertibility of a module on a scheme, at
  the presheaf spelling, re-read at the sheaf spelling the cap products are stated with.
* `AlgebraicGeometry.exists_isRegularSection_zeroScheme_eq`: the image of the canonical section
  `1_D` of `𝒪_Z(D)` under an isomorphism `𝒪_Z(D) ≅ M` is a regular section of `M` whose zero scheme
  is `D` ([Stacks, Tag 01X0]).

## References

* [Stacks Project, Tag 01X0](https://stacks.math.columbia.edu/tag/01X0)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The invertibility of a module on a scheme, at the presheaf spelling, re-read at the sheaf
spelling the cap products are stated with. -/
theorem isInvertible_sheaf_of_presheaf {X : Scheme.{u}} (L : X.Modules)
    [h : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := h

attribute [local instance] isInvertible_sheaf_of_presheaf

section Divisor

open Opposite

/-- The image of the canonical section `1_D` of `𝒪_Z(D)` under an isomorphism `𝒪_Z(D) ≅ M` is a
regular section of `M` whose zero scheme is `D` ([Stacks, Tag 01X0]). -/
theorem exists_isRegularSection_zeroScheme_eq {Z : Scheme.{u}} (D : Z.IdealSheafData)
    [DCAG.Divisors.IsEffectiveCartierDivisor D] (M : Z.Modules)
    [DCAG.SheafOfModules.IsInvertible Z.sheaf.obj Z.ringCatSheaf.property M]
    (e : DCAG.Divisors.invertibleSheaf' D ≅ M) :
    ∃ s : M.sections, IsRegularSection Z.sheaf.obj Z.ringCatSheaf.property s ∧
      zeroScheme Z M (s.eval (op ⊤)) = D := by
  let P :=
    EffectiveCartierDivisor.regularSectionPair (⟨D, inferInstance⟩ : EffectiveCartierDivisor Z)
  let t := DCAG.Divisors.canonicalSection' D
  let s := SheafOfModules.sectionsMap e.hom t
  have hst : M.unitHomEquiv.symm s = P.module.unitHomEquiv.symm t ≫ e.hom :=
    (SheafOfModules.unitHomEquiv_symm_comp t e.hom).symm
  have hs : IsRegularSection Z.sheaf.obj Z.ringCatSheaf.property s := by
    have hP : Mono (P.module.unitHomEquiv.symm t) := P.regular
    change Mono (M.unitHomEquiv.symm s)
    rw [hst]
    exact @mono_comp _ _ _ _ _ _ hP _ (@IsIso.mono_of_iso _ _ _ _ _ (Iso.isIso_hom e))
  let Q : RegularSectionPair Z := ⟨M, inferInstance, s, hs⟩
  refine ⟨s, hs, ?_⟩
  have hPQ : P.IsIsomorphic Q := ⟨e, hst.symm⟩
  exact (RegularSectionPair.zeroScheme_eq_of_isIsomorphic hPQ).symm.trans
    (EffectiveCartierDivisor.zeroScheme_regularSectionPair _)

end Divisor

end AlgebraicGeometry
