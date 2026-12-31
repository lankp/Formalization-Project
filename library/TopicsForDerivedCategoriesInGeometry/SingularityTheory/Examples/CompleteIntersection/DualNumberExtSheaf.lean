/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.HomGrowth
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.Examples.CompleteIntersection.SkyscraperHom
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.CompleteIntersectionFiniteAcyclicClosure

/-!
# Example: the graded module of the Ext sheaves over the dual numbers

For a field $k$ and the scheme $X = \operatorname{Spec}(k[\varepsilon])$, which is a local complete
intersection but not regular, let $S$ be the skyscraper sheaf of the point.

* The stalk of $\mathcal{E}xt^n(S, S)$ at the point is not zero for every $n \ge 0$: it is
  $\operatorname{Ext}^n_R(\kappa, \kappa)$ for the local ring $R$ of the point and its residue
  field.
* The graded module $\bigoplus_q \mathcal{E}xt^q(S, S)$ over
  $\operatorname{Sym}_{\mathcal{O}_X}(\mathcal{V})$ is locally finitely generated, as it is for
  every pair of bounded coherent complexes on a proper scheme over a field which is a local complete
  intersection ([Lan26l, Proposition 5.3]), and infinitely many of its pieces are not zero.
* The dimensions of $\operatorname{Hom}(E, F[n])$ have polynomial growth for all $E$ and $F$ in
  $D^b_{\mathrm{coh}}(X)$, as on every proper scheme whose local rings are complete intersections
  ([Lan26l, Theorem 5.5]).

## Main results

* `DCAG.CompleteIntersection.DualNumber.isCompleteIntersectionRing_stalk`: the local ring
  of $\operatorname{Spec}(k[\varepsilon])$ at its point is a complete intersection: the Betti
  numbers of its residue field are equal to one.
* `DCAG.CompleteIntersection.DualNumber.not_isZero_stalk_derivedSheafExt`: for the point $x$ of
  $\operatorname{Spec}(k[\varepsilon])$ and its skyscraper sheaf $S$, the stalk $\mathcal{E}xt^n(S,
  S)_x \cong \operatorname{Ext}^n_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x))$ is not zero for $n \ge
  0$.
* `DCAG.CompleteIntersection.DualNumber.isFiniteType_sheafExtGradedModule_and_not_isZero`: for the
  skyscraper sheaf $S$ of the point of $\operatorname{Spec}(k[\varepsilon])$ the graded module
  $\bigoplus_q \mathcal{E}xt^q(S, S)$ over $\operatorname{Sym}_{\mathcal{O}_X}(\mathcal{V})$ is
  locally finitely generated, and its pieces of degree $n \ge 0$ are not zero.
* `DCAG.CompleteIntersection.DualNumber.hasPolynomialExtGrowth`: for all $E$ and $F$ in
  $D^b_{\mathrm{coh}}$, the dimensions of $\operatorname{Hom}(E, F[n])$ have polynomial growth.

## References

* [Lan26l] Theorem 5.5, Proposition 5.3.
-/

public section

open CategoryTheory AlgebraicGeometry DualNumber
open DCAG.Examples (dualNumberHom)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.CompleteIntersection.DualNumber

variable (k : Type u) [Field k]

/-- The local ring of $\operatorname{Spec}(k[\varepsilon])$ at its point is a complete intersection:
the Betti numbers of its residue field are equal to one. -/
theorem isCompleteIntersectionRing_stalk (x : Spec (.of k[ε])) :
    LocalCompleteIntersection.IsCompleteIntersectionRing ((Spec (.of k[ε])).presheaf.stalk x) :=
  LocalCompleteIntersection.isCompleteIntersectionRing_of_hasPolynomialGrowth_bettiNumber _
    ((hasPolynomialGrowth_const 1).mono fun n ↦ (bettiNumber_residueField_stalk k x n).le)

/-- For the point $x$ of $\operatorname{Spec}(k[\varepsilon])$ and its skyscraper sheaf $S$, the
stalk $\mathcal{E}xt^n(S, S)_x \cong \operatorname{Ext}^n_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x))$
is not zero for $n \ge 0$. -/
theorem not_isZero_stalk_derivedSheafExt (x : Spec (.of k[ε])) (n : ℕ) :
    ¬ Limits.IsZero ((DCAG.ModuleSkyscraper.modulesStalkFunctor _ x).obj
      (DCAG.SheafOfModules.derivedSheafExt (Spec (.of k[ε])).sheaf
        (skyscraperObj _ x) (skyscraperObj _ x) n)) := fun h ↦ by
  let := modulesLinearOverField k (dualNumberHom k)
  let := Scheme.residueFieldAlgebraOfStalkStructureMap k (dualNumberHom k) x
  have hx := isClosed_singleton_spec k x
  have := ModuleCat.subsingleton_of_isZero
    (h.of_iso (stalkDerivedSheafExtSkyscraperObjIso x hx n).symm)
  have := (residueFieldExtLinearEquivExt x (n : ℤ)).symm.injective.subsingleton
  have := (homSkyscraperObjLinearEquiv k (dualNumberHom k) x hx n).injective.subsingleton
  have : Module.Finite k ((Spec (.of k[ε])).residueField x) :=
    Scheme.finite_residueField_of_isClosed k (dualNumberHom k) x hx
  have h2 : 0 < Module.finrank k ((Spec (.of k[ε])).residueField x) := Module.finrank_pos
  exact h2.ne ((Module.finrank_zero_of_subsingleton (R := k)).symm.trans (finrank_hom k x n))

/-- For the skyscraper sheaf $S$ of the point of $\operatorname{Spec}(k[\varepsilon])$ the graded
module $\bigoplus_q \mathcal{E}xt^q(S, S)$ over $\operatorname{Sym}_{\mathcal{O}_X}(\mathcal{V})$ is
locally finitely generated, and its pieces of degree $n \ge 0$ are not zero. -/
theorem isFiniteType_sheafExtGradedModule_and_not_isZero (x : Spec (.of k[ε])) :
    have hS := derivedCategoryBBounded_isCoherent_skyscraperObj x (isClosed_singleton_spec k x)
    (sheafExtGradedModule (dualNumberHom k) _ _ hS hS).IsFiniteType ∧
      ∀ n : ℕ, ¬ Limits.IsZero (sheafExtModule (skyscraperObj _ x) (skyscraperObj _ x) n) := by
  exact ⟨isFiniteType_sheafExtGradedModule _ _ _ _ _
    fun y _ _ ↦ isCompleteIntersectionRing_stalk k y, not_isZero_derivedSheafExt k x⟩

/-- [Lan26l, Theorem 5.5] (`thm:global_growth`) for $\operatorname{Spec}(k[\varepsilon])$: for all
$E$ and $F$ in $D^b_{\mathrm{coh}}$, the dimensions of $\operatorname{Hom}(E, F[n])$ have polynomial
growth. -/
theorem hasPolynomialExtGrowth (E F : DerivedCategory (Spec (.of k[ε])).Modules)
    (hE : DerivedCategoryB.derivedCategoryBBounded
      (fun M : (Spec (.of k[ε])).Modules ↦ M.IsCoherent) E)
    (hF : DerivedCategoryB.derivedCategoryBBounded
      (fun M : (Spec (.of k[ε])).Modules ↦ M.IsCoherent) F) :
    letI := modulesLinearOverField k (dualNumberHom k)
    HasPolynomialExtGrowth k E F :=
  hasPolynomialExtGrowth_of_isCompleteIntersectionRing_stalk k (dualNumberHom k) E F hE hF
    fun y _ _ ↦ isCompleteIntersectionRing_stalk k y

end DCAG.CompleteIntersection.DualNumber
