/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.HomGrowth
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SkyscraperHom
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.CompleteIntersectionFiniteAcyclicClosure

/-!
# A criterion for local complete intersections by the growth of extensions

A proper scheme $X$ over a field $k$ is a local complete intersection if and only if the dimensions
of $\operatorname{Hom}(E, E[n])$, $n \ge 0$, have polynomial growth for every $E \in
D^b_{\mathrm{coh}}(X)$, and it is enough to ask this for the direct images of the structure sheaves
of the closed points.

## Main results

* `DCAG.CompleteIntersection.isLocalCompleteIntersection_tfae`: a proper scheme over a field is a
  local complete intersection if and only if the dimensions of `Hom(E, E[n])` grow polynomially, for
  all `E` or for the skyscraper sheaves ([Lan26l, Proposition 1.3]).

## References

* [Lan26l], Proposition 1.3 (`prop:criterion`)
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.CompleteIntersection

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- Let $X$ be a scheme of finite type over a field $k$ and $x$ a closed point.  If the dimensions
of $\operatorname{Hom}(S, S[n])$, $n \ge 0$, for $S = R(i_x)_* \mathcal{O}_{\operatorname{Spec}(
\kappa(x))}$ have polynomial growth, then $\mathcal{O}_{X,x}$ is a complete intersection. -/
theorem isCompleteIntersectionRing_stalk_of_hasPolynomialExtGrowth [LocallyOfFiniteType f]
    [QuasiCompact f] {x : X} (hx : IsClosed {x})
    (h : letI := modulesLinearOverField k f
      HasPolynomialExtGrowth k (skyscraperObj X x) (skyscraperObj X x)) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian f
    LocalCompleteIntersection.IsCompleteIntersectionRing (X.presheaf.stalk x) := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  let := modulesLinearOverField k f
  let := Scheme.residueFieldAlgebraOfStalkStructureMap k f x
  have : Module.Finite k (X.residueField x) := Scheme.finite_residueField_of_isClosed k f x hx
  refine (LocalCompleteIntersection.isCompleteIntersectionRing_iff_hasPolynomialGrowth_bettiNumber
    _).2 (((hasPolynomialExtGrowth_iff_hasPolynomialGrowth_finrank k _ _).1 h).2.mono fun n ↦ ?_)
  rw [(finite_and_finrank_hom_skyscraperObj k f x hx n).2]
  exact Nat.le_mul_of_pos_left _ Module.finrank_pos

/-- **Proposition 1.3** (`prop:criterion`).  Let $X$ be a proper scheme over a field $k$.  The
following are equivalent: (1) $X$ is a local complete intersection; (2) for every $E \in
D^b_{\mathrm{coh}}(X)$ the sequence $\dim_k \operatorname{Hom}(E, E[n])$, $n \ge 0$, has polynomial
growth; (3) for every closed point $x$ the same holds for $E = R(i_x)_*
\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$.

Source statement: Let $X$ be a proper scheme over a field $k$. The following are equivalent. (1) $X$
is a local complete intersection. (2) For every $E\in D^b_{\operatorname{coh}}(X)$, the sequence
$\{\dim_k\operatorname{Hom}(E,E[n])\}_{n\geq 0}$ has polynomial growth. (3) For every closed point
$x\in X$, with closed immersion $i_x\colon \operatorname{Spec}(\kappa(x))\to X$, the sequence
$\dim_k\operatorname{Hom}(\mathbf{R}(i_x)_\ast\mathcal{O}_{\operatorname{Spec}(\kappa(x))},
\mathbf{R}(i_x)_\ast\mathcal{O}_{\operatorname{Spec}(\kappa(x))}[n])$ indexed by $n\geq 0$ has
polynomial growth.

Polynomial growth of the dimensions is `CategoryTheory.HasPolynomialExtGrowth`, which contains that
the vector spaces are finite-dimensional. -/
@[paper Lan26l "prop:criterion"]
theorem isLocalCompleteIntersection_tfae [IsProper f] :
    haveI := LocallyOfFiniteType.isLocallyNoetherian f
    letI := modulesLinearOverField k f
    List.TFAE [X.IsLocalCompleteIntersection,
      ∀ E : DerivedCategory X.Modules, boundedCoherentDerived X E → HasPolynomialExtGrowth k E E,
      ∀ x : X, IsClosed {x} →
        HasPolynomialExtGrowth k (skyscraperObj X x) (skyscraperObj X x)] := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  tfae_have 1 → 2 := fun h E hE ↦
    hasPolynomialExtGrowth_of_isCompleteIntersectionRing_stalk k f E E hE hE fun x _ _ ↦
      Scheme.isLocalCompleteIntersection_iff X |>.1 h x
  tfae_have 2 → 3 := fun h x hx ↦ h _ (derivedCategoryBBounded_isCoherent_skyscraperObj x hx)
  tfae_have 3 → 1 := fun h ↦ (Scheme.isLocalCompleteIntersection_iff_forall_isClosed k f).2
    fun x hx ↦ isCompleteIntersectionRing_stalk_of_hasPolynomialExtGrowth k f hx (h x hx)
  tfae_finish

end DCAG.CompleteIntersection
