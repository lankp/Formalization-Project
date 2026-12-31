/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Tags.Attribute
public import SchemeTheory.ToricSchemes.RegularForms
public import SchemeTheory.Varieties.AffineChart

import Preliminaries.CommutativeAlgebra.MonoidAlgebra.UniqueFactorization
import SchemeTheory.ToricSchemes.DualConeRing

/-!
# Canonical forms on a toric variety

Let `Z` be an integral scheme over a field `k` with an open immersion `i` of the torus
$\mathrm{Spec}\,k[M]$, and let `j` be an open immersion of $U_σ = \mathrm{Spec}\,k[σ^∨ ∩ M]$, for a
strongly convex rational cone `σ`, that restricts to `i` on the torus.  The canonical forms on $U_σ$
are the linear combinations of the forms $χ^u β$ for the lattice points `u` in the interior of the
dual cone, and they generate the canonical forms at every point of $U_σ$.

## Main results

* `DCAG.Toric.genericSection_mem_canonicalForms_iff_mem_span`: the canonical forms on $U_σ$.
* `DCAG.Toric.exists_genericSection_mem_canonicalForms_iff_mem_span`: the canonical forms at
  a point of $U_σ$.

## References

* [Dan78] V. I. Danilov, *The geometry of toric varieties*, Russian Math. Surveys 33 (1978), 97–154.

## Tags

toric variety, canonical module, differential form
-/

@[expose] public section

open Module AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct KaehlerDifferential

universe u

namespace DCAG.Toric

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {Z : Scheme.{u}} [IsIntegral Z] (f : Z ⟶ Spec (.of k))
  (i : Spec (.of (AddMonoidAlgebra k M)) ⟶ Z) [IsOpenImmersion i]
  (hi : i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
  {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Archimedean F]
  {σ : PointedCone F (F ⊗[ℤ] Dual ℤ M)} (hσ : IsRationalCone σ)
  (j : Spec (.of (monoidSubalgebra k (dualMonoid σ))) ⟶ Z) [IsOpenImmersion j]
  (hj : Spec.map (CommRingCat.ofHom (monoidSubalgebra k (dualMonoid σ)).val.toRingHom) ≫ j = i)
  {d : ℕ} (b : Basis (Fin d) ℤ M)

include hi hσ hj

/-- **Lemma 5.7** (`lem:toric-differentials`), the first claim: the canonical forms on the open
subscheme $U_σ$ of a toric variety are the `k`-linear span of the forms $χ^u β$ for the `u` in `M`
with $⟨u, w⟩ ≥ 1$ for all ray generators `w` of `σ`.

Source statement: "Let $k$ be an algebraically closed field, $Z$ a proper toric variety over $k$
with torus $T$ of Krull dimension $d$, and $\sigma$ a cone of the fan of $Z$. We may identify
$\omega_Z$ with a subsheaf of the constant sheaf $\Omega^d_{k(T)/k}$ on $Z$ [...]. Then
$\omega_Z(U_\sigma)$ is the $k$-linear span of the forms $\chi^u \beta_T$ with $u \in
\operatorname{X}^\ast(T)^+_\sigma$."

Here `k` is an arbitrary field, and `Z` is an integral scheme over `k` with a chart `i` of the torus
and a chart `j` of the cone that agree on the torus.  The subsheaf is `Scheme.canonicalForms`, which
for `Z` normal and proper over a perfect field `k` is the dualizing sheaf
(`FieldKernels.nonempty_dualizingSheaf_iso_canonicalForms`). -/
@[paper Lan26n "lem:toric-differentials" "(the sections)"]
theorem genericSection_mem_canonicalForms_iff_mem_span :
    letI : Algebra k Z.functionField := Scheme.algebraStalkOfField k f (genericPoint Z)
    letI : Algebra (AddMonoidAlgebra k M) Z.functionField := i.toFunctionField.toAlgebra
    ∀ ω : ⋀[Z.functionField]^d Ω[Z.functionField⁄k],
      Scheme.genericSection Z _ j.opensRange ω ∈
          (Scheme.canonicalForms k f d).obj (op j.opensRange) ↔
        ω ∈ Submodule.span k ((fun u ↦ (character k Z.functionField u : Z.functionField) •
          torusForm k Z.functionField b) '' positiveCharacters σ) := by
  let : Algebra k Z.functionField := Scheme.algebraStalkOfField k f (genericPoint Z)
  let : Algebra (AddMonoidAlgebra k M) Z.functionField := i.toFunctionField.toAlgebra
  have := Scheme.Hom.isScalarTower_toFunctionField f i hi
  have := i.isFractionRing_toFunctionField
  intro ω
  have hj' : j ≫ f = Spec.map (CommRingCat.ofHom
      (algebraMap k (monoidSubalgebra k (dualMonoid σ)))) := by
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (j ≫ f)
    have h : φ ≫ CommRingCat.ofHom (monoidSubalgebra k (dualMonoid σ)).val.toRingHom =
        CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M)) := by
      refine Spec.map_injective ?_
      rw [Spec.map_comp, hφ, ← hi, ← hj, Category.assoc]
    rw [← hφ]
    exact congrArg _ (CommRingCat.hom_ext (RingHom.ext fun c ↦ Subtype.ext congr($h c)))
  let := j.toFunctionField.toAlgebra
  have := Scheme.Hom.isScalarTower_toFunctionField f j hj'
  rw [Scheme.Hom.genericSection_mem_canonicalForms_iff f j hj']
  exact isRegularInHeightOne_iff_mem_span_of_ringEquiv hσ b
    (monoidSubalgebraEquiv k (dualMonoid σ)).toRingEquiv
    (fun a ↦ (j.toFunctionField_comp i hj _).symm) ω

/-- **Lemma 5.7** (`lem:toric-differentials`), the second claim: the forms $χ^u β$ for the `u` in
`M` with $⟨u, w⟩ ≥ 1$ for all ray generators `w` of `σ` generate the module of the canonical forms
at every point `z` of $U_σ$ over the local ring at `z`.

Source statement: "Moreover, for every point $z$ of $U_\sigma$, these forms generate the
$\mathcal{O}_{Z,z}$-submodule $\omega_{Z,z}$ of $\Omega^d_{k(T)/k}$."

The left side says that the form lies in the stalk at `z`: it is a section over a neighbourhood
of `z`. -/
@[paper Lan26n "lem:toric-differentials" "(the stalks)"]
theorem exists_genericSection_mem_canonicalForms_iff_mem_span [IsLocallyNoetherian Z] {z : Z}
    (hz : z ∈ j.opensRange) :
    letI : Algebra k Z.functionField := Scheme.algebraStalkOfField k f (genericPoint Z)
    letI : Algebra (AddMonoidAlgebra k M) Z.functionField := i.toFunctionField.toAlgebra
    ∀ ω : ⋀[Z.functionField]^d Ω[Z.functionField⁄k],
      (∃ W : Z.Opens, z ∈ W ∧
        Scheme.genericSection Z _ W ω ∈ (Scheme.canonicalForms k f d).obj (op W)) ↔
      ω ∈ Submodule.span (Z.presheaf.stalk z)
        ((fun u ↦ (character k Z.functionField u : Z.functionField) •
          torusForm k Z.functionField b) '' positiveCharacters σ) := by
  let : Algebra k Z.functionField := Scheme.algebraStalkOfField k f (genericPoint Z)
  let : Algebra (AddMonoidAlgebra k M) Z.functionField := i.toFunctionField.toAlgebra
  let := Scheme.algebraStalkOfField k f z
  have := Scheme.isScalarTower_algebraStalkOfField k f z
  intro ω
  rw [(isAffineOpen_opensRange j).exists_genericSection_mem_canonicalForms_iff_mem_span k f d
    hz]
  simp only [genericSection_mem_canonicalForms_iff_mem_span f i hi hσ j hj b]
  exact .of_eq (congrArg (ω ∈ ·) (Submodule.span_span_of_tower k (Z.presheaf.stalk z) _))

end DCAG.Toric
