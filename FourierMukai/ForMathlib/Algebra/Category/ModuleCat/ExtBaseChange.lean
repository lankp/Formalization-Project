/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Flat base change of Ext for modules

For a flat ring homomorphism $f \colon R \to S$, an $R$-module $M$ and an $S$-module $N$, there
is an isomorphism $\operatorname{Ext}^n_S(S \otimes_R M, N) \cong \operatorname{Ext}^n_R(M, N)$,
semilinear along $f$.

## Main definitions

* `ModuleCat.extendScalarsExtAddEquiv`: the isomorphism.

## Main results

* `ModuleCat.extendScalarsExtAddEquiv_smul`: its semilinearity.

## Implementation notes

The isomorphism is Mathlib's `CategoryTheory.Adjunction.extEquiv` for the adjunction between
extension and restriction of scalars, both exact when `f` is flat.

## Tags

Ext, flat base change
-/

universe u

open CategoryTheory Abelian Limits

namespace ModuleCat

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

/-- Restriction of scalars along `f` sends multiplication by `f r` to multiplication by `r`. -/
theorem restrictScalars_map_smul_id (N : ModuleCat.{u} S) (r : R) :
    (restrictScalars f).map (f r • 𝟙 N) = r • 𝟙 ((restrictScalars f).obj N) :=
  rfl

/-- Flat base change of Ext: for a flat ring homomorphism `f : R →+* S`, an `R`-module `M` and an
`S`-module `N`, the adjunction between extension and restriction of scalars induces
$\operatorname{Ext}^n_S(S \otimes_R M, N) \cong \operatorname{Ext}^n_R(M, N)$
(Mathlib's `CategoryTheory.Adjunction.extEquiv`). -/
noncomputable def extendScalarsExtAddEquiv (hf : f.Flat) (M : ModuleCat.{u} R)
    (N : ModuleCat.{u} S) (n : ℕ) :
    Ext.{u} ((extendScalars f).obj M) N n ≃+ Ext.{u} M ((restrictScalars f).obj N) n :=
  have : (extendScalars.{u, u, u} f).Additive :=
    (extendRestrictScalarsAdj.{u, u, u} f).left_adjoint_additive
  have : PreservesFiniteLimits (extendScalars.{u, u, u} f) :=
    preservesFiniteLimits_extendScalars_of_flat hf
  (extendRestrictScalarsAdj.{u, u, u} f).extEquiv

/-- The flat base change isomorphism of Ext is semilinear along `f`. -/
theorem extendScalarsExtAddEquiv_smul (hf : f.Flat) (M : ModuleCat.{u} R)
    (N : ModuleCat.{u} S) (n : ℕ) (r : R) (x : Ext.{u} ((extendScalars f).obj M) N n) :
    extendScalarsExtAddEquiv f hf M N n (f r • x) = r • extendScalarsExtAddEquiv f hf M N n x := by
  have : (extendScalars.{u, u, u} f).Additive :=
    (extendRestrictScalarsAdj.{u, u, u} f).left_adjoint_additive
  have : PreservesFiniteLimits (extendScalars.{u, u, u} f) :=
    preservesFiniteLimits_extendScalars_of_flat hf
  change (extendRestrictScalarsAdj.{u, u, u} f).extEquiv (f r • x) =
    r • (extendRestrictScalarsAdj.{u, u, u} f).extEquiv x
  rw [Ext.smul_eq_comp_mk₀, Adjunction.extEquiv_naturality_right₀, restrictScalars_map_smul_id,
    Ext.mk₀_smul, Ext.comp_smul, Ext.comp_mk₀_id]

end ModuleCat
