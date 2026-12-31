/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Gorenstein.Defs
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import SchemeTheory.AlgebraicCurves.GenusCurve.Basic

/-!
# Elliptic fibrations of algebraic spaces

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11,
**Reminder 11.2** (`rem:elliptic_fibration`): an *elliptic `X`-fibration* is a proper Gorenstein
morphism `f : Y ⟶ X` of Noetherian algebraic spaces such that every point `p ∈ |X|` has a
representative `Spec k ⟶ X` for which `Y ×_X Spec k` is a geometrically integral `1`-dimensional
`k`-scheme of genus one (the genus is `dim_k H¹`, [Stacks, Tag 0BY7]).  For such `f` the transform
with kernel the ideal sheaf of the diagonal is an autoequivalence of `D^b_coh(Y)`
(**Theorem 1.7**, `thm:elliptic_fibration_autoequivalence`).

Everything here is a *definition* built from AxiomMath's and Mathlib's definitions.

## Dictionary

* `f` Gorenstein: `IsGorensteinHom f`, AxiomMath's `Space.IsGorenstein B S hS f.hom`;
* the fibre `Y ×_X Spec k` is a `k`-scheme with property `P`: `FibreIsScheme P f x`, through
  Mathlib's `yoneda` and AxiomMath's `BigFppfOver`;
* `Z` geometrically integral over `k`: `GeometricallyIntegral π`, Mathlib's
  `AlgebraicGeometry.GeometricallyIntegral`;
* `dim Z = 1`: `topologicalKrullDim Z = 1`, Mathlib's `topologicalKrullDim`;
* the genus of `Z` over `k`: `genus π`, AxiomMath's `AlgebraicGeometry.genus`;
* elliptic `X`-fibration: `IsEllipticFibration f`.

## Conventions

* **Gorenstein morphisms** are AxiomMath's `Space.IsGorenstein` ([Stacks, Tag 0E14]): flat at every
  point of the source, with Noetherian Gorenstein local rings of the fibres in every pointed étale
  chart.  In particular an elliptic fibration is flat.
* **"`Y ×_X Spec k` is a `k`-scheme"**: the fibre is the algebraic space
  `pullback f x.hom` (`x : Representative X`, a field-valued point `Spec k ⟶ X`).  It *is a
  `k`-scheme with property `P`* when it is represented by a scheme `W` of the site over `S`
  (`yoneda.obj W ≅` the fibre) whose structure morphism `W ⟶ Spec k` (the morphism of the site
  that the projection of the fibre to `Spec k` corresponds to under Yoneda) has `P`.
* **Genus.**  Stacks 0BY7 defines the genus `dim_k H¹(Z, 𝒪_Z)` for a proper `k`-scheme `Z` of
  dimension `≤ 1` with `H⁰(Z, 𝒪_Z) = k`.  AxiomMath's `genus π` is `dim_k H¹(Z, 𝒪_Z)` for every
  `π : Z ⟶ Spec k` (`0` when infinite-dimensional).  For the fibres of an elliptic fibration the
  side conditions of 0BY7 hold: the fibre is proper (base change of the proper `f`), of dimension
  one, and `H⁰ = k` because it is proper and geometrically integral (Stacks 0BUG).  So
  `genus π = 1` is GL26's "genus one".
* **Representatives.**  As in
  `library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Openness/Notions.lean`, the
  fields `k` are those whose
  spectrum lies in the site (AxiomMath's model of `|X|`).

## References

* [GL26, Reminder 11.2]
* [GL26, Theorem 1.7]
* [Stacks, Tag 0BY7]
* [Stacks, Tag 0E14]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Examples.Elliptic

open DCAG.AlgebraicSpace.Elliptic

open DCAG.AlgebraicSpace

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **The fibre `Y ×_X Spec k` is a `k`-scheme with property `P`**, for a representative
`x : Spec k ⟶ X` of a point of `X`: there are a scheme `W` of the site over `S`, a morphism
`π : W ⟶ Spec k` of the site and an isomorphism `yoneda.obj W ≅ Y ×_X Spec k` of algebraic spaces
under which the projection of the fibre to `Spec k` is `π`, such that `P` holds for the underlying
morphism of schemes `π : W ⟶ Spec k`. -/
def FibreIsScheme
    (P : ∀ {k : Type u} [Field k] {Z : Scheme.{u}}, (Z ⟶ Spec (.of k)) → Prop)
    {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (x : Representative X) : Prop :=
  ∃ (W : BigFppfOver B S hS) (π : W ⟶ x.siteObject B S hS X.1)
    (e : yoneda.obj W ≅ (pullback f x.hom).1),
    e.hom ≫ (pullback.snd f x.hom).hom = yoneda.map π ∧
      @P x.carrier _ ((BigFppfOver.toScheme B S hS).obj W) ((BigFppfOver.toScheme B S hS).map π)

/-- **A geometrically integral `1`-dimensional `k`-scheme of genus one** (GL26 Reminder 11.2):
`π : Z ⟶ Spec k` geometrically integral (Stacks 020H; Mathlib's `GeometricallyIntegral`), `Z` of
Krull dimension one (Stacks 0055; Mathlib's `topologicalKrullDim`), and of genus one (Stacks
0BY7; AxiomMath's `genus`, see the module docstring for the side conditions of 0BY7). -/
def IsGenusOneCurve {k : Type u} [Field k] {Z : Scheme.{u}} (π : Z ⟶ Spec (.of k)) : Prop :=
  GeometricallyIntegral π ∧ topologicalKrullDim Z = 1 ∧ genus π = 1

/-- **Elliptic `X`-fibration** (GL26 Reminder 11.2, `rem:elliptic_fibration`): a proper
Gorenstein morphism `f : Y ⟶ X` of Noetherian algebraic spaces such that every point `p ∈ |X|`
has a representative `Spec k ⟶ X` whose fibre `Y ×_X Spec k` is a geometrically integral
`1`-dimensional `k`-scheme of genus one. -/
structure IsEllipticFibration {X Y : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) : Prop where
  /-- The base `X` is Noetherian. -/
  isNoetherian_base : IsNoetherianSpace X
  /-- The source `Y` is Noetherian. -/
  isNoetherian_source : IsNoetherianSpace Y
  /-- The morphism `f` is proper. -/
  isProper : IsProperHom f
  /-- The morphism `f` is Gorenstein. -/
  isGorenstein : IsGorensteinHom f
  /-- Every point of `|X|` has a representative over which the fibre is a geometrically integral
  `1`-dimensional scheme of genus one. -/
  fibre : ∀ p : Pts X, ∃ x : Representative X, x.Represents p ∧ FibreIsScheme IsGenusOneCurve f x

end DCAG.Examples.Elliptic
