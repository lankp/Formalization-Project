/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.AlgebraicCurves.GenusCurve.BaseChange
public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.FieldExtension
public import SchemeTheory.Varieties.ProperSectionsGeom.Basic
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Notions

/-!
# Fibres of an elliptic fibration after extension of the ground field

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11, proof
of Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`): the fibre statement is applied to the
fibre over the field of a representative of a point.  Reminder 11.2 (`rem:elliptic_fibration`)
gives a fibre `Z ⟶ Spec k` that is a geometrically integral `1`-dimensional `k`-scheme of genus one
(`IsGenusOneCurve`); this file shows that its base change to any field extension `K` of `k` has
the properties the fibre statement uses.

## Main results

For `π : Z ⟶ Spec k` proper with `IsGenusOneCurve π`, a field extension `K / k`, and a cartesian
square `Z_K ⟶ Z`, `π_K : Z_K ⟶ Spec K` over `Spec K ⟶ Spec k`:

* `IsGenusOneCurve.of_isPullback`: `π_K` is again a geometrically integral `1`-dimensional curve
  of genus one (geometric integrality is stable under base change; dimension and genus: Stacks
  0BY9), and it is proper (`isProper_of_isPullback`);
* `IsGenusOneCurve.isIso_globalSections`: `k ⟶ Γ(Z, 𝒪_Z)` is an isomorphism, `H⁰(Z, 𝒪_Z) = k`
  (Stacks 0BUG (7); a geometrically integral scheme is geometrically reduced and geometrically
  connected);
* `IsGenusOneCurve.isIntegral`: `Z` is integral.  Both apply to `Z_K`, by the first item;
* `isGorensteinLocalRing_stalk_baseChange`: if every local ring of `Z` is Gorenstein, so is every
  local ring of `Z_K` (Stacks 0C03, for `Z` locally of finite type over `k`).

The proofs use AxiomMath's `topologicalKrullDim_baseChange` and `genus_baseChange` (Stacks 0BY9),
`isIso_globalSections_of_isProper` (Stacks 0BUG),
`isGorensteinLocalRing_stalk_iff_of_locallyOfFiniteType` (Stacks 0C03).

## References

* [GL26, Theorem 1.7 and Reminder 11.2]
* [Stacks, Tags 0BUG, 0BY9, 0C03]
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DCAG.Examples.Elliptic

universe u

section Conditions

open AlgebraicGeometry.Space DCAG.AlgebraicSpace DCAG.AlgebraicSpace.Elliptic

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The fibre at `x` is a scheme with property `P` if and only if it is isomorphic, over `Spec k`,
to a scheme `W` of the site such that `P` holds for `W ⟶ Spec k`. -/
theorem fibreIsScheme_iff
    {P : ∀ {k : Type u} [Field k] {Z : Scheme.{u}}, (Z ⟶ Spec (.of k)) → Prop}
    {X Y : AlgebraicSpaces B S hS} {f : Y ⟶ X} {x : Representative X} :
    FibreIsScheme P f x ↔ ∃ (W : BigFppfOver B S hS) (π : W ⟶ x.siteObject B S hS X.1)
      (e : yoneda.obj W ≅ (pullback f x.hom).1),
      e.hom ≫ (pullback.snd f x.hom).hom = yoneda.map π ∧
        @P x.carrier _ ((BigFppfOver.toScheme B S hS).obj W)
          ((BigFppfOver.toScheme B S hS).map π) :=
  Iff.rfl

/-- `π : Z ⟶ Spec k` is a genus one curve if and only if it is geometrically integral, `Z` has
Krull dimension one and `π` has genus one. -/
theorem isGenusOneCurve_iff {k : Type u} [Field k] {Z : Scheme.{u}} {π : Z ⟶ Spec (.of k)} :
    IsGenusOneCurve π ↔ GeometricallyIntegral π ∧ topologicalKrullDim Z = 1 ∧ genus π = 1 :=
  Iff.rfl

/-- A genus one curve is geometrically integral. -/
theorem IsGenusOneCurve.geometricallyIntegral {k : Type u} [Field k] {Z : Scheme.{u}}
    {π : Z ⟶ Spec (.of k)} (h : IsGenusOneCurve π) : GeometricallyIntegral π :=
  (isGenusOneCurve_iff.1 h).1

/-- A genus one curve has Krull dimension one. -/
theorem IsGenusOneCurve.topologicalKrullDim_eq_one {k : Type u} [Field k] {Z : Scheme.{u}}
    {π : Z ⟶ Spec (.of k)} (h : IsGenusOneCurve π) : topologicalKrullDim Z = 1 :=
  (isGenusOneCurve_iff.1 h).2.1

/-- A genus one curve has genus one. -/
theorem IsGenusOneCurve.genus_eq_one {k : Type u} [Field k] {Z : Scheme.{u}}
    {π : Z ⟶ Spec (.of k)} (h : IsGenusOneCurve π) : genus π = 1 :=
  (isGenusOneCurve_iff.1 h).2.2

end Conditions

variable {k : Type u} [Field k] {Z : Scheme.{u}} (π : Z ⟶ Spec (.of k))

/-- A geometrically irreducible morphism is geometrically connected (an irreducible space is
connected). -/
theorem geometricallyConnected_of_geometricallyIrreducible [GeometricallyIrreducible π] :
    GeometricallyConnected π :=
  ⟨fun _ _ y _ fst snd h ↦
    have := GeometricallyIrreducible.geometrically_irreducibleSpace (f := π) y fst snd h
    inferInstance⟩

/-- **`H⁰(Z, 𝒪_Z) = k`** for a proper geometrically integral `k`-scheme (Stacks 0BUG (7)): the
map `k ⟶ Γ(Z, 𝒪_Z)` induced by `π` is an isomorphism.  This is the side condition of the
definition of the genus (Stacks 0BY7) for the fibres of an elliptic fibration. -/
theorem IsGenusOneCurve.isIso_globalSections (h : IsGenusOneCurve π) [IsProper π] :
    IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop) := by
  have : GeometricallyIntegral π := h.geometricallyIntegral
  have := geometricallyConnected_of_geometricallyIrreducible π
  exact DCAG.AlgebraicGeometry.ProperSectionsGeom.isIso_globalSections_of_isProper k π

/-- A geometrically integral `k`-scheme is integral. -/
theorem IsGenusOneCurve.isIntegral (h : IsGenusOneCurve π) : IsIntegral Z := by
  have : GeometricallyIntegral π := h.geometricallyIntegral
  exact GeometricallyIntegral.isIntegral_of_subsingleton π

variable (K : Type u) [Field K] [Algebra k K] {Z' : Scheme.{u}} (g' : Z' ⟶ Z)
  (π' : Z' ⟶ Spec (.of K))

/-- **Base change of a proper morphism to `Spec k`** along `Spec K ⟶ Spec k` is proper. -/
theorem isProper_of_isPullback
    (sq : IsPullback g' π' π (Spec.map (CommRingCat.ofHom (algebraMap k K)))) [IsProper π] :
    IsProper π' :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper) sq inferInstance

/-- **Extension of the ground field of a genus one curve** (GL26 Reminder 11.2 and the proof of
Theorem 1.7): let `π : Z ⟶ Spec k` be proper.  If `Z` is geometrically integral, of dimension one
and of genus one, so is its base change `π_K : Z_K ⟶ Spec K` to a field extension `K` of `k`, which
is proper by `isProper_of_isPullback`.  Geometric integrality is stable under base change;
dimension and genus are invariant (Stacks 0BY9). -/
theorem IsGenusOneCurve.of_isPullback
    (sq : IsPullback g' π' π (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (h : IsGenusOneCurve π) [IsProper π] : IsGenusOneCurve π' := by
  have : GeometricallyIntegral π := h.geometricallyIntegral
  refine isGenusOneCurve_iff.2 ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @GeometricallyIntegral) sq inferInstance, ?_, ?_⟩
  · rw [topologicalKrullDim_baseChange k K g' π' π sq]
    exact h.topologicalKrullDim_eq_one
  · rw [genus_baseChange k K g' π' π sq]
    exact h.genus_eq_one

/-- **Gorenstein local rings after extension of the ground field** (Stacks 0C03): if `Z` is
locally of finite type over `k` and every local ring of `Z` is Gorenstein, then every local ring
of the base change `Z ×_k K` is Gorenstein. -/
theorem isGorensteinLocalRing_stalk_baseChange [LocallyOfFiniteType π]
    (hG : ∀ z : Z,
      letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian π
      Dualizing.IsGorensteinLocalRing (Z.presheaf.stalk z))
    (z' : (pullback π (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u})) :
    letI : IsLocallyNoetherian
        (pullback π (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}) :=
      LocallyOfFiniteType.isLocallyNoetherian (pullback.snd π _)
    Dualizing.IsGorensteinLocalRing
      ((pullback π (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}).presheaf.stalk
        z') :=
  (isGorensteinLocalRing_stalk_iff_of_locallyOfFiniteType k K Z π _ z' rfl).1 (hG _)

end DCAG.Examples.Elliptic
