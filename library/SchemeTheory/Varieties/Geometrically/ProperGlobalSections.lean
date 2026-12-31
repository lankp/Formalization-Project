/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometrically/ProperGlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Data.List.TFAE
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.FpqcDescentProperties.NoetherianNormalDecomposition
public import SchemeTheory.Varieties.GeomConnectedFibres.Basic
public import SchemeTheory.Varieties.Geometrically.Normal
public import SchemeTheory.Varieties.Geometrically.NormalTFAE
public import SchemeTheory.Varieties.Geometrically.Reduced
public import SchemeTheory.Varieties.ProperSectionsGeom.Basic

/-!
# Constant global functions on a proper scheme over a field

A proper geometrically reduced scheme over a field is geometrically connected if and only if its
global functions are constant. If the scheme is geometrically normal, this is also equivalent to
geometric irreducibility and to geometric integrality.

## Main results

* `AlgebraicGeometry.isIso_globalSections_iff_geometricallyConnected`: the equivalence for
  geometrically reduced schemes.
* `AlgebraicGeometry.isIso_globalSections_of_geometricallyIntegral`: the global functions of a
  proper geometrically integral scheme are constant.
* `AlgebraicGeometry.isIso_globalSections_tfae_geometricallyConnected_irreducible_integral`: the
  equivalence for geometrically normal schemes.

## References

* [Stacks Project, Tag 0BUG](https://stacks.math.columbia.edu/tag/0BUG)
* [Stacks Project, Tag 0FD2](https://stacks.math.columbia.edu/tag/0FD2)
* [Stacks Project, Tag 0FD3](https://stacks.math.columbia.edu/tag/0FD3)
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty
open DCAG.AlgebraicGeometry.ProperGeomConnected DCAG.AlgebraicGeometry.ProperSectionsGeom

universe u

namespace AlgebraicGeometry

/-- Let `X` be a proper geometrically reduced scheme over a field `k`. The homomorphism from `k` to
the global sections of `X` is an isomorphism if and only if `X` is geometrically connected. -/
@[stacks 0FD2]
theorem isIso_globalSections_iff_geometricallyConnected
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [IsProper f] [GeometricallyReduced f] :
    IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) ↔ GeometricallyConnected f := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isIso_globalSections_of_isProper k f⟩
  have : IsIso f.appTop := IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (.of k)).inv _
  have : MorphismProperty.RespectsIso (@GeometricallyConnected) := by
    rw [GeometricallyConnected.eq_geometrically]
    infer_instance
  apply (cancel_right_of_respectsIso (P := @GeometricallyConnected) f (Spec (.of k)).toSpecΓ).mp
  simpa only [Scheme.toSpecΓ_naturality f] using
    (cancel_right_of_respectsIso (P := @GeometricallyConnected) _ _).mpr
      (geometricallyConnected_toSpecΓ_of_isProper_over_field k X f)

/-- The homomorphism from a field to the global sections of a proper geometrically integral scheme
over it is an isomorphism. -/
@[stacks 0BUG "clause (8): for a GEOMETRICALLY INTEGRAL proper scheme over a field k, the global \
sections are k. The equality A = k is stated canonically, as the induced homomorphism from k to \
the global sections being an isomorphism. The source deduces this clause from clause (7): a \
geometrically integral morphism is geometrically reduced, and geometrically connected because \
every base change of it has an integral, hence irreducible, hence connected, underlying space.",
  stacks 04L2 "part (4)"]
theorem isIso_globalSections_of_geometricallyIntegral
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [GeometricallyIntegral f] [IsProper f] :
    IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) := by
  have : GeometricallyConnected f := ⟨fun _ _ y Z fst snd h ↦ by
    have := (‹GeometricallyIntegral f›).geometrically_isIntegral y fst snd h
    infer_instance⟩
  exact isIso_globalSections_of_isProper k f

/-- For a proper geometrically normal scheme `X` over a field `k` the following are equivalent: the
homomorphism from `k` to the global sections of `X` is an isomorphism; `X` is geometrically
connected; `X` is geometrically irreducible; `X` is geometrically integral. -/
@[stacks 0FD3]
theorem isIso_globalSections_tfae_geometricallyConnected_irreducible_integral
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [IsProper f] (hnormal : IsGeometricallyNormal f) :
    List.TFAE [
      IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop),
      GeometricallyConnected f,
      GeometricallyIrreducible f,
      GeometricallyIntegral f] := by
  have : GeometricallyReduced f :=
    (geometricallyReduced_iff_forall_isGeometricallyReducedAt f).2
      fun x K _ _ x' hx' ↦ (hnormal x K x' hx').isReduced
  have hnormal' : ∀ (K : Type u) [Field K] [Algebra k K],
      IsNormal (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :=
    ((geometricallyNormal_tfae k X f).out 1 2).mp hnormal
  tfae_have 1 ↔ 2 := isIso_globalSections_iff_geometricallyConnected k f
  tfae_have 2 → 3 := by
    intro hc
    refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.mpr fun K _ _ ↦ ?_⟩
    let g : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
    have : ConnectedSpace (pullback f g : Scheme.{u}) :=
      hc.geometrically_connectedSpace _ _ _ (.of_hasPullback _ _)
    have : IsLocallyNoetherian (pullback f g) :=
      LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f g)
    have : CompactSpace (pullback f g : Scheme.{u}) :=
      (quasiCompact_iff_compactSpace (pullback.snd f g)).mp inferInstance
    have : IsNoetherian (pullback f g) := ⟨⟩
    exact irreducibleSpace_of_isNormal_of_connectedSpace _ (hnormal' K)
  tfae_have 3 → 4 := fun _ ↦
    GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible f
  tfae_have 4 → 2 := fun _ ↦ ⟨fun _ _ y _ fst snd h ↦
    have := GeometricallyIrreducible.geometrically_irreducibleSpace (f := f) y fst snd h
    inferInstance⟩
  tfae_finish

end AlgebraicGeometry
