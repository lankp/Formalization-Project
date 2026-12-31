/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/DenseOpenGeometricallyIrreducible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible

/-!
# Geometric irreducibility passes to and from a dense open

Let `X` be a scheme over the spectrum of a field. If a dense open subscheme of `X` is geometrically
irreducible, so is `X`, because the projections of the base changes to fields are open.

## Main results

* `AlgebraicGeometry.geometricallyIrreducible_of_dense_isOpenImmersion`
* `AlgebraicGeometry.geometricallyIrreducible_dense_open_comp_iff`
* `AlgebraicGeometry.geometricallyIrreducible_fiberToSpecResidueField_of_dense_open`: the statement
  for a fibre and an open of the source.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A scheme which is geometrically irreducible over the spectrum of a field on a dense open
subscheme is geometrically irreducible. -/
theorem geometricallyIrreducible_of_dense_isOpenImmersion {U X S : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] (g : X ⟶ S) [IsIntegral S] [Subsingleton S]
    (hj : Dense (Set.range j)) (h : GeometricallyIrreducible (j ≫ g)) :
    GeometricallyIrreducible g := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ x ↦ ?_⟩
  have hpOpen := Scheme.Hom.isOpenMap (pullback.fst g x)
  have hirrUp : IrreducibleSpace ↥(pullback j (pullback.fst g x)) := by
    have hbase : IrreducibleSpace ↥(pullback (j ≫ g) x) :=
      pullback_of_geometrically h.geometrically_irreducibleSpace K x
    exact (pullbackRightPullbackFstIso g x j).hom.homeomorph.irreducibleSpace_iff.mpr hbase
  have hrange : IsIrreducible (Set.range (pullback.snd j (pullback.fst g x))) := by
    have h1 := (IrreducibleSpace.isIrreducible_univ ↥(pullback j (pullback.fst g x))).image
      (pullback.snd j (pullback.fst g x))
      (pullback.snd j (pullback.fst g x)).continuous.continuousOn
    simpa using h1
  rw [IsOpenImmersion.range_pullbackSnd] at hrange
  have hdense : Dense ((pullback.fst g x ⁻¹ᵁ j.opensRange : (pullback g x).Opens) :
      Set ↥(pullback g x)) := hj.preimage hpOpen
  have hcl := hrange.closure
  rw [hdense.closure_eq] at hcl
  exact (irreducibleSpace_def _).mpr (by simpa using hcl)

/-- A scheme which is geometrically irreducible over the spectrum of a field on a dense open
subscheme is geometrically irreducible. -/
theorem geometricallyIrreducible_of_dense_open {X S : Scheme.{u}} (g : X ⟶ S)
    [IsIntegral S] [Subsingleton S] (U : X.Opens) (hU : Dense (U : Set X))
    (h : GeometricallyIrreducible (U.ι ≫ g)) : GeometricallyIrreducible g :=
  geometricallyIrreducible_of_dense_isOpenImmersion U.ι g (by rwa [U.range_ι]) h

/-- Over the spectrum of a field, a nonempty scheme is geometrically irreducible exactly when one of
its dense open subschemes is. -/
theorem geometricallyIrreducible_dense_open_comp_iff {X S : Scheme.{u}} (g : X ⟶ S)
    [IsIntegral S] [Subsingleton S] [Nonempty X] (U : X.Opens) (hU : Dense (U : Set X)) :
    GeometricallyIrreducible (U.ι ≫ g) ↔ GeometricallyIrreducible g := by
  refine ⟨geometricallyIrreducible_of_dense_open g U hU, fun h ↦ ?_⟩
  have hUne : Nonempty U := Set.nonempty_coe_sort.mpr hU.nonempty
  have : Surjective (U.ι ≫ g) := by
    constructor
    intro s
    obtain ⟨u⟩ := hUne
    exact ⟨u, Subsingleton.elim _ _⟩
  infer_instance

/-- If an open subscheme of the total space meets a fibre in a dense open which is geometrically
irreducible over the residue field of that point, then the fibre itself is geometrically
irreducible. -/
theorem geometricallyIrreducible_fiberToSpecResidueField_of_dense_open
    {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y) (U : X.Opens)
    (hU : Dense ((f.fiberι y ⁻¹ᵁ U : (f.fiber y).Opens) : Set ↥(f.fiber y)))
    (h : GeometricallyIrreducible
      ((f.fiberι y ⁻¹ᵁ U).ι ≫ f.fiberToSpecResidueField y)) :
    GeometricallyIrreducible (f.fiberToSpecResidueField y) :=
  geometricallyIrreducible_of_dense_open (f.fiberToSpecResidueField y) _ hU h

end AlgebraicGeometry
