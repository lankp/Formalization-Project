/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometrically/IrreducibleSeparableClosure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.FieldTheory.IsSepClosed
public import Preliminaries.CommutativeAlgebra.GeometricallyIrreducible.Criteria
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.Geometrically.BaseChange
public import SchemeTheory.Varieties.Geometrically.IrreducibleBaseChange
public import SchemeTheory.Varieties.Geometrically.IrreducibleLocal
public import SchemeTheory.Varieties.Geometrically.IrreducibleSeparablyClosed

/-!
# Testing geometric irreducibility over a separable closure

A scheme over a field is geometrically irreducible if and only if its base changes to all finite
separable extensions are irreducible, if and only if its base change to a separable closure is.

## Main results

* `AlgebraicGeometry.geometricallyIrreducible_tfae_of_isSepClosure`: the statement above.

## References

* [Stacks Project, Tag 038I](https://stacks.math.columbia.edu/tag/038I)
-/

@[expose] public section

open CategoryTheory Limits CommRingCat

namespace AlgebraicGeometry

universe u

/-- Let `X` be a scheme over a field and `Y ⟶ X` an open immersion with `Y` nonempty. If the base
change of `X` to a field extension is irreducible, then so is that of `Y`. -/
private lemma irreducibleSpace_pullback_comp_open {k K : Type u} [Field k] [Field K]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (j : Y ⟶ X) [IsOpenImmersion j] [Nonempty Y]
    (g : Spec (.of K) ⟶ Spec (.of k)) [IrreducibleSpace (pullback f g : Scheme.{u})] :
    IrreducibleSpace (pullback (j ≫ f) g : Scheme.{u}) := by
  let i := pullback.map (j ≫ f) g f g j (𝟙 _) (𝟙 _) (by simp) (by simp)
  have : IsOpenImmersion i := by
    dsimp only [i]
    infer_instance
  have : Nonempty (pullback (j ≫ f) g : Scheme.{u}) :=
    (pullback.fst (j ≫ f) g).surjective.nonempty
  exact i.isOpenEmbedding.irreducibleSpace

/-- A scheme over a field is geometrically irreducible if its base changes to all finite separable
extensions are irreducible. -/
private lemma geometricallyIrreducible_of_forall_finite_separable
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (h : ∀ (k' : Type u) [Field k'] [Algebra k k'] [FiniteDimensional k k']
      [Algebra.IsSeparable k k'],
      IrreducibleSpace (pullback f (Spec.map (ofHom (algebraMap k k'))) : Scheme.{u})) :
    GeometricallyIrreducible f := by
  apply ((geometricallyIrreducible_tfae_local k f).out 2 1).mp
  have := h k
  refine ⟨this.toNonempty.map (pullback.fst f (Spec.map (ofHom (algebraMap k k)))), ?_⟩
  intro U ⟨w, hw⟩
  let : Algebra k Γ(X, U) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom.toAlgebra
  apply ((AlgebraicGeometry.geometricallyIrreducible_tfae k Γ(X, U) (SeparableClosure k)
    (AlgebraicClosure k)).out 2 5).mp
  intro k' _ _ _ _
  have := h k'
  have : Nonempty (Spec Γ(X, U)) := ⟨U.2.isoSpec.hom ⟨w, hw⟩⟩
  have : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  apply (pullbackSpecIso k Γ(X, U) k').schemeIsoToHomeo.irreducibleSpace_iff.mp
  have hU : Spec.map (ofHom (algebraMap k Γ(X, U))) = U.2.fromSpec ≫ f :=
    U.2.SpecMap_ΓSpecIso_inv_appLE f
  rw [hU]
  exact irreducibleSpace_pullback_comp_open f U.2.fromSpec _

/-- A scheme over a field is geometrically irreducible if and only if its base changes to all finite
separable extensions are irreducible, if and only if its base change to a separable closure is. -/
@[stacks 038I, ega "IV 4.5.9"]
lemma geometricallyIrreducible_tfae_of_isSepClosure
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    (ksep : Type u) [Field ksep] [Algebra k ksep] [IsSepClosure k ksep] :
    List.TFAE
      [GeometricallyIrreducible f,
        ∀ (k' : Type u) [Field k'] [Algebra k k'] [FiniteDimensional k k']
          [Algebra.IsSeparable k k'],
          IrreducibleSpace ↥(pullback f (Spec.map (ofHom (algebraMap k k')))),
        IrreducibleSpace ↥(pullback f (Spec.map (ofHom (algebraMap k ksep))))] := by
  tfae_have 1 → 2 := fun h _ _ _ _ _ ↦
    h.geometrically_irreducibleSpace _ _ _ (.of_hasPullback _ _)
  tfae_have 2 → 3 := fun h ↦
    (geometricallyIrreducible_of_forall_finite_separable f h).geometrically_irreducibleSpace _ _ _
      (.of_hasPullback _ _)
  tfae_have 3 → 1 := by
    intro h
    have : IsSepClosed ksep := IsSepClosure.sep_closed k
    exact (geometricallyIrreducible_iff_baseChange_fieldExtension k ksep f).mpr
      (geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed ksep _ _)
  tfae_finish

end AlgebraicGeometry
