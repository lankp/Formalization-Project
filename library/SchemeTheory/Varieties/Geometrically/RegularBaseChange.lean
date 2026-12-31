/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometrically/RegularBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.TensorProduct.Finite
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom
public import Preliminaries.Fields.Flat.FaithfullyFlat.Basic
public import SchemeTheory.Varieties.Geometrically.BaseChange
public import SchemeTheory.Varieties.Geometrically.Regular
public import SchemeTheory.Varieties.Geometrically.RegularNoetherian

/-!
# Geometric regularity after a field extension

A locally Noetherian scheme over a field is geometrically regular, at a point or everywhere, if and
only if its base change along a finitely generated field extension is.

## Main results

* `AlgebraicGeometry.geometricallyRegularAt_baseChange_iff`: the statement at a point.
* `AlgebraicGeometry.geometricallyRegular_baseChange_iff`: the global statement.

## References

* [Stacks Project, Tag 038W](https://stacks.math.columbia.edu/tag/038W)
-/

@[expose] public section

open CategoryTheory Limits CommRingCat

namespace AlgebraicGeometry

open scoped TensorProduct

universe u

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Two extensions `k'` and `E` of a field `k`, the second finite, have a common extension that is
finitely generated over `k'`. -/
private lemma exists_common_extension_essFiniteType
    (k k' E : Type u) [Field k] [Field k'] [Field E]
    [Algebra k k'] [Algebra k E] [Module.Finite k E] :
    ∃ (M : Type u) (_ : Field M) (_ : Algebra k M) (_ : Algebra k' M)
      (_ : Algebra E M), Algebra.EssFiniteType k' M ∧
        IsScalarTower k k' M ∧ IsScalarTower k E M := by
  let T := k' ⊗[k] E
  have : Module.Finite k' T := Module.Finite.base_change k k' E
  obtain ⟨m, hm⟩ := Ideal.exists_maximal T
  have : Module.Finite k' (T ⧸ m) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ k' m).toLinearMap Ideal.Quotient.mk_surjective
  exact ⟨T ⧸ m, Ideal.Quotient.field m, inferInstance, inferInstance, inferInstance,
    Algebra.EssFiniteType.of_finiteType k' _, inferInstance, inferInstance⟩

/-- If a scheme is geometrically regular at `x`, then its base change along a finitely generated
field extension is geometrically regular at every point above `x`. -/
private lemma isGeometricallyRegularAt_baseChange_of_isGeometricallyRegularAt
    (k k' : Type u) [Field k] [Field k'] [Algebra k k']
    [Algebra.EssFiniteType k k']
    (X : Scheme.{u}) [IsLocallyNoetherian X]
    (f : X ⟶ Spec (.of k)) (x : X)
    (x' : (pullback f (Spec.map (ofHom (algebraMap k k'))) : Scheme.{u}))
    (hx' : pullback.fst f (Spec.map (ofHom (algebraMap k k'))) x' = x)
    (h : IsGeometricallyRegularAt f x) :
    IsGeometricallyRegularAt
      (pullback.snd f (Spec.map (ofHom (algebraMap k k')))) x' := by
  let φ : Spec (.of k') ⟶ Spec (.of k) := Spec.map (ofHom (algebraMap k k'))
  intro L _ _ hL ψ z hz
  let : Algebra k L := ((algebraMap k' L).comp (algebraMap k k')).toAlgebra
  have : IsScalarTower k k' L := .of_algebraMap_eq' rfl
  have : Algebra.EssFiniteType k L := Algebra.EssFiniteType.comp k k' L
  let μ : Spec (.of L) ⟶ Spec (.of k) := Spec.map (ofHom (algebraMap k L))
  have hcomp : ψ ≫ φ = μ := specMap_algebraMap_comp k k' L
  let e := iteratedBaseChangeIso f φ ψ μ hcomp
  have hz' : pullback.fst f μ (e.hom z) = x := by
    rw [← hx', ← hz]
    exact congrArg (fun g ↦ g.base.hom z) (iteratedBaseChangeIso_fst f φ ψ μ hcomp)
  have : IsRegularLocalRing ((pullback f μ).presheaf.stalk (e.hom z)) := h L (e.hom z) hz'
  exact IsRegularLocalRing.of_ringEquiv (asIso (e.hom.stalkMap z)).commRingCatIsoToRingEquiv

/-- If the base change of a scheme along a finitely generated field extension is geometrically
regular at a point above `x`, then the scheme is geometrically regular at `x`. -/
private lemma isGeometricallyRegularAt_of_baseChange
    (k k' : Type u) [Field k] [Field k'] [Algebra k k']
    [Algebra.EssFiniteType k k']
    (X : Scheme.{u}) [IsLocallyNoetherian X]
    (f : X ⟶ Spec (.of k)) (x : X)
    (x' : (pullback f (Spec.map (ofHom (algebraMap k k'))) : Scheme.{u}))
    (hx' : pullback.fst f (Spec.map (ofHom (algebraMap k k'))) x' = x)
    (h : IsGeometricallyRegularAt
      (pullback.snd f (Spec.map (ofHom (algebraMap k k')))) x') :
    IsGeometricallyRegularAt f x := by
  apply ((geometricallyRegularAt_tfae k X f x).out 2 1).mp
  intro E _ _ _ _ y hy
  let ψ : Spec (.of E) ⟶ Spec (.of k) := Spec.map (ofHom (algebraMap k E))
  have : UniversallyInjective ψ := universallyInjective_specMap_of_isPurelyInseparable k E
  obtain ⟨M, _, _, _, _, _, _, _⟩ := exists_common_extension_essFiniteType k k' E
  let χ : Spec (.of M) ⟶ Spec (.of k') := Spec.map (ofHom (algebraMap k' M))
  let χ' : Spec (.of M) ⟶ Spec (.of E) := Spec.map (ofHom (algebraMap E M))
  have hχ := specMap_algebraMap_comp k k' M
  have hχ' := specMap_algebraMap_comp k E M
  obtain ⟨z, hz, rfl⟩ :=
    exists_iteratedBaseChangeComparison_eq f _ ψ χ χ' _ hχ hχ' x' y (hx'.trans hy.symm)
  let r := iteratedBaseChangeComparison f _ ψ χ χ' _ hχ hχ'
  have : Flat r := flat_iteratedBaseChangeComparison f _ ψ χ χ' _ hχ hχ'
  have : IsRegularLocalRing ((pullback _ χ).presheaf.stalk z) := h M z hz
  have : Algebra.EssFiniteType k E := .of_finiteType k E
  have : IsLocallyNoetherian (pullback f ψ) :=
    (isLocallyNoetherian_baseChange_iff k E X f).mp inferInstance
  algebraize [(r.stalkMap z).hom]
  have : Module.Flat _ _ := Flat.stalkMap r z
  have : IsLocalHom (algebraMap ((pullback f ψ).presheaf.stalk (r z)) _) := r.toLRSHom.prop z
  exact .of_flat_of_isLocalHom (R := (pullback f ψ).presheaf.stalk (r z))
    ((pullback _ χ).presheaf.stalk z)

/-- Let `x'` be a point above `x` in the base change of a locally Noetherian scheme along a finitely
generated field extension. The scheme is geometrically regular at `x` if and only if the base change
is so at `x'`. -/
@[stacks 038W "pointwise equivalence"]
theorem geometricallyRegularAt_baseChange_iff
    (k k' : Type u) [Field k] [Field k'] [Algebra k k']
    [Algebra.EssFiniteType k k']
    (X : Scheme.{u}) [IsLocallyNoetherian X]
    (f : X ⟶ Spec (.of k)) (x : X) :
    let g : Spec (.of k') ⟶ Spec (.of k) :=
      Spec.map (ofHom (algebraMap k k'))
    ∀ (x' : (pullback f g : Scheme.{u})),
      pullback.fst f g x' = x →
        (IsGeometricallyRegularAt f x ↔
          IsGeometricallyRegularAt (pullback.snd f g) x') := by
  intro g x' hx'
  exact ⟨isGeometricallyRegularAt_baseChange_of_isGeometricallyRegularAt k k' X f x x' hx',
    isGeometricallyRegularAt_of_baseChange k k' X f x x' hx'⟩

/-- A locally Noetherian scheme over a field is geometrically regular if and only if its base change
along a finitely generated field extension is. -/
@[stacks 038W "global equivalence"]
theorem geometricallyRegular_baseChange_iff
    (k k' : Type u) [Field k] [Field k'] [Algebra k k']
    [Algebra.EssFiniteType k k']
    (X : Scheme.{u}) [IsLocallyNoetherian X]
    (f : X ⟶ Spec (.of k)) :
    let g : Spec (.of k') ⟶ Spec (.of k) :=
      Spec.map (ofHom (algebraMap k k'))
    IsGeometricallyRegular f ↔
      IsGeometricallyRegular (pullback.snd f g) := by
  intro g
  refine ⟨fun h x' ↦ (geometricallyRegularAt_baseChange_iff k k' X f _ x' rfl).mp (h _),
    fun h x ↦ ?_⟩
  obtain ⟨x', hx'⟩ := (pullback.fst f g).surjective x
  exact (geometricallyRegularAt_baseChange_iff k k' X f x x' hx').mpr (h x')

end AlgebraicGeometry
