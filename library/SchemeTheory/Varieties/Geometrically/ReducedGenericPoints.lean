/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometrically/ReducedGenericPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Preliminaries.CommutativeAlgebra.GeometricallyReduced.Basic
public import Preliminaries.CommutativeAlgebra.Nilpotent.GeometricallyReduced
public import Preliminaries.CommutativeAlgebra.Separable.TFAE
public import SchemeTheory.Schemes.Pullback.StalkFromSpecStalk
public import SchemeTheory.Varieties.Geometrically.Reduced
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Geometric reducedness and generic points

A reduced scheme over a field is geometrically reduced if it is so at the generic points of its
irreducible components. At a single point with reduced local ring, the generic points specializing
to it suffice.

## Main results

* `AlgebraicGeometry.isGeometricallyReducedAt_of_isReduced_stalk_of_genericPoints`: the statement
  at a point.
* `AlgebraicGeometry.geometricallyReduced_of_isGeometricallyReducedAt_genericPoints`: the global
  statement.

## References

* [Stacks Project, Tag 04KS](https://stacks.math.columbia.edu/tag/04KS)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

open scoped TensorProduct

universe u

/-- In a quasi-sober space, a point with no proper generalization is the generic point of an
irreducible component. -/
private lemma mem_genericPoints_of_forall_generalization_eq
    {T : Type*} [TopologicalSpace T] [QuasiSober T] (z : T)
    (hz : ∀ y : T, y ⤳ z → y = z) : z ∈ genericPoints T := by
  obtain ⟨Z, hZ, hsub⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible (closure ({z} : Set T))
      isIrreducible_singleton.closure
  have hzZ : z ∈ Z := hsub (subset_closure (Set.mem_singleton z))
  obtain ⟨η, hη⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents Z hZ)
  change closure {z} ∈ irreducibleComponents T
  rwa [← hz η (hη.specializes hzZ), hη]

/-- The image in `X` of a minimal prime of the local ring at `x` is the generic point of an
irreducible component. -/
private lemma fromSpecStalk_mem_genericPoints {X : Scheme.{u}} (x : X)
    (y : Spec (X.presheaf.stalk x)) (hy : y.asIdeal ∈ minimalPrimes (X.presheaf.stalk x)) :
    X.fromSpecStalk x y ∈ genericPoints X := by
  refine mem_genericPoints_of_forall_generalization_eq _ fun z hz ↦ ?_
  have hx : X.fromSpecStalk x y ⤳ x := by
    simpa using Scheme.range_fromSpecStalk.le (Set.mem_range_self y)
  obtain ⟨w, rfl⟩ := Scheme.range_fromSpecStalk.ge (hz.trans hx)
  have hle : w.asIdeal ≤ y.asIdeal := (PrimeSpectrum.le_iff_specializes w y).mpr
    ((X.fromSpecStalk x).isEmbedding.isInducing.specializes_iff.mp hz)
  exact congrArg _ (PrimeSpectrum.ext (le_antisymm hle (hy.2 ⟨w.isPrime, bot_le⟩ hle)))

/-- For a homomorphism `α : k → S`, the homomorphism from `k` to the local ring of `Spec S` at a
point induced by the morphism `Spec S ⟶ Spec k` is `α` followed by `S → 𝒪_{Spec S, y}`. -/
private lemma stalkMap_comp_algebraMap_of_eq_specMap {k S : CommRingCat.{u}} (α : k ⟶ S)
    (g : Spec S ⟶ Spec k) (hg : g = Spec.map α) (y : Spec S) :
    StructureSheaf.toStalk k (g y) ≫ g.stalkMap y = α ≫ StructureSheaf.toStalk S y := by
  subst hg
  exact stalkMap_toStalk α y

/-- If a `k`-scheme is geometrically reduced at the image of a prime `q` of the local ring at `x`,
then the localization of that local ring at `q` is geometrically reduced over `k`. -/
private lemma isGeometricallyReduced_localization_of_isGeometricallyReducedAt
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X)
    (q : Ideal (X.presheaf.stalk x)) [hq : q.IsPrime]
    (h : IsGeometricallyReducedAt f (X.fromSpecStalk x ⟨q, hq⟩)) :
    let : Algebra k (X.presheaf.stalk x) :=
      let : Algebra k ((Spec (.of k)).presheaf.stalk (f.base x)) :=
        StructureSheaf.stalkAlgebra k (f.base x)
      ((f.stalkMap x).hom.comp
        (algebraMap k ((Spec (.of k)).presheaf.stalk (f.base x)))).toAlgebra
    Algebra.IsGeometricallyReduced k (Localization.AtPrime q) := by
  intro _
  let y : Spec (X.presheaf.stalk x) := ⟨q, hq⟩
  let j := X.fromSpecStalk x
  let S := X.presheaf.stalk x
  let T := X.presheaf.stalk (j y)
  let C := (Spec S).presheaf.stalk y
  let : Algebra k T :=
    let : Algebra k ((Spec (.of k)).presheaf.stalk (f (j y))) :=
      StructureSheaf.stalkAlgebra k (f (j y))
    ((f.stalkMap (j y)).hom.comp
      (algebraMap k ((Spec (.of k)).presheaf.stalk (f (j y))))).toAlgebra
  have : Algebra.IsGeometricallyReduced k T :=
    (isGeometricallyReducedAt_iff_isGeometricallyReduced_stalk f (j y)).mp h
  let : Algebra S C := StructureSheaf.stalkAlgebra S y
  let : Algebra k C := ((algebraMap S C).comp (algebraMap k S)).toAlgebra
  have : IsScalarTower k S C := .of_algebraMap_eq' rfl
  have : IsLocalization.AtPrime C q := StructureSheaf.IsLocalization.to_stalk S y
  let α : .of k ⟶ S := StructureSheaf.toStalk k (f x) ≫ f.stalkMap x
  have hj : j ≫ f = Spec.map α := by
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, Spec.fromSpecStalk_eq']
    exact (Spec.map_comp _ _).symm
  have hC := stalkMap_comp_algebraMap_of_eq_specMap α _ hj y
  rw [Scheme.Hom.stalkMap_comp] at hC
  have := flat_fromSpecStalk X x
  have := isIso_stalkMap_of_flat_isPreimmersion j y
  let e : T ≃ₐ[k] C := .ofRingEquiv (f := (asIso (j.stalkMap y)).commRingCatIsoToRingEquiv)
    fun a ↦ congrArg (fun q ↦ q.hom a) hC
  let e' : Localization.AtPrime q ≃ₐ[k] C :=
    (IsLocalization.algEquiv q.primeCompl _ C).restrictScalars k
  exact .of_injective (f := (e'.trans e.symm).toAlgHom) (e'.trans e.symm).injective

/-- A scheme over a field is geometrically reduced at a point `x` if the local ring at `x` is
reduced and the scheme is geometrically reduced at the generic points of the irreducible components
through `x`. -/
@[stacks 04KS "geometric_reducedness_at_point_of_generic_points"]
theorem isGeometricallyReducedAt_of_isReduced_stalk_of_genericPoints
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X)
    (hx : _root_.IsReduced (X.presheaf.stalk x))
    (hgeneric : ∀ x' : X, x' ∈ genericPoints X → x' ⤳ x →
      IsGeometricallyReducedAt f x') :
    IsGeometricallyReducedAt f x := by
  rw [isGeometricallyReducedAt_iff_isGeometricallyReduced_stalk]
  let : Algebra k (X.presheaf.stalk x) :=
    let : Algebra k ((Spec (.of k)).presheaf.stalk (f.base x)) :=
      StructureSheaf.stalkAlgebra k (f.base x)
    ((f.stalkMap x).hom.comp
      (algebraMap k ((Spec (.of k)).presheaf.stalk (f.base x)))).toAlgebra
  apply Algebra.IsGeometricallyReduced.of_forall_minimalPrimes
  intro q hq hqmin
  exact isGeometricallyReduced_localization_of_isGeometricallyReducedAt f x q
    (hgeneric _ (fromSpecStalk_mem_genericPoints x ⟨q, hq⟩ hqmin)
      (Scheme.range_fromSpecStalk.le (Set.mem_range_self _)))

/-- A reduced scheme over a field is geometrically reduced if it is so at the generic points of its
irreducible components. -/
@[stacks 04KS "geometric_reducedness_of_generic_points"]
lemma geometricallyReduced_of_isGeometricallyReducedAt_genericPoints
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsReduced X]
    (h : ∀ x : X, x ∈ genericPoints X → IsGeometricallyReducedAt f x) :
    GeometricallyReduced f :=
  (geometricallyReduced_iff_forall_isGeometricallyReducedAt f).2 fun x ↦
    isGeometricallyReducedAt_of_isReduced_stalk_of_genericPoints f x
      inferInstance fun x' hx' _ ↦ h x' hx'

end AlgebraicGeometry
