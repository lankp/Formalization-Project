/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometrically/ConnectedPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Preliminaries.CommutativeAlgebra.GeometricallyIrreducible.Tower
public import Preliminaries.Fields.AlgebraicClosure
public import SchemeTheory.Varieties.Geometrically.ConnectedCriterion
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Connected schemes over a field with a distinguished point

A connected scheme over a field `k` is geometrically connected if `k` is algebraically closed in the
residue field of one of its points, in particular if it has a `k`-rational point.

## Main results

* `AlgebraicGeometry.geometricallyConnected_of_connectedSpace_of_algebraicClosure_eq_bot`: the
  statement for a point in whose residue field `k` is algebraically closed.
* `AlgebraicGeometry.geometricallyConnected_of_connectedSpace_of_section`: the statement for a
  rational point.

## References

* [Stacks Project, Tag 04KV](https://stacks.math.columbia.edu/tag/04KV)
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- A geometrically irreducible morphism is geometrically connected. -/
private lemma geometricallyConnected_of_geometricallyIrreducible {X S : Scheme.{u}} (f : X ⟶ S)
    [GeometricallyIrreducible f] : GeometricallyConnected f where
  geometrically_connectedSpace _ _ y Z fst snd hp :=
    have : IrreducibleSpace Z :=
      GeometricallyIrreducible.geometrically_irreducibleSpace y fst snd hp
    inferInstance

/-- Let `f : X ⟶ Spec k`. The morphism of spectra defined by the homomorphism from `k` to the
residue field of `X` at `x` is the restriction of `f` to that point. -/
private lemma specMap_residueFieldMap_eq_fromSpecResidueField_comp {k : CommRingCat.{u}}
    {X : Scheme.{u}} (f : X ⟶ Spec k) (x : X) :
    have : (f x).asIdeal.IsPrime := (f x).isPrime
    Spec.map (CommRingCat.ofHom (algebraMap k (f x).asIdeal.ResidueField) ≫
      (Scheme.Spec.residueFieldIso k (f x)).inv ≫ f.residueFieldMap x) =
      X.fromSpecResidueField x ≫ f := by
  intro _
  rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField, Spec.map_comp, Spec.map_comp,
    Category.assoc]

/-- A connected scheme over a field is geometrically connected if the field is algebraically closed
in the residue field of one of its points. -/
@[stacks 04KV "point with algebraically closed base field"]
theorem geometricallyConnected_of_connectedSpace_of_algebraicClosure_eq_bot
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [ConnectedSpace X] (x : X)
    (h : let : (f x).asIdeal.IsPrime := (f x).isPrime
      let := ((CommRingCat.ofHom (algebraMap k (f x).asIdeal.ResidueField)) ≫
        (Scheme.Spec.residueFieldIso (.of k) (f x)).inv ≫
        f.residueFieldMap x).hom.toAlgebra
      IsAlgClosedIn k (X.residueField x)) :
    GeometricallyConnected f := by
  let : (f x).asIdeal.IsPrime := (f x).isPrime
  let := ((CommRingCat.ofHom (algebraMap k (f x).asIdeal.ResidueField)) ≫
    (Scheme.Spec.residueFieldIso (.of k) (f x)).inv ≫
    f.residueFieldMap x).hom.toAlgebra
  have := Algebra.IsGeometricallyIrreducible.of_algebraicClosure_eq_bot _ _ h
  have : GeometricallyConnected (X.fromSpecResidueField x ≫ f) := by
    rw [← specMap_residueFieldMap_eq_fromSpecResidueField_comp]
    exact geometricallyConnected_of_geometricallyIrreducible
      (Spec.map (CommRingCat.ofHom (algebraMap k (X.residueField x))))
  exact geometricallyConnected_of_comp_of_connectedSpace k (X.fromSpecResidueField x) f

/-- A connected scheme over a field with a rational point is geometrically connected. -/
@[stacks 04KV "rational-point consequence", sga "3 VIA 2.1.2" "Y = Spec of field ext"]
theorem geometricallyConnected_of_connectedSpace_of_section
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [ConnectedSpace X] (s : Spec (.of k) ⟶ X) (hs : s ≫ f = 𝟙 _) :
    GeometricallyConnected f := by
  have : GeometricallyConnected (s ≫ f) := by
    rw [hs]
    refine ⟨fun K _ y Z fst snd hp ↦ ?_⟩
    have := hp.isIso_snd_of_isIso
    exact (asIso snd).symm.schemeIsoToHomeo.connectedSpace_iff.mp inferInstance
  exact geometricallyConnected_of_comp_of_connectedSpace k s f

end AlgebraicGeometry
