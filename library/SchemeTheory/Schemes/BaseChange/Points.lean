/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/BaseChange/Points.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Preliminaries.Tags.StacksAttribute

/-!
# Points of a fibre product of schemes

A point of `X ×_S Y` is a triple `(x, y, s)` of points over one another with a prime of `κ(x)
⊗_{κ(s)} κ(y)`; this is Mathlib's `AlgebraicGeometry.Scheme.Pullback.carrierEquiv`. The residue
field of the point is the residue field of the prime.

## Main results

* `AlgebraicGeometry.Scheme.Pullback.isIso_residueFieldMap_specTensorTo_comp_residueFieldIso`: the
  statement on residue fields.

## References

* [Stacks Project, Tag 01JT](https://stacks.math.columbia.edu/tag/01JT)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Pullback

open AlgebraicGeometry

add_to_stacks 01JT "points" AlgebraicGeometry.Scheme.Pullback.carrierEquiv
add_to_sga "3 V 7.3" "partial" AlgebraicGeometry.Scheme.Pullback.carrierEquiv
add_to_ega "I 3.4.9" "partial" AlgebraicGeometry.Scheme.Pullback.carrierEquiv

/-- A map `f` from a field to `κ(x)` is an isomorphism if `Spec κ(x) ⟶ X` factors through `Spec
f`. -/
private lemma isIso_of_specMap_comp_eq_fromSpecResidueField
    {X : Scheme.{u}} (x : X) {K : Type u} [Field K]
    (f : CommRingCat.of K ⟶ X.residueField x) (a : Spec (.of K) ⟶ X)
    (h : Spec.map f ≫ a = X.fromSpecResidueField x) : IsIso f := by
  obtain ⟨⟨y, k⟩, rfl⟩ := (Scheme.SpecToEquivOfField K X).symm.surjective a
  simp only [Scheme.SpecToEquivOfField_symm_apply] at h
  have hy := congrArg (fun m : Spec (X.residueField x) ⟶ X ↦ m default) h
  simp only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at hy
  subst y
  have : Mono f := ConcreteCategory.mono_of_injective f f.hom.injective
  have : IsSplitEpi f := ⟨⟨k, by
    simpa only [← Spec.map_inj, Spec.map_comp, Spec.map_id,
      ← cancel_mono (X.fromSpecResidueField x), Category.assoc, Category.id_comp] using h⟩⟩
  exact isIso_of_mono_of_isSplitEpi f

variable {X Y S : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S}

/-- For a point of the fibre product given by a prime `p` of `κ(x) ⊗[κ(s)] κ(y)`, the map from the
residue field of the point to the residue field of `p` is an isomorphism. -/
@[stacks 01JT "residue fields"]
theorem isIso_residueFieldMap_specTensorTo_comp_residueFieldIso
    (T : Scheme.Pullback.Triplet f g) (p : Spec T.tensor) :
    IsIso (T.SpecTensorTo.residueFieldMap p ≫
      (Scheme.Spec.residueFieldIso T.tensor p).hom) := by
  have : IsIso (T.SpecTensorTo.residueFieldMap p) :=
    isIso_of_specMap_comp_eq_fromSpecResidueField p _ _
      (T.Spec_ofPointTensor_SpecTensorTo p)
  infer_instance

end AlgebraicGeometry.Scheme.Pullback
