/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/RegularMorphism/FppfLocalTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.FiniteLocallyFree.FpqcDescent
public import SchemeTheory.MoreOnMorphisms.RegularMorphism
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import SchemeTheory.MoreOnMorphisms.FppfLocalTarget
public import SchemeTheory.Varieties.Geometrically.RegularBaseChange
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Regular morphisms with locally Noetherian fibres are fppf local on the target

For a morphism of schemes, the property of having locally Noetherian fibres and being regular may
be tested after an fppf covering of the target.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isRegular_iff_flat_and_geometricallyRegularFibers`: a morphism is
  regular exactly when it is flat and all of its fibres are geometrically regular.
* `AlgebraicGeometry.isGeometricallyRegular_iff_of_isoOver`: geometric regularity over a field is
  invariant under an isomorphism over that field.
* `AlgebraicGeometry.isGeometricallyRegular_fiber_iff_of_isPullback`: a fibre with locally
  Noetherian source is geometrically regular exactly when the corresponding fibre of a base
  change along a morphism locally of finite type is.

## Implementation notes

Regularity of a morphism is defined pointwise, as flatness at a point together with geometric
regularity of the fibre at the corresponding point. The first result below repackages this as a
condition on the morphism and on each whole fibre, which is the form in which the source states
it; it holds with no Noetherian hypothesis, since both sides quantify over the same points.

The fibre of a base change is the base change of a fibre along the induced extension of residue
fields, which is finitely generated when the covering morphism is locally of finite presentation.
Geometric regularity is therefore transported by Tag 038W, whose hypotheses are exactly a
finitely generated extension and a locally Noetherian source — both available here, the latter
because having locally Noetherian fibres is part of the property. Flatness is fppf local on the
target by Tag 02L2 and locally Noetherian fibres by Tag 0392.

## References

* [Stacks Project, Tag 07RA](https://stacks.math.columbia.edu/tag/07RA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CommRingCat

universe u

namespace AlgebraicGeometry

/-- **Stacks Project, Tag 07R8**, the equivalence of conditions (1) and (2). A morphism of
schemes is regular exactly when it is flat and all of its fibres are geometrically regular. -/
@[ega "IV 17.5.2" "Restating clause", ega "IV 6.8.4" "more general"]
public theorem Scheme.Hom.isRegular_iff_flat_and_geometricallyRegularFibers {X Y : Scheme.{u}}
    (f : X ⟶ Y) :
    f.IsRegular ↔ Flat f ∧ ∀ y : Y, IsGeometricallyRegular (f.fiberToSpecResidueField y) := by
  constructor
  · intro hf
    refine ⟨(Flat.iff_flat_stalkMap f).2 fun x => (hf x).1, fun y z => ?_⟩
    let x := f.fiberι y z
    have hx : x = f.fiberι y z := rfl
    clear_value x
    have hxy : f x = y := by
      rw [hx]
      change (f.fiberι y ≫ f) z = y
      rw [f.fiber_fac]
      simp
    cases hxy
    have hz : f.asFiber x = z := by
      refine (f.fiberι (f x)).isEmbedding.injective ?_
      rw [Scheme.Hom.fiberι_asFiber]
      exact hx
    simpa [hz] using (hf x).2
  · rintro ⟨hflat, hgeom⟩ x
    exact ⟨(Flat.iff_flat_stalkMap f).mp hflat x, hgeom (f x) (f.asFiber x)⟩

/-- Geometric regularity over a field passes along an isomorphism over that field. -/
private theorem isGeometricallyRegular_of_isoOver {k : Type u} [Field k] {X Z : Scheme.{u}}
    (i : X ≅ Z) (f : X ⟶ Spec (.of k)) (f' : Z ⟶ Spec (.of k)) (hi : f = i.hom ≫ f')
    (hf : IsGeometricallyRegular f') : IsGeometricallyRegular f := by
  have h₁ : f ≫ 𝟙 (Spec (.of k)) = i.hom ≫ f' := by simpa using hi
  intro x K _ _ _ _ x'' hx''
  let φ : Spec (.of K) ⟶ Spec (.of k) := Spec.map (ofHom (algebraMap k K))
  have h₂ : φ ≫ 𝟙 (Spec (.of k)) = 𝟙 (Spec (.of K)) ≫ φ := by simp
  let q : pullback f φ ⟶ pullback f' φ := pullback.map f φ f' φ i.hom (𝟙 _) (𝟙 _) h₁ h₂
  have _ : IsIso q := pullback.map_isIso f φ f' φ i.hom (𝟙 _) (𝟙 _) h₁ h₂
  have hcomp : q ≫ pullback.fst f' φ = pullback.fst f φ ≫ i.hom := by
    change pullback.lift (pullback.fst f φ ≫ i.hom) (pullback.snd f φ ≫ 𝟙 _) _ ≫
      pullback.fst f' φ = _
    rw [pullback.lift_fst]
  have hx' : pullback.fst f' φ (q x'') = i.hom x := by
    rw [← hx'', ← Scheme.Hom.comp_apply, hcomp, Scheme.Hom.comp_apply]
  have _ : IsRegularLocalRing ((pullback f' φ).presheaf.stalk (q x'')) :=
    hf (i.hom x) K (q x'') hx'
  exact IsRegularLocalRing.of_ringEquiv (asIso (q.stalkMap x'')).commRingCatIsoToRingEquiv

/-- Geometric regularity over a field is invariant under an isomorphism over that field. -/
public theorem isGeometricallyRegular_iff_of_isoOver {k : Type u} [Field k] {X Z : Scheme.{u}}
    (i : X ≅ Z) (f : X ⟶ Spec (.of k)) (f' : Z ⟶ Spec (.of k)) (hi : f = i.hom ≫ f') :
    IsGeometricallyRegular f ↔ IsGeometricallyRegular f' :=
  ⟨isGeometricallyRegular_of_isoOver i.symm f' f (by simp [hi]),
    isGeometricallyRegular_of_isoOver i f f' hi⟩

/-- For a cartesian square whose right-hand morphism is locally of finite type, a fibre of the
left-hand morphism is geometrically regular exactly when the corresponding fibre above is. -/
public theorem isGeometricallyRegular_fiber_iff_of_isPullback {X Y U V : Scheme.{u}}
    {f : X ⟶ Y} {g : U ⟶ Y} {fst : V ⟶ X} {snd : V ⟶ U} (h : IsPullback fst snd f g)
    [LocallyOfFiniteType g] (x : U) (hnoeth : IsLocallyNoetherian (f.fiber (g x))) :
    IsGeometricallyRegular (snd.fiberToSpecResidueField x) ↔
      IsGeometricallyRegular (f.fiberToSpecResidueField (g x)) := by
  let _ : Algebra (Y.residueField (g x)) (U.residueField x) :=
    (g.residueFieldMap x).hom.toAlgebra
  have _ : Algebra.EssFiniteType (Y.residueField (g x)) (U.residueField x) := by
    change ((IsLocalRing.ResidueField.map (g.stalkMap x).hom)).EssFiniteType
    exact RingHom.EssFiniteType.residueFieldMap (LocallyOfFiniteType.stalkMap g x)
  have _ : IsLocallyNoetherian (f.fiber (g x)) := hnoeth
  have hpb := isPullback_fiberToSpecResidueField_of_isPullback h x
  refine (isGeometricallyRegular_iff_of_isoOver hpb.isoPullback _ _
    hpb.isoPullback_hom_snd.symm).trans ?_
  exact (geometricallyRegular_baseChange_iff (Y.residueField (g x)) (U.residueField x)
    (f.fiber (g x)) (f.fiberToSpecResidueField (g x))).symm

end AlgebraicGeometry
