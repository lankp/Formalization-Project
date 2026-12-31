/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FieldFibreFiniteDecent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FieldFibreTopologicalDimension
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreDiscreteDecent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreEquivalences
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreInducing

/-!
# Finite fibers of a morphism of decent algebraic spaces

Let `f : X ⟶ Y` be a morphism of decent algebraic spaces locally of finite type and `Spec k ⟶ Y` a
field-valued point.  If the fiber of `|f|` over its image is finite, then `|X_k|` is finite.

## Main results

* `AlgebraicGeometry.Space.finite_preimage_pointsMap_of_mono_of_isQuasiFiniteAt`: the points of a
  fiber product with a one-point space over a point at which `f` is quasi-finite.
* `AlgebraicGeometry.Space.finite_fibre_pointsMap_fst_fieldFibre`: the points of `X_k` over a
  point at which `f` is quasi-finite.
* `AlgebraicGeometry.Space.finite_univ_points_fieldFibre_of_finite_setFibre_of_isDecent`: the
  statement above (Stacks 0ACK, (1) implies (4)).

## References

* [Stacks Project, Tag 0AC7](https://stacks.math.columbia.edu/tag/0AC7)
* [Stacks Project, Tag 0AC8](https://stacks.math.columbia.edu/tag/0AC8)
* [Stacks Project, Tag 0ACK](https://stacks.math.columbia.edu/tag/0ACK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `W` be the fiber product of `f : X ⟶ Y` and `Z ⟶ Y`, where `|Z|` has at most one point.  If
`f` is quasi-finite at `x` and the image of `x` is represented by a monomorphism from the spectrum
of a field, then `W` has finitely many points over `x`. -/
theorem finite_preimage_pointsMap_of_mono_of_isQuasiFiniteAt (D : PointsFibresDiagram B S hS)
    (hZ : Subsingleton (points B S hS D.Z)) (x : points B S hS D.X)
    (hy : HasMonomorphicFieldRepresentative B S hS D.Y (pointsMap B S hS D.X D.f x))
    (hx : IsQuasiFiniteAt B S hS D.f x) :
    (pointsMap B S hS D.W D.p ⁻¹' {x}).Finite := by
  by_cases hex : ∃ z : points B S hS D.Z,
      pointsMap B S hS D.X D.f x = pointsMap B S hS D.Z D.g z
  · obtain ⟨z, h⟩ := hex
    have hy' : HasMonomorphicFieldRepresentative B S hS D.Y
        (pointsMap B S hS D.Z D.g z) := by rw [← h]; exact hy
    have heq : pointsMap B S hS D.W D.p ⁻¹' {x} = fibrePoints D x z h := by
      ext w
      exact ⟨fun hw ↦ ⟨hw, hZ.elim _ _⟩, fun hw ↦ hw.1⟩
    rw [heq, ← fibrePoints_flip D x z h]
    exact finite_fibrePoints_of_mono_of_isQuasiFiniteAt D.flip z x h.symm hy' hx
  · have hempty : pointsMap B S hS D.W D.p ⁻¹' {x} = (∅ : Set (points B S hS D.W)) := by
      ext w
      refine ⟨fun hw ↦ hex ⟨pointsMap B S hS D.W D.q w, ?_⟩, fun hw ↦ hw.elim⟩
      rw [show x = pointsMap B S hS D.W D.p w from hw.symm, ← pointsMap_comp_apply,
        ← pointsMap_comp_apply, D.isPullback.w]
    rw [hempty]
    exact Set.finite_empty

/-- Let `Y` be decent and `X_k` the fiber of `f : X ⟶ Y` over a field-valued point.  If `f` is
quasi-finite at `x`, then `X_k` has finitely many points over `x`. -/
theorem finite_fibre_pointsMap_fst_fieldFibre (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (p : FieldValuedPoint B S hS Y)
    (hYdec : IsDecentSpace B S hS Y) (x : points B S hS X)
    (hx : IsQuasiFiniteAt B S hS f x) :
    (pointsMap B S hS (fieldFibre B S hS f p)
      (pullback.fst f (fieldMorphism B S hS Y p)) ⁻¹' {x}).Finite :=
  have hsub : Subsingleton (points B S hS (yoneda.obj p.siteObject)) :=
    have : Subsingleton ((BigFppfOver.toScheme B S hS).obj p.siteObject) :=
      subsingleton_toScheme_siteObject B S hS Y p
    (pointsEquivScheme B S hS p.siteObject).subsingleton
  finite_preimage_pointsMap_of_mono_of_isQuasiFiniteAt B S hS
    { W := fieldFibre B S hS f p
      Z := yoneda.obj p.siteObject
      X := X
      Y := Y
      W_isAlgebraicSpace := isAlgebraicSpace_pullback B S hS f (fieldMorphism B S hS Y p) hX
        (isAlgebraicSpace_yoneda B S hS p.siteObject) hY
      Z_isAlgebraicSpace := isAlgebraicSpace_yoneda B S hS p.siteObject
      X_isAlgebraicSpace := hX
      Y_isAlgebraicSpace := hY
      q := pullback.snd f (fieldMorphism B S hS Y p)
      p := pullback.fst f (fieldMorphism B S hS Y p)
      f := f
      g := fieldMorphism B S hS Y p
      isPullback := IsPullback.of_hasPullback f (fieldMorphism B S hS Y p) }
    hsub x (hYdec.hasMonomorphicFieldRepresentative B S hS Y _) hx

/-- **Stacks 0ACK**, (1) implies (4) for decent spaces.  Let `f : X ⟶ Y` be a morphism of decent
algebraic spaces locally of finite type.  If the fiber of `|f|` over a field-valued point is finite,
then `|X_k|` is finite. -/
@[stacks 0ACK "condition (1) implies condition (4) for decent spaces"]
theorem finite_univ_points_fieldFibre_of_finite_setFibre_of_isDecent
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (p : FieldValuedPoint B S hS Y) (hft : IsLocallyOfFiniteType B S hS f)
    (hXdec : IsDecentSpace B S hS X)
    (hYdec : IsDecentSpace B S hS Y) (hfinite : (setFibre B S hS f p).Finite) :
    (Set.univ : Set (points B S hS (fieldFibre B S hS f p))).Finite := by
  obtain ⟨q, hqclass, hmono, hqc⟩ := hYdec (p.class B S hS Y)
  have hset : setFibre B S hS f q = setFibre B S hS f p :=
    setFibre_eq_of_class_eq B S hS f p q hqclass
  have hfinq : (Set.univ : Set (points B S hS (fieldFibre B S hS f q))).Finite :=
    have : Finite (setFibre B S hS f q) := by rw [hset]; exact hfinite
    have : Finite (points B S hS (fieldFibre B S hS f q)) :=
      Finite.of_equiv _ (homeomorphSetFibre B S hS hX hY f q hmono hqc).toEquiv.symm
    Set.finite_univ
  have hdisc : IsDiscreteFieldFibrePoints B S hS f q :=
    discreteTopology_points_fieldFibre_of_finite_of_isDecent B S hS hX hY f q hft
      (isDecent_of_isDecentSpace_source B S hS hX hY f hXdec) hfinq
  have h8 : IsQuasiFiniteAboveFieldValuedPoint B S hS f p :=
    (isQuasiFiniteAboveFieldValuedPoint_iff_of_class_eq B S hS f p q hqclass).mp
      ((isDiscreteFieldFibrePoints_iff_isQuasiFiniteAboveFieldValuedPoint B S hS hX hY hft
        q).mp hdisc)
  refine Set.Finite.subset (hfinite.biUnion fun x hx ↦
    finite_fibre_pointsMap_fst_fieldFibre B S hS hX hY f p hYdec x (h8 x hx)) ?_
  intro w _
  exact Set.mem_biUnion
    (show pointsMap B S hS (fieldFibre B S hS f p)
        (pullback.fst f (fieldMorphism B S hS Y p)) w ∈ setFibre B S hS f p from by
      rw [← range_pointsMap_fst_fieldFibre B S hS f p]
      exact Set.mem_range_self w) rfl

end AlgebraicGeometry.Space

end
