/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/CohenMacaulay/FibreDimensionSpecialization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.FibrewiseDenseRelativeDimension
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Equidimensional
public import SchemeTheory.Varieties.GeometricFieldChange.QuasiFiniteCodimensionOne

/-!
# Fibre dimension along a specialization

## Main results

* `AlgebraicGeometry.topologicalKrullDimAt_fiber_eq_of_specialization_of_mem_genericPoints`: for a
  flat morphism locally of finite presentation, the local dimension of the fibres is the same at
  `x'` and at a specialization `x` that is a generic point of its fibre.
* `AlgebraicGeometry.isNowhereDense_fiberι_preimage_iff_of_isHomeomorph`: being nowhere dense in the
  fibres is invariant under homeomorphisms of source and target.

## References

* [Stacks Project, Tag 054U](https://stacks.math.columbia.edu/tag/054U)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Let `f` be flat and locally of finite presentation, and let `x' ⤳ x` be a specialization such
that `x` is a generic point of an irreducible component of its fibre.  Then the local dimensions of
the fibres at `x'` and at `x` are equal.  See also [EGA IV, 12.2.1.1]. -/
@[stacks 054U]
public theorem topologicalKrullDimAt_fiber_eq_of_specialization_of_mem_genericPoints
    {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f]
    {x' x : X} (hxx : x' ⤳ x)
    (hx : f.asFiber x ∈ genericPoints (f.fiber (f x))) :
    topologicalKrullDimAt (f.fiber (f x')) (f.asFiber x') =
      topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) := by
  have : LocallyOfFiniteType f := inferInstance
  obtain ⟨U, hdense, hrel⟩ := exists_open_relativeDimension_fiberwise_dense f
  have : LocallyOfFiniteType (f.fiberToSpecResidueField (f x)) := by
    change LocallyOfFiniteType
      (CategoryTheory.Limits.pullback.snd f (S.fromSpecResidueField (f x)))
    infer_instance
  have : IsLocallyNoetherian (f.fiber (f x)) :=
    LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField (f x))
  have hopen : IsOpen ((f.fiberι (f x)) ⁻¹' (((iSup U : X.Opens) : Set X))) :=
    (iSup U).2.preimage (f.fiberι (f x)).continuous
  have hxm : x ∈ (((iSup U : X.Opens) : Set X)) := by
    have hm :=
      Scheme.mem_of_mem_genericPoints_of_isOpen_of_dense (f.fiber (f x)) hopen (hdense (f x)) hx
    simpa only [Set.mem_preimage, f.fiberι_asFiber] using hm
  obtain ⟨d, hxd⟩ : ∃ d, x ∈ U d := by
    change x ∈ (iSup U : X.Opens) at hxm
    exact Opens.mem_iSup.mp hxm
  exact (topologicalKrullDimAt_fiber_eq_of_relativeDimension f (U d) d (hrel d) x'
      (hxx.mem_open (U d).2 hxd)).trans
    (topologicalKrullDimAt_fiber_eq_of_relativeDimension f (U d) d (hrel d) x hxd).symm

/-! ### Nowhere dense subsets of fibres -/

/-- A subset that is nowhere dense in the fibre over `y` is so in the fibre over an equal point. -/
public theorem isNowhereDense_fiberι_preimage_congr {X Y : Scheme.{u}} (f : X ⟶ Y) (y y' : Y)
    (h : y = y') (Z : Set X) (hnd : IsNowhereDense ((f.fiberι y) ⁻¹' Z)) :
    IsNowhereDense ((f.fiberι y') ⁻¹' Z) :=
  h ▸ hnd

/-- A subset is nowhere dense if and only if its image under a homeomorphism is. -/
public theorem isNowhereDense_image_homeomorph_iff {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ B) (S : Set A) : IsNowhereDense S ↔ IsNowhereDense (e '' S) := by
  rw [IsNowhereDense, IsNowhereDense, ← e.image_closure, ← e.image_interior, Set.image_eq_empty]

/-- Let `a : X' ⟶ X` and `b : Y' ⟶ Y` be homeomorphisms that commute with `g : X' ⟶ Y'` and `f : X ⟶
Y` on points, and let `A` be the preimage of `B ⊆ X` under `a`.  Then `A` is nowhere dense in the
fibre of `g` over `y'` if and only if `B` is nowhere dense in the fibre of `f` over `b y'`. -/
public theorem isNowhereDense_fiberι_preimage_iff_of_isHomeomorph {X X' Y Y' : Scheme.{u}}
    (f : X ⟶ Y) (g : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y) (ha : IsHomeomorph a)
    (hb : IsHomeomorph b) (hcomm : ∀ x', f (a x') = b (g x')) (y' : Y') (A : Set X') (B : Set X)
    (hA : ∀ x', x' ∈ A ↔ a x' ∈ B) :
    IsNowhereDense ((g.fiberι y') ⁻¹' A) ↔ IsNowhereDense ((f.fiberι (b y')) ⁻¹' B) := by
  let aH : X' ≃ₜ X := ha.homeomorph a
  have hsets : g ⁻¹' {y'} = a ⁻¹' (f ⁻¹' {b y'}) := by
    ext x'
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [hcomm]
    exact hb.injective.eq_iff.symm
  let e : g.fiber y' ≃ₜ f.fiber (b y') :=
    (g.fiberHomeo y').trans (aH.sets hsets) |>.trans (f.fiberHomeo (b y')).symm
  have heval (z : g.fiber y') : f.fiberι (b y') (e z) = a (g.fiberι y' z) := by
    change f.fiberι (b y') ((f.fiberHomeo (b y')).symm
      ((aH.sets hsets) ((g.fiberHomeo y') z))) = _
    exact Scheme.Hom.fiberι_fiberHomeo_symm ..
  have himage : e '' ((g.fiberι y') ⁻¹' A) = (f.fiberι (b y')) ⁻¹' B := by
    ext z
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨z', hz', rfl⟩
      change f.fiberι (b y') (e z') ∈ B
      rw [heval]
      exact (hA _).mp hz'
    · refine ⟨e.symm z, ?_, by simp⟩
      change g.fiberι y' (e.symm z) ∈ A
      refine (hA _).mpr ?_
      rwa [← heval, e.apply_symm_apply]
  rw [← himage]
  exact isNowhereDense_image_homeomorph_iff e _

end AlgebraicGeometry
