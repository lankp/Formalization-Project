/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/GenericFibreReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import Mathlib.Topology.Sheaves.Sheafify
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.Divisors.Meromorphic.AffineSections
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Local
public import SchemeTheory.MoreOnMorphisms.Basic
public import SchemeTheory.Schemes.Pullback.StalkFromSpecStalk

/-!
# Reduction of a generic fibre

## Main results

* `AlgebraicGeometry.isReduced_fiber_of_mem_genericPoints`: the fibre of a reduced scheme over a
  generic point is reduced.
* `AlgebraicGeometry.comap_nilradical_fiberι`: the reduction of the fibre over a generic point is
  the fibre of the reduction.

## References

* [Stacks Project, Tag 054Z](054Z)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The source of a flat preimmersion into a reduced scheme is reduced. -/
private theorem isReduced_of_flat_of_isPreimmersion {X Y : Scheme} (f : X ⟶ Y)
    [Flat f] [IsPreimmersion f] [IsReduced Y] : IsReduced X := by
  have (x : X) : _root_.IsReduced (X.presheaf.stalk x) := by
    have := isReduced_stalk_of_isReduced Y (f x)
    have := isIso_stalkMap_of_flat_isPreimmersion f x
    let e := (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
    exact isReduced_of_injective e.symm.toRingHom e.symm.injective
  exact isReduced_of_isReduced_stalk X

/-- Let `Z` be reduced, and `η` a generic point of an irreducible component of `Y`.  Then the fibre
over `η` of a morphism `Z ⟶ Y` is reduced. -/
theorem isReduced_fiber_of_mem_genericPoints {Z Y : Scheme.{u}} (h : Z ⟶ Y) [IsReduced Z] {η : Y}
    (hη : η ∈ genericPoints Y) : IsReduced (h.fiber η) := by
  let g := Y.fromSpecStalk η
  let q : Spec (Y.residueField η) ⟶ Spec (Y.presheaf.stalk η) := Spec.map (Y.residue η)
  have : Flat g := flat_fromSpecStalk Y η
  have : IsReduced (pullback h g) := isReduced_of_flat_of_isPreimmersion (pullback.fst h g)
  have : Surjective q := ⟨fun p ↦ ⟨default, g.isEmbedding.injective
    ((DCAG.AlgebraicGeometry.GenericPointGluing.base_fromSpecStalk_genericPoint hη
      (q default)).trans (DCAG.AlgebraicGeometry.GenericPointGluing.base_fromSpecStalk_genericPoint
        hη p).symm)⟩⟩
  have := isIso_of_isClosedImmersion_of_surjective (pullback.fst (pullback.snd h g) q)
  have : IsReduced (pullback (pullback.snd h g) q) :=
    isReduced_of_isOpenImmersion (pullback.fst (pullback.snd h g) q)
  let e := pullbackLeftPullbackSndIso h g q
  have : IsReduced (pullback h (q ≫ g)) := isReduced_of_isOpenImmersion e.inv
  exact this

/-- Let `η` be a generic point of an irreducible component of `Y`.  Then the reduction of the fibre
of `f` over `η` is the fibre over `η` of the reduction of `X`. -/
@[stacks 054Z]
theorem comap_nilradical_fiberι {X Y : Scheme.{u}} (f : X ⟶ Y)
    (η : Y) (hη : η ∈ genericPoints Y) :
    X.nilradical.comap (f.fiberι η) = (f.fiber η).nilradical := by
  let r := X.nilradical.subschemeι
  let i := pullback.fst (f.fiberι η) r
  have : IsReduced X.nilradical.subscheme := isReduced_nilradical_subscheme X
  have : IsReduced (pullback (f.fiberι η) r) := by
    have := isReduced_fiber_of_mem_genericPoints (r ≫ f) hη
    let e : pullback (f.fiberι η) r ≅ (r ≫ f).fiber η := pullbackSymmetry (f.fiberι η) r ≪≫
      pullbackRightPullbackFstIso f (Y.fromSpecResidueField η) r
    exact isReduced_of_isOpenImmersion e.hom
  have hker : i.ker = X.nilradical.comap (f.fiberι η) := by
    rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, Scheme.IdealSheafData.ker_subschemeι]
  rw [← hker]
  refine ker_eq_nilradical_of_support_eq_top i (SetLike.coe_injective ?_)
  rw [hker, Scheme.IdealSheafData.support_comap, Scheme.support_nilradical]
  simp

end AlgebraicGeometry
