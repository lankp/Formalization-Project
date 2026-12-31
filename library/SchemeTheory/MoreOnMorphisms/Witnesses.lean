/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/CohenMacaulay/Witnesses.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.MoreOnMorphisms.Defs
public import SchemeTheory.MoreOnMorphisms.LocalRing

/-!
# Open immersions are Cohen–Macaulay

## Main results

* `AlgebraicGeometry.Scheme.Hom.isCohenMacaulayAt_of_isOpenImmersion`: an open immersion is
  Cohen–Macaulay at every point of its source.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- An open immersion is Cohen–Macaulay at every point of its source: its nonempty fibres are
spectra of fields. -/
public theorem isCohenMacaulayAt_of_isOpenImmersion {X Y : Scheme.{u}} (i : X ⟶ Y)
    [IsOpenImmersion i] (hf : ∀ y : Y, IsLocallyNoetherian (i.fiber y)) (x : X) :
    Scheme.Hom.IsCohenMacaulayAt i hf x := by
  change IsFlatAt i.toLRSHom.toShHom x ∧
    IsCohenMacaulayLocalRing ((i.fiber (i x)).presheaf.stalk (i.asFiber x))
  refine ⟨(Flat.iff_flat_stalkMap i).mp inferInstance x, ?_⟩
  let g := i.fiberToSpecResidueField (i x)
  have : IsIso g := by
    have : IsOpenImmersion g := by
      change IsOpenImmersion (pullback.snd i (Y.fromSpecResidueField (i x)))
      infer_instance
    have : Epi g.base :=
      (TopCat.epi_iff_surjective _).mpr fun _ ↦ ⟨i.asFiber x, Subsingleton.elim _ _⟩
    exact IsOpenImmersion.isIso g
  have : IsLocallyNoetherian (i.fiber (i x)) := hf (i x)
  let eCongr : (Spec (Y.residueField (i x))).presheaf.stalk (g (i.asFiber x)) ≅
      (Spec (Y.residueField (i x))).presheaf.stalk
        (IsLocalRing.closedPoint (Y.residueField (i x))) :=
    eqToIso (by rw [i.fiberToSpecResidueField_apply (i x) (i.asFiber x)])
  let e : (i.fiber (i x)).presheaf.stalk (i.asFiber x) ≃+* _ :=
    ((asIso (g.stalkMap (i.asFiber x))).commRingCatIsoToRingEquiv).symm.trans
      eCongr.commRingCatIsoToRingEquiv |>.trans
      (stalkClosedPointIso (Y.residueField (i x))).commRingCatIsoToRingEquiv
  exact (isCohenMacaulayLocalRing_iff_isMaximalCohenMacaulay _).mpr
    (Module.isMaximalCohenMacaulay_self_of_ringKrullDim_eq_zero
      ((ringKrullDim_eq_of_ringEquiv e).trans (ringKrullDim_eq_zero_of_field _)))

end AlgebraicGeometry.Scheme.Hom
