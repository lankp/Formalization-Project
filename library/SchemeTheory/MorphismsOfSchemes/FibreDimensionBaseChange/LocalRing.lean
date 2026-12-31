/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FibreDimensionBaseChange/LocalRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.Germs.FiberLocalRingDimension
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.ResidueFieldDegree
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.Varieties.Defs.Fibre
public import Preliminaries.CommutativeAlgebra.Sequence.RegularLocus

/-!
# The local ring of a fibre after base change

Let `f : X ⟶ S` be locally of finite type, `X' = X ×_S S'` its base change along `g : S' ⟶ S`, `x'`
a point of `X'`, and `x`, `s'`, `s` its images in `X`, `S'` and `S`. Let `F` be the fibre over `x`
of the morphism of fibres `X'_{s'} ⟶ X_s`. Then the dimension of `𝒪_{F, x'}` is `dim 𝒪_{X'_{s'}, x'}
- dim 𝒪_{X_s, x}` and `trdeg_{κ(s)} κ(x) - trdeg_{κ(s')} κ(x')`.

## Main results

* `AlgebraicGeometry.ringKrullDim_stalk_eq_add_ringKrullDim_stalk_fiber_of_flat`: the dimension
  formula for a flat morphism of locally Noetherian schemes.
* `AlgebraicGeometry.fiberMap_ringKrullDim_stalk_add_eq`,
  `AlgebraicGeometry.fiberMap_ringKrullDim_stalk_add_trdeg_eq`: the two formulas for the dimension
  of `𝒪_{F, x'}`.
* `AlgebraicGeometry.ringKrullDim_stalk_fiber_le_of_baseChange`,
  `AlgebraicGeometry.trdeg_residueField_le_of_baseChange`: the inequalities they imply.

## References

* [Stacks Project, Tag 02FY](https://stacks.math.columbia.edu/tag/02FY)
* [Stacks Project, Tag 00ON](https://stacks.math.columbia.edu/tag/00ON)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- If `q a = b`, the fibre of `q` over `b` and the fibre over `q a` have local rings of the same
dimension at `a`. -/
lemma ringKrullDim_stalk_fiberHomeo_symm {A B : Scheme.{u}} (q : A ⟶ B) (a : A) (b : B)
    (hb : q a = b) :
    ringKrullDim ((q.fiber b).presheaf.stalk ((q.fiberHomeo b).symm ⟨a, hb⟩)) =
      ringKrullDim ((q.fiber (q a)).presheaf.stalk (q.asFiber a)) := by
  subst b
  rfl

/-- The dimension of a nontrivial ring is not `⊥`. -/
private lemma ringKrullDim_ne_bot_of_nontrivial (R : Type*) [CommRing R] [Nontrivial R] :
    ringKrullDim R ≠ ⊥ :=
  ringKrullDim_eq_bot_iff_subsingleton.not.mpr (not_subsingleton _)

section Flat

/-- **Stacks 00ON, for schemes.** For a flat morphism of locally Noetherian schemes, the dimension
of the local ring at a point is the sum of the dimensions of the local ring of the image and of the
local ring of the fibre. -/
@[stacks 00ON "flat morphisms of schemes", ega "IV 13.2.4" "special case",
  ega "IV 14.2.1" "special case",
  ega "IV 21.10.7" "special case",
  ega "IV 5.5.2" "special case"]
public theorem ringKrullDim_stalk_eq_add_ringKrullDim_stalk_fiber_of_flat_stalkMap
    {A B : Scheme.{u}} (φ : A ⟶ B) [IsLocallyNoetherian A] [IsLocallyNoetherian B] (a : A)
    (hflat : (φ.stalkMap a).hom.Flat) :
    ringKrullDim (A.presheaf.stalk a) =
      ringKrullDim (B.presheaf.stalk (φ a)) +
        ringKrullDim ((φ.fiber (φ a)).presheaf.stalk (φ.asFiber a)) := by
  let : Algebra ↥(B.presheaf.stalk (φ a)) ↥(A.presheaf.stalk a) :=
    (φ.stalkMap a).hom.toAlgebra
  have : IsLocalHom
      (algebraMap ↥(B.presheaf.stalk (φ a)) ↥(A.presheaf.stalk a)) := by
    change IsLocalHom (φ.stalkMap a).hom
    infer_instance
  have hfibre : ringKrullDim
      (ClosedFibre ↥(B.presheaf.stalk (φ a)) ↥(A.presheaf.stalk a)) =
      ringKrullDim ((φ.fiber (φ a)).presheaf.stalk (φ.asFiber a)) :=
    ringKrullDim_eq_of_ringEquiv (quotientStalkEquivFiberStalk φ a)
  rw [ringKrullDim_eq_add_ringKrullDim_closedFibre _ _ hflat, hfibre]

/-- The statement of `ringKrullDim_stalk_eq_add_ringKrullDim_stalk_fiber_of_flat_stalkMap` for a
flat morphism. -/
public theorem ringKrullDim_stalk_eq_add_ringKrullDim_stalk_fiber_of_flat {A B : Scheme.{u}}
    (φ : A ⟶ B) [Flat φ] [IsLocallyNoetherian A] [IsLocallyNoetherian B] (a : A) :
    ringKrullDim (A.presheaf.stalk a) =
      ringKrullDim (B.presheaf.stalk (φ a)) +
        ringKrullDim ((φ.fiber (φ a)).presheaf.stalk (φ.asFiber a)) :=
  ringKrullDim_stalk_eq_add_ringKrullDim_stalk_fiber_of_flat_stalkMap φ a (Flat.stalkMap φ a)

end Flat

section BaseChange

variable {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}

/-- The two images in `S` of a point of a fibre product agree. -/
private lemma apply_eq_of_isPullback (hsq : IsPullback g' f' f g) (x' : X') :
    f (g' x') = g (f' x') := by
  simpa only [← Scheme.Hom.comp_apply] using congrArg (fun r : X' ⟶ S ↦ r.base x') hsq.w

/-- The morphism of fibres of a cartesian square is flat. -/
private lemma flat_fiberMap_of_isPullback (hsq : IsPullback g' f' f g) (s' : S') :
    Flat (fiberMap f' g' g f hsq.w s') := by
  have hfib : IsPullback (fiberMap f' g' g f hsq.w s') (f'.fiberToSpecResidueField s')
      (f.fiberToSpecResidueField (g s')) (Spec.map (g.residueFieldMap s')) :=
    isPullback_fiberToSpecResidueField_of_isPullback hsq s'
  have hSpec : Flat (Spec.map (g.residueFieldMap s')) :=
    Flat.SpecMap_iff.mpr (RingHom.Flat.of_isField (Field.toIsField _) _)
  exact MorphismProperty.of_isPullback hfib.flip hSpec

/-- The morphism of fibres of a cartesian square sends the point of the fibre given by `x'` to the
point given by `g' x'`. -/
public lemma fiberMap_asFiber_eq (hsq : IsPullback g' f' f g) (x' : X')
    (hbase : f (g' x') = g (f' x')) :
    fiberMap f' g' g f hsq.w (f' x') (f'.asFiber x') =
      (f.fiberHomeo (g (f' x'))).symm ⟨g' x', hbase⟩ := by
  apply (f.fiberι (g (f' x'))).isEmbedding.injective
  change (fiberMap f' g' g f hsq.w (f' x') ≫ f.fiberι (g (f' x'))) (f'.asFiber x') = _
  rw [fiberMap_fiberι f' g' g f hsq.w (f' x')]
  simp only [Scheme.Hom.comp_apply, Scheme.Hom.fiberι_fiberHomeo_symm,
    Scheme.Hom.fiberι_asFiber]

/-- **Stacks 02FY, (2).** For `f` locally of finite type, `dim 𝒪_{F, x'} + dim 𝒪_{X_s, x} = dim
𝒪_{X'_{s'}, x'}`, where `F` is the fibre over `x` of the morphism of fibres. -/
@[stacks 02FY "local_ring_differences"]
public theorem fiberMap_ringKrullDim_stalk_add_eq (hsq : IsPullback g' f' f g)
    [LocallyOfFiniteType f] (x' : X') :
    ringKrullDim (((fiberMap f' g' g f hsq.w (f' x')).fiber
            (fiberMap f' g' g f hsq.w (f' x') (f'.asFiber x'))).presheaf.stalk
          ((fiberMap f' g' g f hsq.w (f' x')).asFiber (f'.asFiber x'))) +
        ringKrullDim ((f.fiber (g (f' x'))).presheaf.stalk
          (fiberMap f' g' g f hsq.w (f' x') (f'.asFiber x'))) =
      ringKrullDim ((f'.fiber (f' x')).presheaf.stalk (f'.asFiber x')) := by
  have : LocallyOfFiniteType f' := MorphismProperty.of_isPullback hsq inferInstance
  have : Flat (fiberMap f' g' g f hsq.w (f' x')) := flat_fiberMap_of_isPullback hsq (f' x')
  have : IsLocallyNoetherian (f.fiber (g (f' x'))) :=
    isLocallyNoetherian_fiber_of_locallyOfFiniteType f (g (f' x'))
  have : IsLocallyNoetherian (f'.fiber (f' x')) :=
    isLocallyNoetherian_fiber_of_locallyOfFiniteType f' (f' x')
  rw [ringKrullDim_stalk_eq_add_ringKrullDim_stalk_fiber_of_flat
    (fiberMap f' g' g f hsq.w (f' x')) (f'.asFiber x'), add_comm]

/-- **Stacks 02FY, (2).** For `f` locally of finite type, `dim 𝒪_{F, x'} + trdeg_{κ(s')} κ(x') =
trdeg_{κ(s)} κ(x)`, where `F` is the fibre over `x` of the morphism of fibres. -/
@[stacks 02FY "local_ring_differences"]
public theorem fiberMap_ringKrullDim_stalk_add_trdeg_eq (hsq : IsPullback g' f' f g)
    [LocallyOfFiniteType f] (x' : X') :
    letI := (f.residueFieldMap (g' x')).hom.toAlgebra
    letI := (f'.residueFieldMap x').hom.toAlgebra
    ringKrullDim (((fiberMap f' g' g f hsq.w (f' x')).fiber
            (fiberMap f' g' g f hsq.w (f' x') (f'.asFiber x'))).presheaf.stalk
          ((fiberMap f' g' g f hsq.w (f' x')).asFiber (f'.asFiber x'))) +
        (Cardinal.toENat (Algebra.trdeg ↥(S'.residueField (f' x')) ↥(X'.residueField x')) :
          WithBot ℕ∞) =
      (Cardinal.toENat (Algebra.trdeg ↥(S.residueField (f (g' x'))) ↥(X.residueField (g' x'))) :
        WithBot ℕ∞) := by
  let : Algebra ↥(S.residueField (f (g' x'))) ↥(X.residueField (g' x')) :=
    (f.residueFieldMap (g' x')).hom.toAlgebra
  let : Algebra ↥(S'.residueField (f' x')) ↥(X'.residueField x') :=
    (f'.residueFieldMap x').hom.toAlgebra
  have : LocallyOfFiniteType f' := MorphismProperty.of_isPullback hsq inferInstance
  have : IsLocallyNoetherian (f.fiber (g (f' x'))) :=
    isLocallyNoetherian_fiber_of_locallyOfFiniteType f (g (f' x'))
  have hbase := apply_eq_of_isPullback hsq x'
  have hstalk : ringKrullDim ((f.fiber (g (f' x'))).presheaf.stalk
        (fiberMap f' g' g f hsq.w (f' x') (f'.asFiber x'))) =
      ringKrullDim ((f.fiber (f (g' x'))).presheaf.stalk (f.asFiber (g' x'))) := by
    rw [fiberMap_asFiber_eq hsq x' hbase]
    exact ringKrullDim_stalk_fiberHomeo_symm f (g' x') (g (f' x')) hbase
  have hne_bot : ringKrullDim ((f.fiber (g (f' x'))).presheaf.stalk
      (fiberMap f' g' g f hsq.w (f' x') (f'.asFiber x'))) ≠ ⊥ :=
    ringKrullDim_ne_bot_of_nontrivial _
  refine DCAG.RegularSequence.FibrewiseLocus.add_right_cancel_of_ne_bot_of_ne_top hne_bot
    ringKrullDim_ne_top ?_
  rw [add_right_comm, fiberMap_ringKrullDim_stalk_add_eq hsq x',
    ← topologicalKrullDimAt_fiber_eq_ringKrullDim_stalk_add_trdeg f' x',
    topologicalKrullDimAt_fiber_eq_of_isPullback hsq x',
    topologicalKrullDimAt_fiber_eq_ringKrullDim_stalk_add_trdeg f (g' x'), hstalk, add_comm]

/-- **Stacks 02FY, (2).** The dimension of the local ring of a fibre does not decrease under base
change. -/
@[stacks 02FY "local_ring_differences"]
public theorem ringKrullDim_stalk_fiber_le_of_baseChange (hsq : IsPullback g' f' f g)
    [LocallyOfFiniteType f] (x' : X') :
    ringKrullDim ((f.fiber (g (f' x'))).presheaf.stalk
        (fiberMap f' g' g f hsq.w (f' x') (f'.asFiber x'))) ≤
      ringKrullDim ((f'.fiber (f' x')).presheaf.stalk (f'.asFiber x')) :=
  (WithBot.le_add_self (ringKrullDim_ne_bot_of_nontrivial _) _).trans_eq
    (fiberMap_ringKrullDim_stalk_add_eq hsq x')

/-- **Stacks 02FY, (2).** The transcendence degree of the extension of residue fields does not
increase under base change. -/
@[stacks 02FY "local_ring_differences"]
public theorem trdeg_residueField_le_of_baseChange (hsq : IsPullback g' f' f g)
    [LocallyOfFiniteType f] (x' : X') :
    letI := (f.residueFieldMap (g' x')).hom.toAlgebra
    letI := (f'.residueFieldMap x').hom.toAlgebra
    Algebra.trdeg ↥(S'.residueField (f' x')) ↥(X'.residueField x') ≤
      Algebra.trdeg ↥(S.residueField (f (g' x'))) ↥(X.residueField (g' x')) := by
  let : Algebra ↥(S.residueField (f (g' x'))) ↥(X.residueField (g' x')) :=
    (f.residueFieldMap (g' x')).hom.toAlgebra
  let : Algebra ↥(S'.residueField (f' x')) ↥(X'.residueField x') :=
    (f'.residueFieldMap x').hom.toAlgebra
  have : Algebra.EssFiniteType ↥(S.residueField (f (g' x'))) ↥(X.residueField (g' x')) :=
    RingHom.EssFiniteType.residueFieldMap (LocallyOfFiniteType.stalkMap f (g' x'))
  have hcoe :
      (Cardinal.toENat (Algebra.trdeg ↥(S'.residueField (f' x')) ↥(X'.residueField x')) :
          WithBot ℕ∞) ≤
        (Cardinal.toENat
          (Algebra.trdeg ↥(S.residueField (f (g' x'))) ↥(X.residueField (g' x'))) :
            WithBot ℕ∞) :=
    (WithBot.le_add_self (ringKrullDim_ne_bot_of_nontrivial _) _).trans_eq
      (fiberMap_ringKrullDim_stalk_add_trdeg_eq hsq x')
  exact (Cardinal.toENat_le_iff_of_lt_aleph0
    (trdeg_lt_aleph0 ↥(S.residueField (f (g' x'))) ↥(X.residueField (g' x')))).mp
      (by exact_mod_cast hcoe)

end BaseChange

end AlgebraicGeometry

end
