/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FibreDimensionBaseChange/LocalRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.Germs.FiberLocalRingDimension
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import SchemeTheory.MorphismsOfSchemes.F6Rank128.FiberDimension
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.Varieties.Defs.Fibre

/-!
# The local ring of a fibre after base change

Let `f : X ⟶ S` be locally of finite type and let

```
X' ---g'---> X
|            |
f'           f
v            v
S' ---g----> S
```

be a fibre product diagram. Fix `x' : X'` and write `x = g' x'`, `s' = f' x'` and
`s = g s' = f x`. The morphism of fibres `X'_{s'} ⟶ X_s` induced by the square is
`AlgebraicGeometry.fiberMap`; let `F` be its fibre over `x`. The dimension of the local ring of
`F` at `x'` measures exactly the dimension gained by the base change: it is the difference
`dim O_{X'_{s'}, x'} - dim O_{X_s, x}` and also the difference
`trdeg_{κ(s)} κ(x) - trdeg_{κ(s')} κ(x')`. In particular the local dimension of the fibre cannot
drop and the residue-field transcendence degree cannot grow. Moreover, with `s'`, `s` and `x`
given, the point `x'` above them can be chosen so that neither invariant changes.

Both differences are stated additively, Krull dimensions of rings taking values in `WithBot ℕ∞`
and transcendence degrees being compared through `Cardinal.toENat`.

## Main results

* `AlgebraicGeometry.ringKrullDim_stalk_eq_add_ringKrullDim_stalk_fiber_of_flat` is the
  scheme-theoretic dimension formula for a flat morphism (Stacks Tag 00ON): the local dimension
  of the source is the local dimension of the target plus the local dimension of the fibre.
* `AlgebraicGeometry.fiberMap_ringKrullDim_stalk_add_eq` and
  `AlgebraicGeometry.fiberMap_ringKrullDim_stalk_add_trdeg_eq` are the two equalities of
  **Stacks Tag 02FY part (2)**.
* `AlgebraicGeometry.ringKrullDim_stalk_fiber_le_of_baseChange` and
  `AlgebraicGeometry.trdeg_residueField_le_of_baseChange` are the two inequalities they imply.

## Implementation notes

The induced morphism of fibres is the pullback square of residue fields supplied by
`AlgebraicGeometry.isPullback_fiberToSpecResidueField_of_isPullback`, so it is flat, being a base
change of the field extension `κ(s) ⟶ κ(s')`. Both fibres are locally Noetherian because `f` is
locally of finite type over a field, so the dimension formula for a flat local homomorphism of
Noetherian local rings applies to the stalk map, and
`AlgebraicGeometry.quotientStalkEquivFiberStalk` identifies its closed fibre with the local ring
of the fibre. The passage to transcendence degrees uses the invariance of the *topological*
dimension of the fibre, which is part (1) of the same tag, together with the dimension formula
for a fibre at a point (Stacks Tag 02FX).

Points of successive fibres are named canonically by `AlgebraicGeometry.Scheme.Hom.asFiber`, so
no choice of a point of a fibre product is made.

## References

* [Stacks Project, Tag 02FY](https://stacks.math.columbia.edu/tag/02FY)
* [Stacks Project, Tag 02FX](https://stacks.math.columbia.edu/tag/02FX)
* [Stacks Project, Tag 00ON](https://stacks.math.columbia.edu/tag/00ON)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Reading the local dimension of a fibre at a point of the ambient scheme, through the
homeomorphism onto the topological fibre, agrees with reading it at the canonical point of the
fibre through that point. -/
lemma ringKrullDim_stalk_fiberHomeo_symm {A B : Scheme.{u}} (q : A ⟶ B) (a : A) (b : B)
    (hb : q a = b) :
    ringKrullDim ((q.fiber b).presheaf.stalk ((q.fiberHomeo b).symm ⟨a, hb⟩)) =
      ringKrullDim ((q.fiber (q a)).presheaf.stalk (q.asFiber a)) := by
  subst b
  rfl

/-- A finite summand of `WithBot ℕ∞` can be cancelled from both sides of an equation. -/
public lemma add_right_cancel_of_ne_top_of_ne_bot {a b c : WithBot ℕ∞} (htop : c ≠ ⊤)
    (hbot : c ≠ ⊥) (h : a + c = b + c) : a = b := by
  induction c using WithBot.recBotCoe with
  | bot => exact absurd rfl hbot
  | coe c =>
    cases c using ENat.recTopCoe with
    | top => exact absurd rfl htop
    | coe c => exact (ENat.WithBot.add_natCast_cancel (c := c)).mp h

/-- A nontrivial ring does not have Krull dimension `⊥`. -/
private lemma ringKrullDim_ne_bot_of_nontrivial (R : Type*) [CommRing R] [Nontrivial R] :
    ringKrullDim R ≠ ⊥ :=
  ringKrullDim_eq_bot_iff_subsingleton.not.mpr (not_subsingleton _)

section Flat

/-- **Stacks Project, Tag 00ON.** For a flat morphism of locally Noetherian schemes, the
dimension of the local ring at a point is the dimension of the local ring at its image plus the
dimension of the local ring of the fibre through the point. -/
@[ega "IV 13.2.4" "special case",
  ega "IV 14.2.1" "special case",
  ega "IV 21.10.7" "special case",
  ega "IV 5.5.2" "special case"]
public theorem ringKrullDim_stalk_eq_add_ringKrullDim_stalk_fiber_of_flat {A B : Scheme.{u}}
    (φ : A ⟶ B) [Flat φ] [IsLocallyNoetherian A] [IsLocallyNoetherian B] (a : A) :
    ringKrullDim (A.presheaf.stalk a) =
      ringKrullDim (B.presheaf.stalk (φ a)) +
        ringKrullDim ((φ.fiber (φ a)).presheaf.stalk (φ.asFiber a)) := by
  let : Algebra ↥(B.presheaf.stalk (φ a)) ↥(A.presheaf.stalk a) :=
    (φ.stalkMap a).hom.toAlgebra
  have hflat : Module.Flat ↥(B.presheaf.stalk (φ a)) ↥(A.presheaf.stalk a) := by
    change (φ.stalkMap a).hom.Flat
    exact Flat.stalkMap φ a
  have : IsLocalHom
      (algebraMap ↥(B.presheaf.stalk (φ a)) ↥(A.presheaf.stalk a)) := by
    change IsLocalHom (φ.stalkMap a).hom
    infer_instance
  have hfibre : ringKrullDim
      (ClosedFibre ↥(B.presheaf.stalk (φ a)) ↥(A.presheaf.stalk a)) =
      ringKrullDim ((φ.fiber (φ a)).presheaf.stalk (φ.asFiber a)) :=
    ringKrullDim_eq_of_ringEquiv (quotientStalkEquivFiberStalk φ a)
  rw [ringKrullDim_eq_add_ringKrullDim_closedFibre _ _ hflat, hfibre]

end Flat

section BaseChange

variable {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}

/-- In a fibre product diagram, the two images of a point of `X'` in `S` agree. -/
private lemma apply_eq_of_isPullback (hsq : IsPullback g' f' f g) (x' : X') :
    f (g' x') = g (f' x') := by
  simpa only [← Scheme.Hom.comp_apply] using congrArg (fun r : X' ⟶ S ↦ r.base x') hsq.w

/-- The morphism of fibres induced by a fibre product diagram is flat: it is the base change of
the residue-field extension `κ(g s') ⟶ κ(s')` along the fibre of `f` over `g s'`. -/
private lemma flat_fiberMap_of_isPullback (hsq : IsPullback g' f' f g) (s' : S') :
    Flat (fiberMap f' g' g f hsq.w s') := by
  have hfib : IsPullback (fiberMap f' g' g f hsq.w s') (f'.fiberToSpecResidueField s')
      (f.fiberToSpecResidueField (g s')) (Spec.map (g.residueFieldMap s')) :=
    isPullback_fiberToSpecResidueField_of_isPullback hsq s'
  have hSpec : Flat (Spec.map (g.residueFieldMap s')) :=
    Flat.SpecMap_iff.mpr (RingHom.Flat.of_isField (Field.toIsField _) _)
  exact MorphismProperty.of_isPullback hfib.flip hSpec

/-- The morphism of fibres induced by a fibre product diagram sends the canonical point of `x'`
to the point `g' x'` of the fibre of `f`. -/
public lemma fiberMap_asFiber_eq (hsq : IsPullback g' f' f g) (x' : X')
    (hbase : f (g' x') = g (f' x')) :
    fiberMap f' g' g f hsq.w (f' x') (f'.asFiber x') =
      (f.fiberHomeo (g (f' x'))).symm ⟨g' x', hbase⟩ := by
  apply (f.fiberι (g (f' x'))).isEmbedding.injective
  change (fiberMap f' g' g f hsq.w (f' x') ≫ f.fiberι (g (f' x'))) (f'.asFiber x') = _
  rw [fiberMap_fiberι f' g' g f hsq.w (f' x')]
  simp only [Scheme.Hom.comp_apply, Scheme.Hom.fiberι_fiberHomeo_symm,
    Scheme.Hom.fiberι_asFiber]

/-- **Stacks Project, Tag 02FY part (2).** In a fibre product diagram with `f` locally of finite
type, the dimension of the local ring at `x'` of the fibre of the induced morphism of fibres, plus
the dimension of the local ring of `X_s` at `x = g' x'`, is the dimension of the local ring of
`X'_{s'}` at `x'`. -/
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

/-- **Stacks Project, Tag 02FY part (2).** The same dimension is the loss of residue-field
transcendence degree: the dimension of the local ring at `x'` of the fibre of the induced
morphism of fibres, plus `trdeg_{κ(s')} κ(x')`, is `trdeg_{κ(s)} κ(x)`. -/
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
  have hne_top : ringKrullDim ((f.fiber (g (f' x'))).presheaf.stalk
      (fiberMap f' g' g f hsq.w (f' x') (f'.asFiber x'))) ≠ ⊤ := ringKrullDim_ne_top
  have hne_bot : ringKrullDim ((f.fiber (g (f' x'))).presheaf.stalk
      (fiberMap f' g' g f hsq.w (f' x') (f'.asFiber x'))) ≠ ⊥ :=
    ringKrullDim_ne_bot_of_nontrivial _
  refine add_right_cancel_of_ne_top_of_ne_bot hne_top hne_bot ?_
  rw [add_right_comm, fiberMap_ringKrullDim_stalk_add_eq hsq x',
    ← topologicalKrullDimAt_fiber_eq_krullDimOfRing_stalk_add_trdeg f' x',
    topologicalKrullDimAt_fiber_eq_of_isPullback hsq x',
    topologicalKrullDimAt_fiber_eq_krullDimOfRing_stalk_add_trdeg f (g' x'), hstalk, add_comm]

/-- **Stacks Project, Tag 02FY part (2).** The dimension of the local ring of a fibre cannot drop
under base change. -/
@[stacks 02FY "local_ring_differences"]
public theorem ringKrullDim_stalk_fiber_le_of_baseChange (hsq : IsPullback g' f' f g)
    [LocallyOfFiniteType f] (x' : X') :
    ringKrullDim ((f.fiber (g (f' x'))).presheaf.stalk
        (fiberMap f' g' g f hsq.w (f' x') (f'.asFiber x'))) ≤
      ringKrullDim ((f'.fiber (f' x')).presheaf.stalk (f'.asFiber x')) :=
  (WithBot.le_add_self (ringKrullDim_ne_bot_of_nontrivial _) _).trans_eq
    (fiberMap_ringKrullDim_stalk_add_eq hsq x')

/-- **Stacks Project, Tag 02FY part (2).** The transcendence degree of the residue-field
extension cannot grow under base change. -/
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
