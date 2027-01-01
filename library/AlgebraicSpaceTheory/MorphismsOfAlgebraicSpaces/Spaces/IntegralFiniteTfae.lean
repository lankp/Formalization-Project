/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IntegralFiniteTfae.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfaeComplete

/-!
# Local criteria for integral and finite morphisms of algebraic spaces

Let `Q` be a property of morphisms of schemes that is Zariski local on the target and whose source
is affine over an affine target. A morphism of algebraic spaces has `Q` on affine base changes if
and only if it is representable and its represented base changes have `Q`, and both conditions can
be checked on a Zariski covering or, if `Q` descends, on an étale chart of the target.

## Main results

* `AlgebraicGeometry.Space.holdsOnAffineBaseChange_iff_presheaf`,
  `AlgebraicGeometry.Space.holdsOnAffineBaseChange_iff_exists_etaleChart`,
  `AlgebraicGeometry.Space.holdsOnAffineBaseChange_iff_exists_zariskiCover`: the equivalences for
  `Q`.
* `AlgebraicGeometry.Space.isIntegralHom_iff_representable`,
  `AlgebraicGeometry.Space.isFinite_iff_representable`: a morphism is integral (finite) if and only
  if it is representable and its base changes to schemes are ([Stacks, Tag 03ZQ], (1) ⟺ (2)).
* `AlgebraicGeometry.Space.isFinite_iff_zariskiCover`: **Stacks 03ZQ, (2) ⟺ (4)**, for finite
  morphisms.

## References

* [Stacks Project, Tag 03ZO](https://stacks.math.columbia.edu/tag/03ZO)
* [Stacks Project, Tag 03ZQ](https://stacks.math.columbia.edu/tag/03ZQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `Q` be Zariski local on the target, with source affine over an affine target. If a morphism
of algebraic spaces has `Q` on affine base changes over the members of a Zariski covering of its
target, then it has `Q` on affine base changes. -/
theorem HoldsOnAffineBaseChange.of_zariskiCover
    {Q : MorphismProperty Scheme.{u}} (hQ : IsZariskiLocalAtTarget Q)
    (hQaff : ∀ {Z W : Scheme.{u}} (p : W ⟶ Z), Q p → IsAffine Z → IsAffine W)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y}
    {I : Type u} {U : I → Subfunctor Y} (hU : IsZariskiCover B S hS I U)
    (h₄ : ∀ i, HoldsOnAffineBaseChange B S hS Q (Limits.pullback.snd f (U i).ι)) :
    HoldsOnAffineBaseChange B S hS Q f := by
  intro T hT g
  obtain ⟨W, p, q, hpb, hp⟩ := exists_representing_of_zariskiCover_of_isAffine B S hS hQ hX hY hU
    (fun i ↦ presheaf_of_holdsOnAffineBaseChange_of_isAlgebraicSpace B S hS hQ
      (isAlgebraicSpace_pullback B S hS f (U i).ι hX (hU.1 i).1 hY) (hU.1 i).1 (h₄ i)) hT g
  exact ⟨W, p, q, hpb, hQaff _ hp hT, hp⟩

/-- Let `Q` be Zariski local on the target, with source affine over an affine target, and let it
satisfy effective descent along surjective étale morphisms. If a morphism of algebraic spaces has
`Q` on affine base changes over a surjective étale chart of its target, then it has `Q` on affine
base changes. -/
theorem HoldsOnAffineBaseChange.of_etaleChart
    {Q : MorphismProperty Scheme.{u}} [Q.RespectsIso] (hQ : IsZariskiLocalAtTarget Q)
    (hQaff : ∀ {Z W : Scheme.{u}} (p : W ⟶ Z), Q p → IsAffine Z → IsAffine W)
    (hdesc : IsEffectiveDescentAlongSurjectiveEtale B S hS Q)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y}
    {V : BigFppfOver B S hS} {g : yoneda.obj V ⟶ Y}
    (hs : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf g)
    (he : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf g)
    (h₃ : HoldsOnAffineBaseChange B S hS Q (Limits.pullback.snd f g)) :
    HoldsOnAffineBaseChange B S hS Q f :=
  HoldsOnAffineBaseChange.of_presheaf hQaff
    (presheaf_of_surjectiveEtaleChart hdesc hX.isSheaf hY.isSheaf hs he
      (presheaf_of_holdsOnAffineBaseChange_of_isAlgebraicSpace B S hS hQ
        (isAlgebraicSpace_pullback B S hS f g hX (isAlgebraicSpace_yoneda B S hS V) hY)
        (isAlgebraicSpace_yoneda B S hS V) h₃))

/-- Let `Q` be Zariski local on the target, with source affine over an affine target. A morphism of
algebraic spaces has `Q` on affine base changes if and only if it is representable and its
represented base changes have `Q`. -/
theorem holdsOnAffineBaseChange_iff_presheaf
    {Q : MorphismProperty Scheme.{u}} (hQ : IsZariskiLocalAtTarget Q)
    (hQaff : ∀ {Z W : Scheme.{u}} (p : W ⟶ Z), Q p → IsAffine Z → IsAffine W)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) :
    HoldsOnAffineBaseChange B S hS Q f ↔
      (yoneda.relativelyRepresentable f ∧
        (MorphismProperty.inverseImage Q (BigFppfOver.toScheme B S hS)).presheaf f) :=
  ⟨fun hf ↦
    have h := presheaf_of_holdsOnAffineBaseChange_of_isAlgebraicSpace B S hS hQ hX hY hf
    ⟨h.rep, h⟩,
    fun hf ↦ HoldsOnAffineBaseChange.of_presheaf hQaff hf.2⟩

/-- Let `Q` be Zariski local on the target, with source affine over an affine target, and let it
satisfy effective descent along surjective étale morphisms. A morphism of algebraic spaces has `Q`
on affine base changes if and only if it does so over some surjective étale chart of its target. -/
theorem holdsOnAffineBaseChange_iff_exists_etaleChart
    {Q : MorphismProperty Scheme.{u}} [Q.RespectsIso] (hQ : IsZariskiLocalAtTarget Q)
    (hQaff : ∀ {Z W : Scheme.{u}} (p : W ⟶ Z), Q p → IsAffine Z → IsAffine W)
    (hdesc : IsEffectiveDescentAlongSurjectiveEtale B S hS Q)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) :
    HoldsOnAffineBaseChange B S hS Q f ↔
      ∃ (V : BigFppfOver B S hS) (g : yoneda.obj V ⟶ Y),
        (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf g ∧
        (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf g ∧
          HoldsOnAffineBaseChange B S hS Q (Limits.pullback.snd f g) :=
  ⟨fun hf ↦ hf.exists_etaleChart hY,
    fun ⟨_, _, hs, he, h₃⟩ ↦
      HoldsOnAffineBaseChange.of_etaleChart B S hS hQ hQaff hdesc hX hY hs he h₃⟩

/-- Let `Q` be Zariski local on the target, with source affine over an affine target. A morphism of
algebraic spaces has `Q` on affine base changes if and only if it does so over the members of some
Zariski covering of its target. -/
theorem holdsOnAffineBaseChange_iff_exists_zariskiCover
    {Q : MorphismProperty Scheme.{u}} (hQ : IsZariskiLocalAtTarget Q)
    (hQaff : ∀ {Z W : Scheme.{u}} (p : W ⟶ Z), Q p → IsAffine Z → IsAffine W)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) :
    HoldsOnAffineBaseChange B S hS Q f ↔
      ∃ (I : Type u) (U : I → Subfunctor Y),
        IsZariskiCover B S hS I U ∧
          ∀ i, HoldsOnAffineBaseChange B S hS Q (Limits.pullback.snd f (U i).ι) :=
  ⟨fun hf ↦ hf.exists_zariskiCover hY,
    fun ⟨_, _, hU, h₄⟩ ↦
      HoldsOnAffineBaseChange.of_zariskiCover B S hS hQ hQaff hX hY hU h₄⟩

/-- **Stacks 03ZQ, (1) ⟺ (2)**, integral case. A morphism of algebraic spaces is integral if and
only if it is representable and its represented base changes are integral. -/
@[stacks 03ZQ "integral: conditions (1) and (2)",
  stacks 03ZO "integral case: the affine test criterion for a representable morphism"]
theorem isIntegralHom_iff_representable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) :
    IsIntegralHom B S hS f ↔
      (yoneda.relativelyRepresentable f ∧
        (MorphismProperty.inverseImage
          (@_root_.AlgebraicGeometry.IsIntegralHom.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf f) :=
  (isIntegralHom_iff_holdsOnAffineBaseChange f).trans
    (holdsOnAffineBaseChange_iff_presheaf B S hS isZariskiLocalAtTarget_isIntegralHom
      (fun p hp hZ ↦ isAffine_of_isIntegralHom p hp hZ) hX hY f)

/-- **Stacks 03ZQ, (1) ⟺ (2)**, finite case. A morphism of algebraic spaces is finite if and only if
it is representable and its represented base changes are finite. -/
@[stacks 03ZQ "finite: conditions (1) and (2)",
  stacks 03ZO "finite case: the affine test criterion for a representable morphism"]
theorem isFinite_iff_representable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) :
    IsFinite B S hS f ↔
      (yoneda.relativelyRepresentable f ∧
        (MorphismProperty.inverseImage
          (@_root_.AlgebraicGeometry.IsFinite.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf f) :=
  (isFinite_iff_holdsOnAffineBaseChange f).trans
    (holdsOnAffineBaseChange_iff_presheaf B S hS isZariskiLocalAtTarget_isFinite
      (fun p hp hZ ↦ isAffine_of_isFinite p hp hZ) hX hY f)

/-- **Stacks 03ZQ, (2) ⟺ (4)**, finite case. A morphism of algebraic spaces is finite if and only if
it is finite over the members of some Zariski covering of its target. -/
@[stacks 03ZQ "finite: conditions (2) and (4)"]
theorem isFinite_iff_zariskiCover {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) :
    IsFinite B S hS f ↔
      ∃ (I : Type u) (U : I → Subfunctor Y),
        IsZariskiCover B S hS I U ∧
          ∀ i, IsFinite B S hS (Limits.pullback.snd f (U i).ι) := by
  simp only [isFinite_iff_holdsOnAffineBaseChange]
  exact holdsOnAffineBaseChange_iff_exists_zariskiCover B S hS isZariskiLocalAtTarget_isFinite
    (fun p hp hZ ↦ isAffine_of_isFinite p hp hZ) hX hY f

end AlgebraicGeometry.Space

end
