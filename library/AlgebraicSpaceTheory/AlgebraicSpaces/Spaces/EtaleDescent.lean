/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent

/-!
# Descent of a representable property along a surjective étale chart

Let `P` be a property of morphisms of schemes which descends effectively along surjective étale
morphisms.  Let `f : X ⟶ Y` be a morphism from a sheaf to an algebraic space over a scheme `S`.  If
the base change of `f` to a surjective étale chart of `Y` is a morphism of schemes with `P`, then
`X` is an algebraic space and `f` is representable with `P`.

## Main definitions

* `AlgebraicGeometry.Space.IsEffectiveDescentAlongSurjectiveEtale`: effective descent of the
  morphisms with `P` along the surjective étale morphisms of the big fppf site of `S`.

## Main results

* `AlgebraicGeometry.Space.presheaf_of_surjectiveEtaleChart`: the descent of `P`.
* `AlgebraicGeometry.Space.isAlgebraicSpace_and_presheaf_of_surjectiveEtaleChart_of_descent`: the
  statement above.

## References

* [Stacks Project, Tag 03I2](https://stacks.math.columbia.edu/tag/03I2)
* [Stacks Project, Tag 02W2](https://stacks.math.columbia.edu/tag/02W2)
* [Stacks Project, Tag 02W8](https://stacks.math.columbia.edu/tag/02W8)
* [Stacks Project, Tag 05L9](https://stacks.math.columbia.edu/tag/05L9)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (P : MorphismProperty Scheme.{u})

/-- *Effective descent along the surjective étale morphisms* of the big fppf site of `S` for
morphisms with property `P`. Let `f : X ⟶ Y` be a morphism of sheaves, `h : h_a ⟶ Y`, and
`q : c ⟶ a` surjective and étale. If the base change of `f` to `h_c` is representable with `P`,
then so is the base change of `f` to `h_a`. -/
def IsEffectiveDescentAlongSurjectiveEtale : Prop :=
  ∀ ⦃X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u⦄ (f : X ⟶ Y),
    Presheaf.IsSheaf (BigFppfOver.topology B S hS) X →
    Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y →
    ∀ ⦃a c : BigFppfOver B S hS⦄ (h : yoneda.obj a ⟶ Y) (q : c ⟶ a),
      Surjective ((BigFppfOver.toScheme B S hS).map q) →
      Etale ((BigFppfOver.toScheme B S hS).map q) →
      ∀ ⦃A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u⦄ (m : A ⟶ X) (r : A ⟶ yoneda.obj c),
        IsPullback m r f (yoneda.map q ≫ h) →
        (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf r →
        (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f h)

variable {B S hS P}

/-- Let `P` descend effectively along surjective étale morphisms, and let `f : X ⟶ Y` be a morphism
of sheaves. If the base change of `f` to a surjective étale chart of `Y` is representable with `P`,
then so is `f`. -/
theorem presheaf_of_surjectiveEtaleChart [P.RespectsIso]
    (hdesc : IsEffectiveDescentAlongSurjectiveEtale B S hS P)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)
    (hYs : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y) {f : X ⟶ Y}
    {U : BigFppfOver B S hS} {g : yoneda.obj U ⟶ Y}
    (hs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) g)
    (he : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) g)
    (hV : (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f g)) :
    (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf f := by
  refine (MorphismProperty.presheaf_iff_forall_presheaf_pullback_snd _ f).2 fun a h ↦ ?_
  obtain ⟨c, q, A, m, r, hqs, hqe, sq, hr⟩ :=
    exists_etale_isPullback_presheaf_of_chart B S hS P hs he hV a h
  exact hdesc f hX hYs h q hqs hqe m r sq hr

/-- The fibre product of an object with itself over the terminal object is the product. -/
private theorem isIso_prodLift_pullback_terminal {C : Type*} [Category C] [HasTerminal C]
    [HasBinaryProducts C] {Z : C} (k : Z ⟶ ⊤_ C) [HasPullback k k] :
    IsIso (prod.lift (pullback.fst k k) (pullback.snd k k)) := by
  refine ⟨pullback.lift prod.fst prod.snd (Subsingleton.elim _ _), ?_, ?_⟩
  · apply pullback.hom_ext <;> simp
  · apply prod.hom_ext <;> simp

/-- Let `f : X ⟶ Y` be a morphism to an algebraic space. If the diagonal of `f` is representable,
then so is the diagonal of `X`. -/
theorem relativelyRepresentable_diag_of_diagonal
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y}
    (hd : yoneda.relativelyRepresentable (pullback.diagonal f)) :
    yoneda.relativelyRepresentable (diag X) := by
  set t : Y ⟶ ⊤_ _ := terminal.from Y
  have he : IsIso (prod.lift (pullback.fst (f ≫ t) (f ≫ t))
      (pullback.snd (f ≫ t) (f ≫ t))) := isIso_prodLift_pullback_terminal (f ≫ t)
  have key : diag X = pullback.diagonal f ≫ pullback.mapDesc f f t ≫
      prod.lift (pullback.fst (f ≫ t) (f ≫ t)) (pullback.snd (f ≫ t) (f ≫ t)) := by
    apply prod.hom_ext <;> simp
  exact key ▸ MorphismProperty.comp_mem _ _ _ hd
    (MorphismProperty.comp_mem _ _ _
      (relativelyRepresentable_mapDesc B S hS f f t hY)
      (Functor.relativelyRepresentable.of_isIso _ _))

end Space

namespace Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {P : MorphismProperty Scheme.{u}}

/-- **[Stacks, Tag 03I2], under effective descent for `P`.** Let `f : X ⟶ Y` be a morphism from a
sheaf to an algebraic space over `S`. If the base change of `f` to a surjective étale chart of `Y`
is representable with `P`, then `X` is an algebraic space over `S` and `f` is representable with
`P`. -/
theorem isAlgebraicSpace_and_presheaf_of_surjectiveEtaleChart_of_descent [P.RespectsIso]
    (hdesc : IsEffectiveDescentAlongSurjectiveEtale B S hS P)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)
    (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y}
    {U : BigFppfOver B S hS} {g : yoneda.obj U ⟶ Y}
    (hs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) g)
    (he : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) g)
    (hV : (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f g)) :
    IsAlgebraicSpace B S hS X ∧
      (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf f :=
  have hfP := presheaf_of_surjectiveEtaleChart hdesc hX hY.isSheaf hs he hV
  ⟨isAlgebraicSpace_of_relativelyRepresentable B S hS f hfP.rep hY, hfP⟩

end Space

end AlgebraicGeometry
