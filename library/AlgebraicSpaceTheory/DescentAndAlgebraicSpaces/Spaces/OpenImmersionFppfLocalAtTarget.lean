/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/OpenImmersionFppfLocalAtTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiFiniteFpqcLocalAtTarget
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SeparatedFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteSeparatedRepresentable
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.FppfCoverings
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Descent.FpqcOpenImmersion
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale

/-!
# Open immersions are fppf local on the base

## Main results

* `AlgebraicGeometry.Space.openImmersion_isLocalAtTarget_fppf`: being an open immersion is fppf
  local on the base.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space

/-- Let the morphism `T' ⟶ T` of the site, composed with `k : T ⟶ Y`, factor through `Y' ⟶ Y`. If
the base change of `f : X ⟶ Y` to `Y'` is an open immersion, then so is the base change of
`T ×[Y] X ⟶ T` to `T'`. -/
private theorem isOpenImmersion_pullback_snd_of_comp_eq
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Y' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (hf : IsOpenImmersion B S hS (pullback.snd f g)) {P T T' : BigFppfOver B S hS}
    {p : yoneda.obj P ⟶ X} {q : P ⟶ T} {k : yoneda.obj T ⟶ Y}
    (sq : IsPullback p (yoneda.map q) f k) {n : T' ⟶ T} {a : yoneda.obj T' ⟶ Y'}
    (ha : yoneda.map n ≫ k = a ≫ g) :
    AlgebraicGeometry.IsOpenImmersion (pullback.snd ((BigFppfOver.toScheme B S hS).map q)
      ((BigFppfOver.toScheme B S hS).map n)) := by
  let Q := (MorphismProperty.inverseImage (@AlgebraicGeometry.IsOpenImmersion.{u})
    (BigFppfOver.toScheme B S hS)).presheaf
  have : Q.IsStableUnderBaseChange := MorphismProperty.relative_isStableUnderBaseChange _
  have sq' := ((IsPullback.of_hasPullback q n).map yoneda).paste_horiz sq
  rw [ha] at sq'
  refine (MorphismProperty.pullback_snd_iff_of_isPullback _
    ((IsPullback.of_hasPullback q n).map (BigFppfOver.toScheme B S hS))).2 ?_
  exact (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ _).1
    (Q.of_isPullback (sq'.of_right' (IsPullback.of_hasPullback f g)) hf)

/-- The base changes of a morphism to an fppf covering of the target are open immersions only if the
morphism is relatively representable. -/
private theorem relativelyRepresentable_of_isOpenImmersion_fppf
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) {R : Presieve Y} (hR : R ∈ Topology.precoverage.{u, v} .fppf B S hS Y)
    (hf : ∀ ⦃Z : AlgebraicSpaces B S hS⦄ ⦃g : Z ⟶ Y⦄, R g →
      openImmersionProperty B S hS (pullback.snd f g)) :
    yoneda.relativelyRepresentable f.hom := by
  have : (separatedProperty B S hS).IsLocalAtTarget (Topology.precoverage.{u, v} .fppf B S hS) :=
    .of_le (fppfPrecoverage_le_fpqcPrecoverage B S hS)
  exact relativelyRepresentable_of_isLocallyQuasiFinite_isSeparated B S hS f.hom
    X.property Y.property
    ((isLocallyQuasiFinite_isLocalAtTarget_fppf.{u, v} B S hS).of_forall_pullbackSnd hR fun hg ↦
      isLocallyQuasiFinite_of_isImmersion B S hS _ (isImmersion_of_isOpenImmersion B S hS (hf hg)))
    (this.of_forall_pullbackSnd hR fun hg ↦
      isSeparated_of_isImmersion B S hS (isImmersion_of_isOpenImmersion B S hS (hf hg)))

/-- Being an open immersion is local on the base for the fppf topology on the algebraic spaces over
`S` (see [Stacks, Tag 041X]). -/
theorem openImmersion_isLocalAtTarget_fppf
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    (openImmersionProperty B S hS).IsLocalAtTarget
      (Topology.precoverage.{u, v} .fppf B S hS) where
  pullbackSnd _ _ hf := isOpenImmersion_of_isPullback B S hS (IsPullback.of_hasPullback _ _) hf
  of_forall_pullbackSnd := by
    intro Y X f R hR hf
    refine ⟨relativelyRepresentable_of_isOpenImmersion_fppf B S hS f hR fun _ _ hg ↦ hf hg, ?_⟩
    intro Z V k p q sq
    obtain ⟨I, Yi, gi, rfl, hcov⟩ := hR
    obtain ⟨T, t, hT⟩ := exists_fppfCovering_scheme_refinement B S hS _ _
      (isFppfCovering_fibreProduct B S hS Yi gi (ObjectProperty.homMk k : schemeSpace Z ⟶ Y)
        hcov.2.2)
    let n (i : I) : T i ⟶ Z := yoneda.preimage (t i ≫ pullback.fst k (gi i).hom)
    have hn (i : I) : yoneda.map (n i) = t i ≫ pullback.fst k (gi i).hom := yoneda.map_preimage _
    have hmem := yoneda_fppfCovering_mem_fppfPrecoverage B S hS T Z n (by simp only [hn]; exact hT)
    have : MorphismProperty.IsLocalAtTarget (@AlgebraicGeometry.IsOpenImmersion.{u})
        Scheme.fppfPrecoverage := .of_le Scheme.fppfPrecoverage_le_fpqcPrecoverage
    refine MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd
      (P := @AlgebraicGeometry.IsOpenImmersion.{u}) hmem ?_
    rintro _ _ _ ⟨i⟩
    let Q := (MorphismProperty.inverseImage (@AlgebraicGeometry.IsOpenImmersion.{u})
      (BigFppfOver.toScheme B S hS)).presheaf
    have : Q.IsStableUnderBaseChange := MorphismProperty.relative_isStableUnderBaseChange _
    exact isOpenImmersion_pullback_snd_of_comp_eq B S hS
      ((AlgebraicSpaces.hom_pullback_snd_iff B S hS Q f (gi i)).1 (hf (.mk i))) sq
      (a := t i ≫ pullback.snd k (gi i).hom)
      ((congrArg (· ≫ k) (hn i)).trans <| (Category.assoc _ _ _).trans <|
        (congrArg (t i ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm)

end AlgebraicGeometry.Space

end
