/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/Fpqc/UniversallyClosed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Groupoids.GroupActionRelation
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcOpenSubspaceDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Open
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.ModulesOnSites.IdealSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.EpiOver
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.IdealEquality
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.FlatBaseChange
public import SchemeTheory.Divisors.SequenceSpreadingOut
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.AffineSpaceImmersion
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.Schemes.IdealSheafAffine
public import SchemeTheory.Schemes.ModuleSpecGammaAdditive

/-!
# Universally closed morphisms are fpqc local on the base

## Main results

* `CategoryTheory.MorphismProperty.pullback_snd_of_refines`: a property stable under base change
  passes from the base change along `g` to the base change along a morphism that factors through
  `g`.
* `AlgebraicGeometry.Scheme.isClosed_of_fpqc_preimages`: a subset of a scheme is closed if its
  preimages under an fpqc covering family are.
* `AlgebraicGeometry.Space.pointsMap_preimage_image_of_isPullback`: in a cartesian square of
  algebraic spaces the image of the preimage of a set of points is the preimage of its image.
* `AlgebraicGeometry.Space.isClosedMorphism_of_fpqc_schemeCover`: a morphism to a scheme is closed
  if its base changes along an fpqc covering family are.
* `AlgebraicGeometry.Space.universallyClosed_isLocalAtTarget_fpqc`: being universally closed is
  fpqc local on the base.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.MorphismProperty

/-- Let `q` be the base change of `f : X ⟶ Y` along `h : T ⟶ Y`, and let `b : U ⟶ T` be such that
`b ≫ h` factors through `g : V ⟶ Y`. If the base change of `f` along `g` has a property stable
under base change, then so has the base change of `q` along `b`. -/
theorem pullback_snd_of_refines {C : Type*} [Category C] [HasPullbacks C]
    (P : MorphismProperty C) [P.IsStableUnderBaseChange]
    {X Y T U V : C} (f : X ⟶ Y) (g : V ⟶ Y) (h : T ⟶ Y) (b : U ⟶ T) (a : U ⟶ V)
    (hab : a ≫ g = b ≫ h) {W : C} {p : W ⟶ X} {q : W ⟶ T} (sq : IsPullback p q f h)
    (hf : P (pullback.snd f g)) : P (pullback.snd q b) := by
  have outer := (IsPullback.of_hasPullback q b).paste_horiz sq
  have outer' : IsPullback (pullback.fst q b ≫ p) (pullback.snd q b) f (a ≫ g) := by
    rwa [hab]
  exact P.of_isPullback (outer'.of_right' (IsPullback.of_hasPullback f g)) hf

end CategoryTheory.MorphismProperty

namespace AlgebraicGeometry.Scheme

/-- A subset of a scheme is closed if its preimages under the members of an fpqc covering family
are closed. -/
theorem isClosed_of_fpqc_preimages {Y : Scheme.{u}} {I : Type v} {X : I → Scheme.{u}}
    (f : ∀ i, X i ⟶ Y) (hf : Presieve.ofArrows X f ∈ Scheme.fpqcPrecoverage Y)
    (W : Set Y) (hW : ∀ i, IsClosed ((f i) ⁻¹' W)) : IsClosed W :=
  isOpen_compl_iff.mp
    (AlgebraicGeometry.Space.isOpen_of_fpqc_preimages f hf Wᶜ fun i ↦ (hW i).isOpen_compl)

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- In a cartesian square of algebraic spaces over `S` with sides `p`, `q`, `g` and `f`, the
preimage under `f` of the image under `g` of a set of points is the image under `q` of its preimage
under `p` (see [Stacks, Tag 03H4]). -/
theorem pointsMap_preimage_image_of_isPullback {W Z X Y : AlgebraicSpaces B S hS}
    {p : W ⟶ Z} {q : W ⟶ X} {g : Z ⟶ Y} {f : X ⟶ Y} (sq : IsPullback p q g f)
    (A : Set (points B S hS Z.obj)) :
    pointsMap B S hS X.obj f.hom ⁻¹' (pointsMap B S hS Z.obj g.hom '' A) =
      pointsMap B S hS W.obj q.hom '' (pointsMap B S hS W.obj p.hom ⁻¹' A) := by
  ext x
  constructor
  · rintro ⟨z, hz, hzx⟩
    obtain ⟨w, rfl, hwx⟩ := exists_point_of_isPullback B S hS sq z x hzx
    exact ⟨w, hz, hwx⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨pointsMap B S hS W.obj p.hom w, hw, ?_⟩
    have h : pointsMap B S hS W.obj (p.hom ≫ g.hom) =
        pointsMap B S hS W.obj (q.hom ≫ f.hom) :=
      congrArg (fun k : W ⟶ Y ↦ pointsMap B S hS W.obj k.hom) sq.w
    simpa only [pointsMap_comp, Function.comp_apply] using congrFun h w

/-- A morphism from an algebraic space to a scheme is closed if its base changes along the members
of an fpqc covering family of the scheme are closed. -/
theorem isClosedMorphism_of_fpqc_schemeCover {X : AlgebraicSpaces B S hS}
    {T : BigFppfOver B S hS} (f : X ⟶ schemeSpace T)
    {I : Type v} (Tᵢ : I → BigFppfOver B S hS) (g : ∀ i, Tᵢ i ⟶ T)
    (hcover : Presieve.ofArrows (fun i ↦ (BigFppfOver.toScheme B S hS).obj (Tᵢ i))
        (fun i ↦ (BigFppfOver.toScheme B S hS).map (g i)) ∈
      Scheme.fpqcPrecoverage ((BigFppfOver.toScheme B S hS).obj T))
    (hf : ∀ i, isClosedMorphismProperty B S hS
      (pullback.snd f (schemeSpaceMap (g i)))) :
    isClosedMorphismProperty B S hS f := by
  intro A hA
  have key (i : I) : IsClosed ((BigFppfOver.toScheme B S hS).map (g i) ⁻¹'
      ((schemePointsHomeomorph B S hS T).symm ⁻¹' (pointsMap B S hS X.obj f.hom '' A))) := by
    have hpre : IsClosed (pointsMap B S hS (yoneda.obj (Tᵢ i)) (yoneda.map (g i)) ⁻¹'
        (pointsMap B S hS X.obj f.hom '' A)) := by
      have h := hf i _ (hA.preimage
        (continuous_pointsMap B S hS (pullback.fst f (schemeSpaceMap (g i))).hom))
      rwa [← pointsMap_preimage_image_of_isPullback B S hS (IsPullback.of_hasPullback f _) A] at h
    convert hpre.preimage (schemePointsHomeomorph B S hS (Tᵢ i)).symm.continuous using 1
    ext x
    simp only [Set.mem_preimage, schemePointsHomeomorph_symm_naturality]
  exact ((schemePointsHomeomorph B S hS T).symm.isClosed_preimage).mp
    (Scheme.isClosed_of_fpqc_preimages _ hcover _ key)

/-- **Stacks 041O.** Being universally closed is local on the base for the fpqc topology on the
algebraic spaces over `S`. -/
@[stacks 041O]
instance universallyClosed_isLocalAtTarget_fpqc :
    (universallyClosedProperty B S hS).IsLocalAtTarget
      (Topology.precoverage.{u, v} .fpqc B S hS) := by
  have heq : universallyClosedProperty B S hS =
      (isClosedMorphismProperty B S hS).universally := by
    funext X T g
    exact propext (universallyClosed_iff_universally_isClosedMorphism B S hS g)
  rw [heq]
  refine MorphismProperty.IsLocalAtTarget.mk_of_iff ?_
  intro X Y f R hR
  refine ⟨fun hf U g _ _ ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback f g) hf, fun hlocal ↦ ?_⟩
  refine (universallyClosed_iff_universally_isClosedMorphism B S hS f).mp
    (((universallyClosed_tfae B S hS X.property Y.property f.hom).out 3 1).mp ?_)
  intro T h hT
  obtain ⟨I, Yi, gi, rfl, hcover⟩ := hR
  obtain ⟨U, hfinite, hU, hfactor⟩ := hcover.2.2.2 ⟨T, hT⟩ h
  let h' : schemeSpace T ⟶ Y := ObjectProperty.homMk h
  change isClosedMorphismProperty B S hS
    (ObjectProperty.homMk (pullback.fst h f.hom) :
      AlgebraicSpaces.fiberProduct B S hS h' f ⟶ schemeSpace T)
  refine isClosedMorphism_of_fpqc_schemeCover B S hS _
    (fun j ↦ (BigAffineFppf.inclusion B S hS).obj (U.X j))
    (fun j ↦ (BigAffineFppf.inclusion B S hS).map (U.f j)) ?_ fun j ↦ ?_
  · simp only [PreZeroHypercover.presieve₀, Presieve.map_ofArrows] at hU
    exact hU
  · obtain ⟨i, a, ha⟩ := hfactor j
    apply MorphismProperty.universally_le
    exact MorphismProperty.pullback_snd_of_refines
      ((isClosedMorphismProperty B S hS).universally) f (gi i) h'
      (schemeSpaceMap ((BigAffineFppf.inclusion B S hS).map (U.f j)))
      (ObjectProperty.homMk a) (ObjectProperty.hom_ext _ ha)
      (AlgebraicSpaces.isPullback_fiberProduct B S hS h' f).flip (hlocal (gi i) (.mk i))

end AlgebraicGeometry.Space

end
