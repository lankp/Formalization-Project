/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformSpaceFlatEtaleDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleChartSmallerBase
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.Fppf
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FppfSourceLocalityFiniteType
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupFinality
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ReesProjBaseChangeComposition
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformEtaleChartSubspace
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartIdealSheafPreimage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatPermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SectionSpaceFinitePart
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparisonTopologies
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import SchemeTheory.Descent.AffineOpenEtaleLocal
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.AdmissibleDominating
public import SchemeTheory.Divisors.ReesSituationComparison

/-!
# Flatness of a strict transform is étale local on the source

Let `b : A' ⟶ A` be the blowup of an algebraic space in a closed subspace and `f : X ⟶ A` a
morphism.

## Main results

* `AlgebraicGeometry.Space.isLocallyOfFinitePresentation_of_comp_of_isEtale_of_isSurjective`: a
  morphism is locally of finite presentation if its composition with a surjective étale morphism to
  its source is.
* `isFlat_and_isLocallyOfFinitePresentation_strictTransformSpaceToBlowUp_of_comp`, in the same
  namespace: for `V ⟶ X` surjective étale, the strict transform of `X` is flat and locally of finite
  presentation over `A'` if that of `V` is.

## References

* [Stacks, Tag 0863]
* [Stacks, Tag 087E], first step of the proof
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `q` be a surjective étale morphism of algebraic spaces. If `q ≫ f` is locally of finite
presentation, then so is `f` ([Stacks, Tag 06EV]). -/
theorem isLocallyOfFinitePresentation_of_comp_of_isEtale_of_isSurjective
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hZ : IsAlgebraicSpace B S hS Z) {q : X ⟶ Y} (hq : IsEtale B S hS q)
    (hqs : IsSurjective B S hS q) {f : Y ⟶ Z}
    (hf : IsLocallyOfFinitePresentation B S hS (q ≫ f)) :
    IsLocallyOfFinitePresentation B S hS f := by
  let Xs : AlgebraicSpaces B S hS := ⟨X, hX⟩
  let Ys : AlgebraicSpaces B S hS := ⟨Y, hY⟩
  let Zs : AlgebraicSpaces B S hS := ⟨Z, hZ⟩
  let P : MorphismProperty (AlgebraicSpaces B S hS) :=
    fun ⦃_ _ : AlgebraicSpaces B S hS⦄ k ↦ IsLocallyOfFinitePresentation B S hS k.hom
  have : P.IsLocalAtSource (Topology.precoverage.{u, 0} .fppf B S hS) :=
    isLocallyOfFinitePresentation_isLocalAtSource_fppf.{u, 0} B S hS
  have hR : Presieve.ofArrows (fun _ : PUnit.{1} ↦ Xs) (fun _ ↦ (ObjectProperty.homMk q :
      Xs ⟶ Ys)) ∈ Topology.precoverage.{u, 0} .fppf B S hS Ys :=
    ⟨PUnit.{1}, _, _, rfl, hY, fun _ ↦ hX, isFppfCovering_of_isEtaleCovering B S hS
      ⟨hY, fun _ ↦ hX, fun _ ↦ hq,
        Set.eq_univ_iff_forall.mpr fun y ↦ Set.mem_iUnion.mpr ⟨⟨⟩, hqs y⟩⟩⟩
  change P (ObjectProperty.homMk f : Ys ⟶ Zs)
  exact MorphismProperty.IsLocalAtSource.of_forall_comp (P := P) hR fun _ _ ⟨_⟩ ↦ hf

/-- The preimage of a closed subspace under the identity is that subspace. -/
@[simp]
theorem preimageClosedSubspace_id {A : AlgebraicSpaces B S hS}
    (Z : ClosedSubspaces B S hS A.1) : preimageClosedSubspace (𝟙 A) Z = Z :=
  Subtype.ext (Subfunctor.preimage_id Z.1)

/-- Let `can : X ⟶ Y` be surjective and étale, `G` a closed subspace of `Y` and `G'` its preimage.
Then `G'` is an algebraic space and `G' ⟶ G` is surjective and étale. -/
private theorem exists_isEtale_isSurjective_of_eq_preimage {X Y : AlgebraicSpaces B S hS}
    {can : X ⟶ Y} (hcan : IsEtale B S hS can.hom) (hcans : IsSurjective B S hS can.hom)
    {G : Subfunctor Y.1} (hG : IsClosedSubspace B S hS G) {G' : Subfunctor X.1}
    (h : G' = G.preimage can.hom) :
    IsAlgebraicSpace B S hS G'.toFunctor ∧ ∃ r : G'.toFunctor ⟶ G.toFunctor,
      IsEtale B S hS r ∧ IsSurjective B S hS r ∧ r ≫ G.ι = G'.ι ≫ can.hom := by
  subst h
  have hG' := (isClosedSubspace_preimage B S hS can.hom G Y.2 X.2 hG).1
  let Gs : AlgebraicSpaces B S hS := ⟨G.toFunctor, hG.1⟩
  let Gps : AlgebraicSpaces B S hS := ⟨(G.preimage can.hom).toFunctor, hG'⟩
  have hsq : IsPullback (ObjectProperty.homMk (G.preimage can.hom).ι : Gps ⟶ X)
      (ObjectProperty.homMk (G.fromPreimage can.hom) : Gps ⟶ Gs) can
      (ObjectProperty.homMk G.ι : Gs ⟶ Y) :=
    IsPullback.of_map (ObjectProperty.ι _)
      (ObjectProperty.hom_ext _ (Subfunctor.fromPreimage_ι G can.hom).symm)
      (Subfunctor.isPullback_preimage can.hom G).flip
  exact ⟨hG', G.fromPreimage can.hom,
    isEtale_of_isPullback_of_isAlgebraicSpace B S hS (Subfunctor.isPullback_preimage can.hom G)
      hG' hG.1 X.2 Y.2 hcan,
    isSurjective_of_isPullback B S hS hsq hcans, Subfunctor.fromPreimage_ι G can.hom⟩

/-- Let `b : A' ⟶ A` be the blowup of `A` in a closed subspace, `f : X ⟶ A` a morphism of algebraic
spaces and `u : V ⟶ X` surjective and étale. If the strict transform of `V` is flat and locally of
finite presentation over `A'`, then so is that of `X`. -/
theorem isFlat_and_isLocallyOfFinitePresentation_strictTransformSpaceToBlowUp_of_comp
    {A X V A' : AlgebraicSpaces B S hS} {Z : ClosedSubspaces B S hS A.1} {b : A' ⟶ A}
    (hb : IsBlowupAlong B S hS Z b) (f : X ⟶ A) (u : V ⟶ X) (hu : IsEtale B S hS u.hom)
    (hus : IsSurjective B S hS u.hom)
    (hflat : IsFlat B S hS
      (strictTransformSpaceToBlowUp B S hS (u ≫ f) b (Z.1.preimage b.hom)).hom)
    (hlfp : IsLocallyOfFinitePresentation B S hS
      (strictTransformSpaceToBlowUp B S hS (u ≫ f) b (Z.1.preimage b.hom)).hom) :
    IsFlat B S hS (strictTransformSpaceToBlowUp B S hS f b (Z.1.preimage b.hom)).hom ∧
      IsLocallyOfFinitePresentation B S hS
        (strictTransformSpaceToBlowUp B S hS f b (Z.1.preimage b.hom)).hom := by
  obtain ⟨m, can, hpbm, hcan, -, h2, hpb, heq⟩ :=
    exists_strictTransformSubfunctor_eq_preimage hb (v := 𝟙 A)
      (isEtale_of_isIso B S hS (𝟙 A.1) : IsEtale B S hS (show A ⟶ A from 𝟙 A).hom) hu
      (w := u ≫ f) (Category.comp_id _).symm (by rwa [preimageClosedSubspace_id])
  rw [preimageClosedSubspace_id] at heq
  have : IsIso m := hpbm.isIso_snd_of_isIso
  have : IsIso m.hom := (inferInstance : IsIso ((ObjectProperty.ι _).map m))
  have hG := strictTransformSubfunctor_isClosedSubspace B S hS f b (Z.1.preimage b.hom)
  obtain ⟨hG', r, hr, hrs, hrG⟩ := exists_isEtale_isSurjective_of_eq_preimage hcan
    (isSurjective_of_isPullback B S hS hpb.flip hus) hG heq
  have key (P : MorphismProperty Scheme.{u}) (h : HoldsOnEveryEtaleChart B S hS P
      (strictTransformSpaceToBlowUp B S hS (u ≫ f) b (Z.1.preimage b.hom)).hom) :
      HoldsOnEveryEtaleChart B S hS P
        (r ≫ (strictTransformSpaceToBlowUp B S hS f b (Z.1.preimage b.hom)).hom) := by
    have e := (holdsOnEveryEtaleChart_comp_iso_iff B S hS P _ m.hom).2 h
    have h2' := congrArg (fun k ↦ k.hom) h2
    have hc := (congrArg (· ≫ (strictTransformPullbackToBlowUp B S hS f b).hom) hrG).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2').trans (Category.assoc _ _ _).symm))
    exact Eq.subst (motive := HoldsOnEveryEtaleChart B S hS P)
      (hc.symm.trans (Category.assoc _ _ _)) e
  exact ⟨isFlat_of_comp_of_isSurjective_of_isFlat B S hS hG' hG.1 _ _ hrs
      (isFlat_of_isEtale B S hS hr) (key _ hflat),
    isLocallyOfFinitePresentation_of_comp_of_isEtale_of_isSurjective hG' hG.1 A'.2 hr hrs
      (key _ hlfp)⟩

end AlgebraicGeometry.Space

end
