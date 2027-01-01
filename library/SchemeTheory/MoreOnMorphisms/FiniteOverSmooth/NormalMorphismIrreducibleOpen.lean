/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/NormalMorphismIrreducibleOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.FpqcDescentProperties.NoetherianNormalDecomposition
public import SchemeTheory.MoreOnMorphisms.ConnectedComponentSection.ConnectedOpenSpreadOut
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.NormalFibre
public import SchemeTheory.Varieties.Descent.FpqcDescentProperties.PullbackNormal

/-!
# Spreading out a geometrically irreducible open in a fibre of a normal morphism

Let `h : Y ⟶ S` be normal and of finite presentation and let `T` be a geometrically irreducible open
subscheme of the fibre of `h` over a point `s`. After an affine elementary étale neighbourhood of
`s`, the open `T` is the trace on the fibre of a quasi-compact open of the base change all of whose
fibres are geometrically integral.

The corresponding statement for geometrically connected fibres is Tag 055W. The fibres of the open
that it provides are geometrically normal, and a connected Noetherian normal scheme is integral
(Tag 033M).

## Main results

* `AlgebraicGeometry.exists_etaleNeighborhood_geometricallyIntegral`: a geometrically irreducible
  open of a fibre of a normal morphism is, after an elementary étale base change, the trace of a
  quasi-compact open with geometrically integral fibres ([Stacks, Tag 057J]).

## References

* [Stacks Project, Lemma 37.46.4 (Tag 057J)](https://stacks.math.columbia.edu/tag/057J)
* [Stacks Project, Lemma 37.46.2 (Tag 055W)](https://stacks.math.columbia.edu/tag/055W)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A geometrically connected morphism of finite type whose base changes to fields are normal is
geometrically integral. -/
theorem geometricallyIntegral_of_geometricallyConnected_of_isNormal {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [QuasiCompact f] [hconn : GeometricallyConnected f]
    (hnormal : ∀ (K : Type u) [Field K] (q : Spec (.of K) ⟶ Y),
      IsNormal (pullback f q : Scheme.{u})) :
    GeometricallyIntegral f := by
  rw [GeometricallyIntegral.eq_geometrically]
  intro K _ q Z fst snd hpull
  have : IsLocallyNoetherian (pullback f q : Scheme.{u}) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f q)
  have : CompactSpace (pullback f q : Scheme.{u}) :=
    (quasiCompact_iff_compactSpace (pullback.snd f q)).mp inferInstance
  have : IsNoetherian (pullback f q : Scheme.{u}) := ⟨⟩
  have : IsNormal (pullback f q : Scheme.{u}) := hnormal K q
  have : ConnectedSpace (pullback f q : Scheme.{u}) :=
    hconn.geometrically_connectedSpace q _ _ (IsPullback.of_hasPullback f q)
  have : IrreducibleSpace (pullback f q : Scheme.{u}) :=
    irreducibleSpace_of_isNormal_of_connectedSpace _ inferInstance
  have : IsReduced (pullback f q : Scheme.{u}) := isReduced_of_isNormal _
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  exact ⟨(Scheme.homeoOfIso hpull.isoPullback).irreducibleSpace_iff.mpr inferInstance,
    isReduced_of_isOpenImmersion hpull.isoPullback.hom⟩

/-- The base change of a normal morphism to a field is normal. -/
private theorem isNormal_pullback_spec {Y S : Scheme.{u}} (h : Y ⟶ S)
    (hnormal : Scheme.Hom.IsNormal h) (K : Type u) [Field K] (q : Spec (.of K) ⟶ S) :
    IsNormal (pullback h q : Scheme.{u}) := by
  obtain ⟨⟨s, φ⟩, hq⟩ := (Scheme.SpecToEquivOfField K S).symm.surjective q
  have hq' : Spec.map φ ≫ S.fromSpecResidueField s = q := by
    simpa [Scheme.SpecToEquivOfField] using hq
  have : IsNormal (Spec (.of K)) := isNormal_spec_of_isIntegrallyClosed K
  have : IsNormal (pullback (pullback.snd h (S.fromSpecResidueField s)) (Spec.map φ) :
      Scheme.{u}) :=
    isNormal_pullback_of_isGeometricallyNormal (h.fiberToSpecResidueField s) (Spec.map φ)
      (hnormal.isGeometricallyNormal_fiber s)
  exact isNormal_of_iso (pullback.congrHom rfl hq'.symm ≪≫
    (pullbackLeftPullbackSndIso h (S.fromSpecResidueField s) (Spec.map φ)).symm)

/-- **Tag 057J**: a geometrically irreducible open in a fibre of a normal morphism of finite
presentation is, after an affine elementary étale base change, the trace on the fibre of a
quasi-compact open with geometrically integral fibres. -/
@[stacks 057J]
theorem exists_etaleNeighborhood_geometricallyIntegral
    {Y S : Scheme.{u}} (h : Y ⟶ S) (s : S) (T : (h.fiber s).Opens) (hfp : FinitePresentation h)
    (hnormal : Scheme.Hom.IsNormal h)
    [GeometricallyIrreducible (T.ι ≫ h.fiberToSpecResidueField s)] :
    ∃ (U : EtaleNeighborhood S s) (_ : U.IsElementary) (_ : IsAffine U.scheme)
      (V : (pullback h U.toBase).Opens),
      QuasiCompact V.ι ∧ GeometricallyIntegral (V.ι ≫ pullback.snd h U.toBase) ∧
      ∀ x : (pullback.snd h U.toBase).fiber U.point,
        ((pullback.snd h U.toBase).fiberι U.point x ∈ V) ↔
          pullback.fst h U.toBase ((pullback.snd h U.toBase).fiberι U.point x) ∈
            h.fiberι s '' (T : Set (h.fiber s)) := by
  have : Flat h := hnormal.flat
  have : GeometricallyReduced h := hnormal.geometricallyReduced
  have : LocallyOfFinitePresentation h := hfp.locallyOfFinitePresentation
  have : QuasiCompact h := hfp.quasiCompact
  have : GeometricallyConnected (T.ι ≫ h.fiberToSpecResidueField s) := by
    refine ⟨fun K _ y Z fst snd hpull ↦ ?_⟩
    have := GeometricallyIrreducible.geometrically_irreducibleSpace (K := K) y fst snd hpull
    infer_instance
  obtain ⟨U, hU, hUa, V, hVqc, hVconn, hVT⟩ :=
    exists_elementaryEtaleNeighborhood_open_geometricallyConnected h s T hfp
  refine ⟨U, hU, hUa, V, hVqc,
    geometricallyIntegral_of_geometricallyConnected_of_isNormal _ fun K _ q ↦ ?_, hVT⟩
  have := isNormal_pullback_spec h hnormal K (q ≫ U.toBase)
  exact isNormal_of_isOpenImmersion
    ((pullbackRightPullbackFstIso (pullback.snd h U.toBase) q V.ι).inv ≫
      pullback.snd V.ι (pullback.fst (pullback.snd h U.toBase) q) ≫
      (pullbackLeftPullbackSndIso h U.toBase q).hom)

end AlgebraicGeometry
