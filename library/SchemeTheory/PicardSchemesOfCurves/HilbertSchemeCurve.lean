/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertSchemeCurve.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctorAffineFibresRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeGroupSchemeQuotient
public import SchemeTheory.PicardSchemesOfCurves.HilbertFibreAffineOpen.Basic
public import SchemeTheory.Varieties.HQuasiProjectiveDimensionOne.Basic
public import SchemeTheory.Varieties.Curve.Defs
public import SchemeTheory.Varieties.Curve.SmoothRelativeDimension
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctorSeparated
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.AlgClosedField
public import SchemeTheory.RelativeCycles.Chow.RelativeCycles.SmoothSupportClopen
public import SchemeTheory.PicardSchemesOfCurves.HilbertFamilyPicardClass
public import SchemeTheory.Varieties.AmpleFromAffineNonvanishing.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Hilbert schemes of points of a proper curve

For a proper curve `X` over a field `k` the degree-`d` Hilbert functors of `X` are representable
([Stacks, Tag 0B9I], first assertion of (1)): a proper curve carries an ample invertible module
(Tag 09ND), so every finite set of points lies in an affine open (Tag 0B9B), and Tag 0B9A
applies. For a smooth curve the representing schemes are smooth of relative dimension `d`
(Tag 0B9H) and proper, by induction along the point-addition morphisms (Tag 0B9G).

## Main results

* `AlgebraicGeometry.hasAffineFinitePointsInFibres_of_isCurve`: finite sets of points of a proper
  curve lie in affine opens.
* `DCAG.Hilbert.nonempty_representsHilbertFunctorOfRank_of_isCurve`: representability.
* `DCAG.Hilbert.smoothOfRelativeDimension_and_isProper_of_isCurve`: for a smooth proper curve,
  every representing scheme is smooth of relative dimension `d` and proper (Tag 0B9I, (1)).
* `DCAG.Hilbert.isVariety_and_topologicalKrullDim_of_isCurve`: for a geometrically irreducible
  smooth proper curve, every representing scheme is a variety of dimension `d` (Tag 0B9I, (1)).

Tag 0B9I as a whole, with representability in (1) and the addition morphisms of (3), is assembled
in `StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeProperCurve`.

## References

* [Stacks Project, Tag 0B9I](https://stacks.math.columbia.edu/tag/0B9I)
* [Stacks Project, Tag 0B9B](https://stacks.math.columbia.edu/tag/0B9B)
* [Stacks Project, Tag 09ND](https://stacks.math.columbia.edu/tag/09ND)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- **Finite sets of points of a proper curve lie in affine opens**: a proper curve over a field
carries an ample invertible module (Tag 09ND). -/
theorem hasAffineFinitePointsInFibres_of_isCurve [IsProper f] [IsCurve k f] :
    HasAffineFinitePointsInFibres f := by
  have : IsNoetherian X :=
    DCAG.HQuasiProjectiveDimensionOne.isNoetherian_of_finiteType_over_field f
  have : X.IsSeparated :=
    DCAG.HQuasiProjectiveDimensionOne.isSeparated_of_isSeparated_over_field f
  obtain ⟨A, hA, hample⟩ :=
    AlgebraicGeometry.Scheme.Modules.exists_isAmple_of_topologicalKrullDim_one X
      (IsCurve.topologicalKrullDim_eq_one (k := k) (f := f))
  have : DCAG.Ample.IsInvertibleModule X A :=
    DCAG.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ hA
  exact DCAG.HilbertFibreAffineOpen.hasAffineFinitePointsInFibres_of_modulesIsAmple f A hample

end AlgebraicGeometry

namespace DCAG.Hilbert

/-- **The Hilbert functors of a proper curve are representable** (Stacks 0B9I, the
representability in (1)). -/
theorem nonempty_representsHilbertFunctorOfRank_of_isCurve (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] [IsCurve k f] (d : ℕ) :
    Nonempty (Σ H : Over (Spec (.of k)), RepresentsHilbertFunctorOfRank (Over.mk f) H d) :=
  have : IsSeparated (Over.mk f).hom := inferInstanceAs (IsSeparated f)
  exists_representsHilbertFunctorOfRank_of_affineFibres (Over.mk f) d fun s x hx ↦ by
    obtain ⟨U, hU, hsub⟩ := hasAffineFinitePointsInFibres_of_isCurve k f s (Set.range x)
      (Set.finite_range x) (Set.range_subset_iff.2 hx)
    exact ⟨U, hU, fun i ↦ hsub ⟨i, rfl⟩⟩

/-- Properties of the structure morphism of a representing scheme do not depend on the choice of
the representing scheme: two representing schemes are isomorphic over `S`. -/
theorem hom_eq_comp_isoOver {S : Scheme.{u}} {X H H' : Over S} {d : ℕ}
    (h : RepresentsHilbertFunctorOfRank X H d) (h' : RepresentsHilbertFunctorOfRank X H' d) :
    H.hom = (h.isoOver h').hom.left ≫ H'.hom :=
  (Over.w (h.isoOver h').hom).symm

/-- The structure morphism of a product `H ×_S X` with a proper `X ⟶ S` is proper when that of
`H` is. -/
@[ega "II 5.4.2" "(iv), special case"]
theorem isProper_prod_hom {S : Scheme.{u}} (H X : Over S) [IsProper X.hom] [IsProper H.hom] :
    IsProper (H ⨯ X).hom := by
  have hpull : IsProper (pullback.fst H.hom X.hom) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper)
      (IsPullback.of_hasPullback H.hom X.hom).flip inferInstance
  have hsq : IsPullback (Over.prodLeftIsoPullback H X).hom
      ((prod.fst : H ⨯ X ⟶ H).left) (pullback.fst H.hom X.hom) (𝟙 H.left) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Over.prodLeftIsoPullback_hom_fst]⟩
  have hfst : IsProper ((prod.fst : H ⨯ X ⟶ H).left) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper) hsq hpull
  rw [← Over.w (prod.fst : H ⨯ X ⟶ H)]
  infer_instance

/-- Point addition `H ×_S X ⟶ H'` is surjective. -/
private theorem surjective_addPoint_left {S : Scheme.{u}} {X H H' : Over S} {d : ℕ}
    [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    (hH : RepresentsHilbertFunctorOfRank X H d)
    (hH' : RepresentsHilbertFunctorOfRank X H' (d + 1)) : Surjective (addPoint hH hH').left :=
  have := (isPointAddition_addPoint hH hH').isFiniteLocallyFreeOfRank_left
  DCAG.Morphisms.surjective_of_isFiniteLocallyFreeOfRank _ (d + 1) (Nat.succ_ne_zero d)

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- **Stacks Project, Tag 0B9I, (1), smoothness and properness.** Let `X` be a smooth proper
curve over a field `k`. Every scheme representing the degree-`d` Hilbert functor of `X` is smooth
of relative dimension `d` and proper over `k`.

Smoothness is Tag 0B9H; properness follows by induction on `d` from the point-addition morphisms
`H^d ×_k X ⟶ H^{d+1}` of Tag 0B9G, which are finite locally free of degree `d + 1`, hence
surjective, so that `H^{d+1}` is universally closed over `k` (Tag 03GN), and separated by Tag
0B98. -/
@[stacks 0B9I "(1), ingredient: every representing scheme is smooth of relative dimension d and \
proper. The whole of (1), with representability, is \
DCAG.Hilbert.exists_representsHilbertFunctorOfRank_isVariety_of_isCurve"]
theorem smoothOfRelativeDimension_and_isProper_of_isCurve [IsProper f] [IsCurve k f] [Smooth f]
    (d : ℕ) (H : Over (Spec (.of k))) (hH : RepresentsHilbertFunctorOfRank (Over.mk f) H d) :
    SmoothOfRelativeDimension d H.hom ∧ IsProper H.hom := by
  have : SmoothOfRelativeDimension 1 (Over.mk f).hom :=
    smoothOfRelativeDimension_one_of_isCurve k f
  have : IsSeparated (Over.mk f).hom := inferInstanceAs (IsSeparated f)
  have : IsProper (Over.mk f).hom := inferInstanceAs (IsProper f)
  let Hc : ℕ → Over (Spec (.of k)) := fun d ↦
    (nonempty_representsHilbertFunctorOfRank_of_isCurve k f d).some.1
  let hHc : ∀ d, RepresentsHilbertFunctorOfRank (Over.mk f) (Hc d) d := fun d ↦
    (nonempty_representsHilbertFunctorOfRank_of_isCurve k f d).some.2
  have hsm : ∀ d, SmoothOfRelativeDimension d (Hc d).hom :=
    smoothOfRelativeDimension_of_represents Hc hHc
  have hpr (d : ℕ) : IsProper (Hc d).hom := by
    induction d with
    | zero =>
      have := isIso_hom_of_representsHilbertFunctorOfRank_zero (hHc 0)
      infer_instance
    | succ d ih =>
      have := isProper_prod_hom (Hc d) (Over.mk f)
      have := hsm (d + 1)
      have : Smooth (Hc (d + 1)).hom := SmoothOfRelativeDimension.smooth (d + 1) _
      have : IsSeparated (Hc (d + 1)).hom :=
        isSeparated_of_representsHilbertFunctorOfRank _ _ _ (hHc (d + 1))
      let p := addPoint (hHc d) (hHc (d + 1))
      have := surjective_addPoint_left (hHc d) (hHc (d + 1))
      have : UniversallyClosed (p.left ≫ (Hc (d + 1)).hom) := by
        rw [Over.w p]
        infer_instance
      have : UniversallyClosed (Hc (d + 1)).hom :=
        UniversallyClosed.of_comp_surjective p.left _
      exact ⟨⟩
  have := hsm d
  have := hpr d
  rw [hom_eq_comp_isoOver hH (hHc d)]
  have h0 : SmoothOfRelativeDimension (0 + d) ((hH.isoOver (hHc d)).hom.left ≫ (Hc d).hom) :=
    inferInstance
  rw [zero_add] at h0
  exact ⟨h0, inferInstance⟩

/-- An isomorphism of schemes carries irreducibility across. -/
theorem irreducibleSpace_of_iso {Y Y' : Scheme.{u}} (e : Y ≅ Y') [IrreducibleSpace Y] :
    IrreducibleSpace Y' :=
  Function.Surjective.irreducibleSpace e.hom.continuous (Scheme.homeoOfIso e).surjective

/-- **Stacks Project, Tag 0B9I, (1), the varieties.** Let `X` be a geometrically irreducible
smooth proper curve over a field `k`. Every scheme representing the degree-`d` Hilbert functor of
`X` is a variety of dimension `d` over `k`.

By induction on `d`: `H^0` is a point, and `H^{d+1}` is the image of the irreducible scheme
`H^d ×_k X` (Tag 038F) under the surjective point-addition morphism of Tag 0B9G; smooth and
connected over a field it is integral, and its dimension is its relative dimension `d`. -/
@[stacks 0B9I "(1), ingredient: every representing scheme is a variety of dimension d. The whole \
of (1), with representability, is \
DCAG.Hilbert.exists_representsHilbertFunctorOfRank_isVariety_of_isCurve"]
theorem isVariety_and_topologicalKrullDim_of_isCurve [IsProper f] [IsCurve k f] [Smooth f]
    [GeometricallyIrreducible f] (d : ℕ) (H : Over (Spec (.of k)))
    (hH : RepresentsHilbertFunctorOfRank (Over.mk f) H d) :
    IsVariety k H.hom ∧ topologicalKrullDim H.left = d := by
  have : SmoothOfRelativeDimension 1 (Over.mk f).hom :=
    smoothOfRelativeDimension_one_of_isCurve k f
  have : IsSeparated (Over.mk f).hom := inferInstanceAs (IsSeparated f)
  have : GeometricallyIrreducible (Over.mk f).hom := inferInstanceAs (GeometricallyIrreducible f)
  have : Smooth (Over.mk f).hom := inferInstanceAs (Smooth f)
  let Hc : ℕ → Over (Spec (.of k)) := fun d ↦
    (nonempty_representsHilbertFunctorOfRank_of_isCurve k f d).some.1
  let hHc : ∀ d, RepresentsHilbertFunctorOfRank (Over.mk f) (Hc d) d := fun d ↦
    (nonempty_representsHilbertFunctorOfRank_of_isCurve k f d).some.2
  have hirr (d : ℕ) : IrreducibleSpace (Hc d).left := by
    induction d with
    | zero =>
      have := isIso_hom_of_representsHilbertFunctorOfRank_zero (hHc 0)
      exact irreducibleSpace_of_iso (asIso (Hc 0).hom).symm
    | succ d ih =>
      have : IrreducibleSpace (Hc d ⨯ Over.mk f).left :=
        irreducibleSpace_of_iso (Over.prodLeftIsoPullback (Hc d) (Over.mk f)).symm
      exact Function.Surjective.irreducibleSpace (addPoint (hHc d) (hHc (d + 1))).left.continuous
        (surjective_addPoint_left (hHc d) (hHc (d + 1))).surj
  have : IrreducibleSpace H.left :=
    @irreducibleSpace_of_iso _ _ ((Over.forget _).mapIso (hH.isoOver (hHc d))).symm (hirr d)
  obtain ⟨_, _⟩ := smoothOfRelativeDimension_and_isProper_of_isCurve k f d H hH
  have : Smooth H.hom := SmoothOfRelativeDimension.smooth d _
  have : IsIntegral H.left := DCAG.Chow.isIntegral_of_connectedSpace_of_smooth H.hom
  exact ⟨{ }, topologicalKrullDim_eq_of_smoothOfRelativeDimension H.hom d⟩

end DCAG.Hilbert

end
