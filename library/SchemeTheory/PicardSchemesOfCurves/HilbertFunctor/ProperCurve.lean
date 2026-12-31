/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertSchemeCurve.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, texts, proofs;
the steps of the inductions are theorems of their own.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
public import SchemeTheory.LimitsOfSchemes.SeparatedStage
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Basic
public import SchemeTheory.PicardSchemesOfCurves.HilbertFibreAffineOpen.Basic
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.Representable
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.Separated
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.Smooth
public import SchemeTheory.RelativeCycles.SmoothSupportClopen
public import SchemeTheory.Varieties.AmpleFromAffineNonvanishing.Basic
public import SchemeTheory.Varieties.Curve.Defs
public import SchemeTheory.Varieties.Curve.SmoothRelativeDimension
public import SchemeTheory.Varieties.HQuasiProjectiveDimensionOne.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Hilbert schemes of points on a proper curve

Let $X$ be a proper curve over a field $k$. The Hilbert functors $\mathrm{Hilb}^d_{X/k}$ are
representable. If $X$ is smooth, then the schemes that represent them are smooth of relative
dimension $d$ and proper over $k$. If $X$ is also geometrically irreducible, then they are varieties
of dimension $d$.

## Main results

* `AlgebraicGeometry.hasAffineFinitePointsInFibres_of_isCurve`: finitely many points of a proper
  curve lie in an affine open.
* `DCAG.Hilbert.nonempty_representsHilbertFunctorOfRank_of_isCurve`: representability.
* `DCAG.Hilbert.smoothOfRelativeDimension_and_isProper_of_isCurve`: smoothness and properness.
* `DCAG.Hilbert.isVariety_and_topologicalKrullDim_of_isCurve`: the case of a geometrically
  irreducible curve.

## References

* [Stacks Project, Tag 0B9I](https://stacks.math.columbia.edu/tag/0B9I)
* [Stacks Project, Tag 09ND](https://stacks.math.columbia.edu/tag/09ND)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- **Finitely many points of a proper curve over a field lie in an affine open.** -/
theorem hasAffineFinitePointsInFibres_of_isCurve [IsProper f] [IsCurve k f] :
    HasAffineFinitePointsInFibres f := by
  have : IsNoetherian X :=
    AlgebraicGeometry.isNoetherian_of_locallyOfFiniteType f
  have : X.IsSeparated :=
    AlgebraicGeometry.Scheme.IsSeparated.of_isSeparated f
  obtain ⟨A, hA, hample⟩ :=
    AlgebraicGeometry.Scheme.Modules.exists_isAmple_of_topologicalKrullDim_one X
      (IsCurve.topologicalKrullDim_eq_one (k := k) (f := f))
  have : DCAG.Ample.IsInvertibleModule X A := hA
  exact DCAG.HilbertFibreAffineOpen.hasAffineFinitePointsInFibres_of_modulesIsAmple f A hample

end AlgebraicGeometry

namespace DCAG.Hilbert

/-- **The Hilbert functors of a proper curve over a field are representable** [Stacks, Tag 0B9I]. -/
theorem nonempty_representsHilbertFunctorOfRank_of_isCurve (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] [IsCurve k f] (d : ℕ) :
    Nonempty (Σ H : Over (Spec (.of k)), RepresentsHilbertFunctorOfRank (Over.mk f) H d) :=
  have : IsSeparated (Over.mk f).hom := inferInstanceAs (IsSeparated f)
  exists_representsHilbertFunctorOfRank_of_affineFibres (Over.mk f) d fun s x hx ↦ by
    obtain ⟨U, hU, hsub⟩ := hasAffineFinitePointsInFibres_of_isCurve k f s (Set.range x)
      (Set.finite_range x) (Set.range_subset_iff.2 hx)
    exact ⟨U, hU, fun i ↦ hsub ⟨i, rfl⟩⟩

section Step

variable {S : Scheme.{u}} {X H H' : Over S} {d : ℕ}

/-- If `X` and `H` are proper over `S`, then `H ×_S X` is proper over `S`. -/
@[ega "II 5.4.2" "(iv), special case"]
theorem isProper_prod_hom (H X : Over S) [IsProper X.hom] [IsProper H.hom] :
    IsProper (H ⨯ X).hom := by
  have : IsProper ((Over.prodLeftIsoPullback H X).hom ≫ pullback.fst H.hom X.hom ≫ H.hom) :=
    inferInstance
  rwa [Over.prodLeftIsoPullback_hom_fst_assoc, Over.w] at this

variable [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]

/-- The morphism `(D, x) ↦ D + Γ_x` is surjective. -/
theorem surjective_addPoint_left (hH : RepresentsHilbertFunctorOfRank X H d)
    (hH' : RepresentsHilbertFunctorOfRank X H' (d + 1)) : Surjective (addPoint hH hH').left :=
  have := (isPointAddition_addPoint hH hH').isFiniteLocallyFreeOfRank_left
  DCAG.Morphisms.surjective_of_isFiniteLocallyFreeOfRank _ (d + 1) d.succ_ne_zero

omit [IsSeparated X.hom] in
/-- If `X` is proper and `Hilb^d_{X/S}` is represented by a proper scheme over `S`, then a scheme
locally of finite type over `S` that represents `Hilb^{d+1}_{X/S}` is proper over `S`. -/
theorem isProper_hom_succ [IsProper X.hom] [IsProper H.hom] [LocallyOfFiniteType H'.hom]
    (hH : RepresentsHilbertFunctorOfRank X H d)
    (hH' : RepresentsHilbertFunctorOfRank X H' (d + 1)) : IsProper H'.hom := by
  have := isProper_prod_hom H X
  have := isSeparated_of_representsHilbertFunctorOfRank hH'
  have := surjective_addPoint_left hH hH'
  have : UniversallyClosed ((addPoint hH hH').left ≫ H'.hom) := by
    rw [Over.w]
    infer_instance
  have : UniversallyClosed H'.hom := .of_comp_surjective (addPoint hH hH').left _
  exact ⟨⟩

end Step

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- **The Hilbert scheme `Hilb^d_{X/k}` of a smooth proper curve `X` over a field `k` is smooth of
relative dimension `d` and proper** over `k` [Stacks, Tag 0B9I]. -/
@[stacks 0B9I "(1), the Hilbert schemes are smooth of relative dimension `d` and proper"]
theorem smoothOfRelativeDimension_and_isProper_of_isCurve [IsProper f] [IsCurve k f] [Smooth f]
    (d : ℕ) (H : Over (Spec (.of k))) (hH : RepresentsHilbertFunctorOfRank (Over.mk f) H d) :
    SmoothOfRelativeDimension d H.hom ∧ IsProper H.hom := by
  have : SmoothOfRelativeDimension 1 (Over.mk f).hom :=
    smoothOfRelativeDimension_one_of_isCurve k f
  have : IsProper (Over.mk f).hom := inferInstanceAs (IsProper f)
  choose Hc hHc using fun d ↦
    nonempty_sigma.1 (nonempty_representsHilbertFunctorOfRank_of_isCurve k f d)
  have hsm := smoothOfRelativeDimension_of_represents Hc fun d ↦ (hHc d).some
  have hpr (d : ℕ) : IsProper (Hc d).hom := by
    induction d with
    | zero =>
      have := isIso_hom_of_representsHilbertFunctorOfRank_zero (hHc 0).some
      infer_instance
    | succ d _ =>
      have := hsm (d + 1)
      have : Smooth (Hc (d + 1)).hom := SmoothOfRelativeDimension.smooth (d + 1) _
      exact isProper_hom_succ (hHc d).some (hHc (d + 1)).some
  have := hsm d
  have := hpr d
  let e := hH.isoOver (hHc d).some
  have h0 : SmoothOfRelativeDimension (0 + d) (e.hom.left ≫ (Hc d).hom) := inferInstance
  have h1 : IsProper (e.hom.left ≫ (Hc d).hom) := inferInstance
  rw [Over.w] at h0 h1
  exact ⟨zero_add d ▸ h0, h1⟩

/-- A scheme isomorphic to an irreducible scheme is irreducible. -/
theorem irreducibleSpace_of_iso {Y Y' : Scheme.{u}} (e : Y ≅ Y') [IrreducibleSpace Y] :
    IrreducibleSpace Y' :=
  e.hom.surjective.irreducibleSpace e.hom.continuous

/-- The Hilbert schemes of a geometrically irreducible smooth proper curve over a field are
irreducible. -/
theorem irreducibleSpace_of_isCurve [IsProper f] [IsCurve k f] [Smooth f]
    [GeometricallyIrreducible f] (d : ℕ) (H : Over (Spec (.of k)))
    (hH : RepresentsHilbertFunctorOfRank (Over.mk f) H d) : IrreducibleSpace H.left := by
  have : SmoothOfRelativeDimension 1 (Over.mk f).hom :=
    smoothOfRelativeDimension_one_of_isCurve k f
  have : IsSeparated (Over.mk f).hom := inferInstanceAs (IsSeparated f)
  have : GeometricallyIrreducible (Over.mk f).hom := inferInstanceAs (GeometricallyIrreducible f)
  have : Smooth (Over.mk f).hom := inferInstanceAs (Smooth f)
  induction d generalizing H with
  | zero =>
    have := isIso_hom_of_representsHilbertFunctorOfRank_zero hH
    exact irreducibleSpace_of_iso (asIso H.hom).symm
  | succ d ih =>
    obtain ⟨⟨H₀, hH₀⟩⟩ := nonempty_representsHilbertFunctorOfRank_of_isCurve k f d
    have := ih H₀ hH₀
    have : IrreducibleSpace (H₀ ⨯ Over.mk f).left :=
      irreducibleSpace_of_iso (Over.prodLeftIsoPullback H₀ (Over.mk f)).symm
    exact (surjective_addPoint_left hH₀ hH).surj.irreducibleSpace
      (addPoint hH₀ hH).left.continuous

/-- **The Hilbert scheme `Hilb^d_{X/k}` of a geometrically irreducible smooth proper curve `X` over
a field `k` is a variety of dimension `d`** [Stacks, Tag 0B9I]. -/
@[stacks 0B9I "(1), the Hilbert schemes are varieties of dimension `d`"]
theorem isVariety_and_topologicalKrullDim_of_isCurve [IsProper f] [IsCurve k f] [Smooth f]
    [GeometricallyIrreducible f] (d : ℕ) (H : Over (Spec (.of k)))
    (hH : RepresentsHilbertFunctorOfRank (Over.mk f) H d) :
    IsVariety k H.hom ∧ topologicalKrullDim H.left = d := by
  have := irreducibleSpace_of_isCurve k f d H hH
  obtain ⟨_, _⟩ := smoothOfRelativeDimension_and_isProper_of_isCurve k f d H hH
  have : Smooth H.hom := SmoothOfRelativeDimension.smooth d _
  have : IsIntegral H.left := DCAG.Chow.isIntegral_of_connectedSpace_of_smooth H.hom
  exact ⟨{ }, topologicalKrullDim_eq_of_smoothOfRelativeDimension H.hom d⟩

end DCAG.Hilbert

end
