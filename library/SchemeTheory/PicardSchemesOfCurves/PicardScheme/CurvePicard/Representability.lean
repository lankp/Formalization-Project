/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/CurvePicard/Representability.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.CurvePicard.NormalizedRepresentable
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.CurvePicard.Normalized
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SiteGluing
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.DenseOpenAgreement
public import Mathlib.CategoryTheory.ShrinkYoneda
public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.CategoryTheory.Sites.SheafOfTypes
public import SchemeTheory.Divisors.PicardScheme.CurvePicard.CardinalBound
public import SchemeTheory.PicardSchemesOfCurves.HilbertSchemeCurve
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Normal
public import SchemeTheory.FundamentalGroupsOfSchemes.Descent.EtaleLocal.Normal
public import SchemeTheory.AlgebraicCurves.PrescribedLowCohomologyBaseChange

/-!
# Representability of the Picard functor of a pointed curve, from the translation property

Let `X` be a geometrically irreducible smooth projective curve over a field `k` with a rational
point. The normalized subfunctor of `Pic_{X/k}` is an open of the Hilbert scheme `Hilb^g_{X/k}`
([Stacks, Tag 0B9X], `DCAG.PicardFunctor.normalizedRepresentableBy`), the Picard group of `X`
is bounded below the cutoff of the site, and so the gluing step of [Stacks, Tag 0B9Q]
(`DCAG.PicardFunctor.isRepresentable_picardFunctor_of_normalized`) represents `Pic_{X/k}` as
soon as every point is translated into the normalized subfunctor by a rational point near every
point of its base — the family form of [Stacks, Tag 0B9Y].

## Main results

* `DCAG.PicardFunctor.contains_hilbertScheme`: the Hilbert scheme lies in the site.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Cardinal
open DCAG.PicardCurve

universe u

namespace DCAG.PicardFunctor

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk)
  [IsCurve k (B.inclusion.map f)] [GeometricallyIrreducible (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)] [IsProper (B.inclusion.map f)]
  [IsProjectiveVariety k (B.inclusion.map f)]

include hk in
/-- **A scheme of finite type over `k` lies in the site.** -/
theorem contains_of_isProper {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) [IsProper g] :
    B.Contains Y :=
  lt_of_le_of_lt (Scheme.size_le_of_locallyOfFiniteType_of_quasiCompact g) hk

omit [GeometricallyIrreducible (B.inclusion.map f)]
  [IsProjectiveVariety k (B.inclusion.map f)] in
/-- **The degree-`g` Hilbert scheme of the curve, as an object of the site, with its universal
property** ([Stacks, Tag 0B9I]). -/
theorem exists_hilbertScheme : ∃ (H : BigFppfOver B (Spec (.of k)) hk),
    Nonempty (DCAG.Hilbert.RepresentsHilbertFunctorOfRank (Over.mk (B.inclusion.map f))
      (Over.mk (B.inclusion.map H.hom)) (genus (B.inclusion.map f))) := by
  obtain ⟨⟨H₀, hH₀⟩⟩ := DCAG.Hilbert.nonempty_representsHilbertFunctorOfRank_of_isCurve k
    (B.inclusion.map f) (genus (B.inclusion.map f))
  have : IsProper H₀.hom := (DCAG.Hilbert.smoothOfRelativeDimension_and_isProper_of_isCurve k
    (B.inclusion.map f) _ H₀ hH₀).2
  exact ⟨Over.mk (ObjectProperty.homMk (X := B.obj (contains_of_isProper B hk H₀.hom))
    (Y := B.obj hk) H₀.hom), ⟨hH₀⟩⟩

variable (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 _)

/-- The open of a test scheme over which a point of the Picard functor of the curve is
normalized. -/
def curveNormalizedLocus (T : BigFppfOver B (Spec (.of k)) hk)
    (ξ : (picardFunctor B hX hk f).obj (op T)) : T.left.obj.Opens :=
  haveI := isSeparated_of_isCurve B hX hk f
  haveI := isNoetherian_of_isCurve B hX hk f
  normalizedLocus B hX hk f σ hσ (isIso_c_of_isCurve B hX hk f σ hσ)
    (topologicalKrullDim_le_one_of_isCurve B hX hk f) T ξ

/-- **The conclusion of [Stacks, Tag 0B9Y]** for the curve `X`: every invertible module on a base
change `X_K` to a field extension is twisted, by an invertible module on `X`, to one with
`dim H⁰ = 1` and `H¹ = 0`. -/
def TwistToNormalized : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] {X' : Scheme.{u}} (f' : X' ⟶ Spec (.of K))
    (p : X' ⟶ X), IsPullback p f' (B.inclusion.map f)
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) →
    ∀ (L : X'.Modules), DCAG.Ample.IsInvertibleModule X' L →
      ∃ L₀ : X.Modules, DCAG.Ample.IsInvertibleModule X L₀ ∧
        Module.finrank K (cohomologyOverField K f' (baseChangeTwist p L L₀) 0) = 1 ∧
        Module.finrank K (cohomologyOverField K f' (baseChangeTwist p L L₀) 1) = 0

omit [IsCurve k (B.inclusion.map f)] [GeometricallyIrreducible (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)] [IsProper (B.inclusion.map f)]
  [IsProjectiveVariety k (B.inclusion.map f)] in
/-- Translation by the class of a point `x₀` of `Pic(X_k)` sends the class of `x ∈ Pic(X_T)` to
the class of the sum of `x` and the pullback of `x₀`. -/
theorem translate_toPicardFunctorHom (T : BigFppfOver B (Spec (.of k)) hk)
    (x₀ : picardAt B hX hk f (baseObj B hk)) (x : picardAt B hX hk f T) :
    (translate B hX hk f (toPicardFunctorHom B hX hk f (baseObj B hk) x₀)).hom.app (op T)
      (toPicardFunctorHom B hX hk f T x) =
      toPicardFunctorHom B hX hk f T (picardMap B hX hk f (toBaseObj B hk T) x₀ + x) := by
  rw [translate_hom_app, map_add]
  congr 1
  exact (toPicardFunctor_app_naturality B hX hk f (toBaseObj B hk T) x₀).symm

omit [IsCurve k (B.inclusion.map f)] [GeometricallyIrreducible (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)] [IsProper (B.inclusion.map f)]
  [IsProjectiveVariety k (B.inclusion.map f)] in
/-- The restriction to the fibre of `X_T` at `t` of the pullback to `T` of the class of `L₀`
on `X_k` is the class of the pullback of `L₀` to that fibre. -/
theorem schemePullbackClass_fiberι_picardMap (T : BigFppfOver B (Spec (.of k)) hk)
    (t : (BigFppfOver.toScheme B _ hk).obj T) (L₀ : X.Modules)
    (hL₀q : DCAG.Ample.IsInvertibleModule _ ((Scheme.Modules.pullback
      (pullback.fst (B.inclusion.map f) (B.inclusion.map (baseObj B hk).hom))).obj L₀))
    (hpL₀ : DCAG.SheafOfModules.IsInvertible ((baseChangeProj B hX hk f T).fiber t).presheaf
      (DCAG.RingedSpace.structureIsSheaf ((baseChangeProj B hX hk f T).fiber t).toRingedSpace)
      ((Scheme.Modules.pullback ((baseChangeProj B hX hk f T).fiberι t ≫
        pullback.fst (B.inclusion.map f) (B.inclusion.map T.hom))).obj L₀)) :
    DCAG.Picard.schemePullbackClass ((baseChangeProj B hX hk f T).fiberι t)
      (picardMap B hX hk f (toBaseObj B hk T)
        (DCAG.SheafOfModules.picardClass _ _ ((Scheme.Modules.pullback
          (pullback.fst (B.inclusion.map f) (B.inclusion.map (baseObj B hk).hom))).obj L₀) hL₀q)) =
      DCAG.SheafOfModules.picardClass _ _ ((Scheme.Modules.pullback
        ((baseChangeProj B hX hk f T).fiberι t ≫
          pullback.fst (B.inclusion.map f) (B.inclusion.map T.hom))).obj L₀) hpL₀ := by
  set fT := baseChangeProj B hX hk f T
  set p := fT.fiberι t ≫ pullback.fst (B.inclusion.map f) (B.inclusion.map T.hom)
  set q := pullback.fst (B.inclusion.map f) (B.inclusion.map (baseObj B hk).hom)
  have hpq : (fT.fiberι t ≫ baseChangeMap B hX hk f (toBaseObj B hk T)) ≫ q = p := by
    rw [Category.assoc]
    congr 1
    simp [q, baseChangeMap]
  change DCAG.Picard.schemePullbackClass _ (DCAG.Picard.schemePullbackClass _ _) = _
  rw [DCAG.Picard.schemePullbackClass_comp]
  refine (DCAG.Picard.pullbackClass_classOf _ _ hL₀q).trans ?_
  refine (DCAG.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).2 ⟨?_⟩
  set g := fT.fiberι t ≫ baseChangeMap B hX hk f (toBaseObj B hk T)
  let e₁ : (DCAG.RingedSpace.pullbackFunctor g.toLRSHom.toShHom).obj
      ((Scheme.Modules.pullback q).obj L₀) ≅
      (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback q).obj L₀) :=
    ((DCAG.ProjectiveBundleQuotients.pullbackIso g).app _).symm
  let e₂ : (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback q).obj L₀) ≅
      (Scheme.Modules.pullback p).obj L₀ :=
    (Scheme.Modules.pullbackComp g q).app L₀ ≪≫ (Scheme.Modules.pullbackCongr hpq).app L₀
  exact e₁ ≪≫ e₂

omit [GeometricallyIrreducible (B.inclusion.map f)] [IsProper (B.inclusion.map f)] in
include σ hσ in
/-- The fibre ranks at `t` of the class of `y ∈ Pic(X_T)` are the cohomology dimensions of any
invertible module representing its restriction to the fibre at `t`. -/
theorem fibreRank_eq_finrank_of_schemePullbackClass_eq (T : BigFppfOver B (Spec (.of k)) hk)
    (t : (BigFppfOver.toScheme B _ hk).obj T) {y : picardAt B hX hk f T}
    {M : ((baseChangeProj B hX hk f T).fiber t).Modules}
    (hM : DCAG.SheafOfModules.IsInvertible ((baseChangeProj B hX hk f T).fiber t).presheaf
      (DCAG.RingedSpace.structureIsSheaf ((baseChangeProj B hX hk f T).fiber t).toRingedSpace) M)
    (h : DCAG.Picard.schemePullbackClass ((baseChangeProj B hX hk f T).fiberι t) y =
      DCAG.SheafOfModules.picardClass _ _ M hM) (n : ℕ) :
    fibreRank B hX hk f σ hσ (isIso_c_of_isCurve B hX hk f σ hσ) T
      (toPicardFunctorHom B hX hk f T y) t n =
      Module.finrank ((B.inclusion.obj T.left).residueField t)
        (cohomologyOverField ((B.inclusion.obj T.left).residueField t)
          ((baseChangeProj B hX hk f T).fiberToSpecResidueField t) M n) := by
  rw [fibreRank_eq, classFibreRank_eq_fibre]
  have h' : DCAG.Picard.schemePullbackClass
      (DCAG.FibreCohomology.fibreAtMap (baseChangeProj B hX hk f T) t) y =
      DCAG.SheafOfModules.picardClass _ _ M hM := h
  rw [h']
  exact LinearEquiv.finrank_eq (DCAG.FibreCohomology.cohomologyOverFieldMapIso _ _
    (nonempty_rep_picardClass_iso _ _).some n).toLinearEquiv

omit [GeometricallyIrreducible (B.inclusion.map f)] in
include σ hσ in
/-- **[Stacks, Tag 0B9Y] gives the translation property of the proof of [Stacks, Tag 0B9Z]**:
near every point of its base, every point of `Pic_{X/k}` is translated into the normalized
subfunctor by a `k`-rational point. -/
theorem exists_translate_mem_curveNormalizedLocus (htw : TwistToNormalized B hX hk f)
    (T : BigFppfOver B (Spec (.of k)) hk) (ξ : (picardFunctor B hX hk f).obj (op T))
    (t : (BigFppfOver.toScheme B _ hk).obj T) :
    ∃ g, t ∈ curveNormalizedLocus B hX hk f σ hσ T ((translate B hX hk f g).hom.app (op T) ξ) := by
  have := isSeparated_of_isCurve B hX hk f
  have := isNoetherian_of_isCurve B hX hk f
  obtain ⟨x, rfl⟩ := surjective_toPicardFunctorHom B hX hk f σ hσ
    (isIso_c_of_isCurve B hX hk f σ hσ) T ξ
  set fT := baseChangeProj B hX hk f T
  let := residueAlgebra (B.inclusion.map T.hom) t
  have hZ := isPullback_fiber (B.inclusion.map f) (B.inclusion.map T.hom)
    (pullback.fst (B.inclusion.map f) (B.inclusion.map T.hom)) fT
    (IsPullback.of_hasPullback _ _) t
  set p := fT.fiberι t ≫ pullback.fst (B.inclusion.map f) (B.inclusion.map T.hom)
  set L := rep (DCAG.Picard.schemePullbackClass (fT.fiberι t) x)
  obtain ⟨L₀, hL₀, h0, h1⟩ := htw ((B.inclusion.obj T.left).residueField t)
    (fT.fiberToSpecResidueField t) p hZ L inferInstance
  set q := pullback.fst (B.inclusion.map f) (B.inclusion.map (baseObj B hk).hom)
  have hL₀q : DCAG.Ample.IsInvertibleModule _ ((Scheme.Modules.pullback q).obj L₀) :=
    DCAG.InvertiblePullback.isInvertibleModule_pullback q L₀
  set x₀ : picardAt B hX hk f (baseObj B hk) :=
    DCAG.SheafOfModules.picardClass _ _ ((Scheme.Modules.pullback q).obj L₀) hL₀q
  refine ⟨toPicardFunctorHom B hX hk f (baseObj B hk) x₀, ?_⟩
  have hpL₀ : DCAG.SheafOfModules.IsInvertible (fT.fiber t).presheaf
      (DCAG.RingedSpace.structureIsSheaf (fT.fiber t).toRingedSpace)
      ((Scheme.Modules.pullback p).obj L₀) :=
    (DCAG.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible _ _ _).mpr
      (DCAG.InvertiblePullback.isInvertibleModule_pullback p L₀)
  have hLinv : DCAG.SheafOfModules.IsInvertible (fT.fiber t).presheaf
      (DCAG.RingedSpace.structureIsSheaf (fT.fiber t).toRingedSpace) L :=
    (DCAG.Picard.picardRepresentative _ _).property
  have hTw : DCAG.SheafOfModules.IsInvertible (fT.fiber t).presheaf
      (DCAG.RingedSpace.structureIsSheaf (fT.fiber t).toRingedSpace) (baseChangeTwist p L L₀) :=
    @DCAG.SheafOfModules.isInvertible_tensorSheaf _ _ _ (fT.fiber t).presheaf
      (DCAG.RingedSpace.structureIsSheaf (fT.fiber t).toRingedSpace) _ _ _ _ hLinv hpL₀
  have hcls : DCAG.Picard.schemePullbackClass (fT.fiberι t)
      (picardMap B hX hk f (toBaseObj B hk T) x₀ + x) =
      DCAG.SheafOfModules.picardClass _ _ (baseChangeTwist p L L₀) hTw := by
    rw [DCAG.Picard.schemePullbackClass_add, add_comm]
    have hB : DCAG.Picard.schemePullbackClass (fT.fiberι t) x =
        DCAG.SheafOfModules.picardClass _ _ L hLinv :=
      (DCAG.Picard.classOf_picardRepresentative _ _).symm
    rw [schemePullbackClass_fiberι_picardMap B hX hk f T t L₀ hL₀q hpL₀, hB]
    exact DCAG.SheafOfModules.picardClass_tensorSheaf _ _ L _ hLinv hpL₀ hTw
  have hfib := fibreRank_eq_finrank_of_schemePullbackClass_eq B hX hk f σ hσ T t hTw hcls
  change fibreRank B hX hk f σ hσ (isIso_c_of_isCurve B hX hk f σ hσ) T _ t 1 = 0 ∧
    fibreRank B hX hk f σ hσ (isIso_c_of_isCurve B hX hk f σ hσ) T _ t 0 = 1
  rw [translate_toPicardFunctorHom, hfib, hfib]
  exact ⟨h1, h0⟩

end DCAG.PicardFunctor
