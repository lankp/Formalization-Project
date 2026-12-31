/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/CurvePicard/SectionDivisor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.PicardScheme.Jacobian.RiemannRochEffective
public import Preliminaries.CommutativeAlgebra.KrullDimension.Module
public import Preliminaries.CommutativeAlgebra.UnitsNormalProper.Hartogs
public import Preliminaries.HomologicalAlgebra.Abelian.GrothendieckGroup
public import SchemeTheory.AlgebraicCurves.GenusCurve.BaseChange
public import SchemeTheory.AlgebraicCurves.GenusCurve.RiemannRoch
public import SchemeTheory.AlgebraicCurves.GenusCurve.SmoothBaseChange
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.PullbackStalk
public import SchemeTheory.ChowHomologyAndChernClasses.OrderOfVanishing
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.CohomologyOfSchemes.TwoAffineCech.FibreDims
public import SchemeTheory.Divisors.IntegralDivisorMultiplicity
public import SchemeTheory.Divisors.InvertibleInternalHom
public import SchemeTheory.Divisors.ReesAlgebra.Proper
public import SchemeTheory.Divisors.Reflexive.HullExtension
public import SchemeTheory.Divisors.Transform.GenericPoints
public import SchemeTheory.Divisors.ZeroSchemeIntegral
public import SchemeTheory.GroupoidSchemes.InvariantSubobject
public import SchemeTheory.GroupoidSchemes.Subgroups.Defs
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Finrank
public import SchemeTheory.PicardSchemesOfCurves.AbelMap.Surjective
public import SchemeTheory.PicardSchemesOfCurves.CurveDegree
public import SchemeTheory.PicardSchemesOfCurves.Degree.EffectiveDivisor
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.ProperCurve
public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.Surjective
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.PicardSchemeCurve.PointedCurveStructureSheaf
public import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.Degree
public import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.DegreeOverField
public import SchemeTheory.PropertiesOfSchemes.TensorStalkGenerators
public import SchemeTheory.PropertiesOfSchemes.UnitStalk
public import SchemeTheory.Schemes.Glueing.ProjectiveLine
public import SchemeTheory.Schemes.IdealSheafComapPullback
public import SchemeTheory.SemistableReduction.Curves.Models.SpecialFiberPrincipal
public import SchemeTheory.Varieties.ClosedPointFinrank
public import SchemeTheory.Varieties.ComponentMultiplicity.Basic
public import SchemeTheory.Varieties.Curve.DegreeFieldExtension
public import SchemeTheory.Varieties.Curve.DivisorDegree
public import SchemeTheory.Varieties.Curve.SmoothRelativeDimension
public import SchemeTheory.Varieties.Geometrically.ProperGlobalSections
public import SchemeTheory.Varieties.Morphisms.Fibres.BertiniFamilyDivisors
public import SchemeTheory.Varieties.SmoothOverField.DenseSeparableClosedPoints

/-!
# The zero scheme of a section on a family of curves

Let $X$ be a smooth proper geometrically irreducible curve of genus $g$ over a field $k$, let $T$ be
a scheme over $k$, and let $\mathcal{L}$ be an invertible module on $X_T = X \times_k T$. The zero
scheme $D$ of a section of $\mathcal{L}$ that is nonzero on every fibre $X_t$ is a relative
effective Cartier divisor on $X_T / T$. If $\chi(X_t, \mathcal{L}_t) = d + 1 - g$ for all $t$, then
$D$ is finite locally free of degree $d$ over $T$.

## Main results

* `DCAG.PicardCurve.isRelativeEffectiveCartierDivisor_zeroScheme`: the zero scheme is a relative
  effective Cartier divisor.
* `DCAG.PicardCurve.isFiniteLocallyFreeOfRank_zeroScheme`: its degree.

## References

* [Stacks Project, Tag 0B9X](https://stacks.math.columbia.edu/tag/0B9X)
* [Stacks Project, Tag 062Y](https://stacks.math.columbia.edu/tag/062Y)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open DCAG.Divisors (IsEffectiveCartierDivisor IsRelativeEffectiveCartierDivisor)
open DCAG.FibreCohomology (fibreCohomology)

universe u

namespace DCAG.PicardCurve

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  {T XT : Scheme.{u}} (a : T ⟶ Spec (.of k)) (gT : XT ⟶ X) (fT : XT ⟶ T)
  (hT : IsPullback gT fT f a)

include hT in
/-- The base change of a curve is surjective onto the base. -/
theorem surjective_of_isPullback [IsCurve k f] : Surjective fT :=
  have : Surjective f :=
    ⟨fun _ ↦ ⟨Classical.arbitrary X, Subsingleton.elim (α := Spec (.of k)) _ _⟩⟩
  MorphismProperty.of_isPullback hT inferInstance

variable [GeometricallyIrreducible f] [Smooth f]

variable (L : XT.Modules) [DCAG.SheafOfModules.IsInvertible XT.sheaf.obj XT.ringCatSheaf.property L]
  (s : Γ(L, ⊤)) (hs : ∀ t : T, pullbackGlobalSections (fT.fiberι t) L s ≠ 0)

include hT hs in
/-- **The zero scheme of a section that is nonzero on every fibre is a relative effective Cartier
divisor.** The fibres are integral, so it is an effective Cartier divisor on each of them. -/
theorem isRelativeEffectiveCartierDivisor_zeroScheme :
    IsRelativeEffectiveCartierDivisor fT (zeroScheme XT L s) :=
  have : GeometricallyIntegral f := geometricallyIntegral_of_smooth f
  have : GeometricallyIntegral fT := MorphismProperty.of_isPullback hT inferInstance
  have : Flat fT := MorphismProperty.of_isPullback hT inferInstance
  have : LocallyOfFinitePresentation fT := MorphismProperty.of_isPullback hT inferInstance
  DCAG.Divisors.isRelativeEffectiveCartierDivisor_of_isLocallyPrincipal_of_fibres fT _
    (isLocallyPrincipal_zeroScheme XT L s) fun t ↦
      isEffectiveCartierDivisor_comap_zeroScheme_of_ne_zero (fT.fiberι t) L s (hs t)

variable [IsCurve k f] [IsProper f]

include hT hs in
/-- Let `s` be a section of `L` that is nonzero on every fibre. If `χ(X_t, L_t) = d + 1 - g` for a
point `t` of `T`, then the fibre over `t` of the zero scheme of `s` has degree `d`, by
Riemann-Roch. -/
private theorem isFiniteLocallyFreeOfRank_comap_fiberι (t : T) (d : ℕ)
    (hχ : (Module.finrank (T.residueField t) (fibreCohomology fT L t 0) : ℤ) -
      Module.finrank (T.residueField t) (fibreCohomology fT L t 1) = d + 1 - genus f) :
    DCAG.Morphisms.IsFiniteLocallyFreeOfRank
      (((zeroScheme XT L s).comap (fT.fiberι t)).subschemeι ≫ fT.fiberToSpecResidueField t) d := by
  let K : Type u := T.residueField t
  let : Algebra k K := residueFieldAlgebra a t
  let p : fT.fiber t ⟶ Spec (.of K) := fT.fiberToSpecResidueField t
  have hp : IsPullback (fT.fiberι t ≫ gT) p f (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    isPullback_fiber f hT t
  have : IsProper p := MorphismProperty.of_isPullback hp inferInstance
  have : IsCurve K p := isCurve_of_isPullback f _ p hp
  have := isIso_globalSections_of_isPullback f _ p hp
  have hdim : topologicalKrullDim (fT.fiber t) ≤ 1 := (IsCurve.topologicalKrullDim_eq_one p).le
  let M := (Scheme.Modules.pullback (fT.fiberι t)).obj L
  have : DCAG.SheafOfModules.IsInvertible (fT.fiber t).presheaf (fT.fiber t).ringCatSheaf.2 M :=
    inferInstanceAs (DCAG.SheafOfModules.IsInvertible (fT.fiber t).sheaf.obj
      (fT.fiber t).ringCatSheaf.property M)
  let D := (zeroScheme XT L s).comap (fT.fiberι t)
  have : IsEffectiveCartierDivisor D := by
    have := isCurve_of_isPullback f _ p hp
    exact isEffectiveCartierDivisor_comap_zeroScheme_of_ne_zero (fT.fiberι t) L s (hs t)
  let : Algebra K Γ(D.subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ (D.subschemeι ≫ p).appTop).hom.toAlgebra
  have hs' := DCAG.Divisors.sectionsOfTop_eval_top M (pullbackGlobalSections (fT.fiberι t) L s)
  have hdeg := invertibleCurveDegree_eq_finrank_globalSections_zeroScheme K p hdim M _
    (hs'.trans_ne (hs t)) D ((congrArg (zeroScheme _ M) hs').trans
      (DCAG.Divisors.zeroScheme_pullback (fT.fiberι t) L s))
  have hRR := finrank_sub_finrank_eq_invertibleCurveDegree_add_genus K p hdim M
  rw [hdeg, genus_baseChange k K _ p f hp] at hRR
  have hd : Module.finrank K Γ(D.subscheme, ⊤) = d := by
    have := hRR.symm.trans hχ
    lia
  exact hd ▸ isFiniteLocallyFreeOfRank_divisorSubscheme K p hdim D

/-- A finite locally free morphism whose fibres all have degree `d` has degree `d`. -/
private theorem isFiniteLocallyFreeOfRank_of_fibres {Y S : Scheme.{u}} (g : Y ⟶ S)
    [DCAG.Morphisms.IsFiniteLocallyFree g] (d : ℕ)
    (h : ∀ s : S, ∃ (Y' : Scheme.{u}) (g' : Y' ⟶ Spec (S.residueField s)) (q : Y' ⟶ Y),
      IsPullback q g' g (S.fromSpecResidueField s) ∧
        DCAG.Morphisms.IsFiniteLocallyFreeOfRank g' d) :
    DCAG.Morphisms.IsFiniteLocallyFreeOfRank g d := by
  obtain ⟨_, _, -⟩ :=
    (DCAG.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation g).1
      inferInstance
  refine (DCAG.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq g d).2 fun s ↦ ?_
  obtain ⟨Y', g', q, hsq, hg'⟩ := h s
  obtain ⟨_, _, -⟩ :=
    (DCAG.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation g').1
      (DCAG.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ d)
  let y : Spec (S.residueField s) := IsLocalRing.closedPoint (S.residueField s)
  have h₂ : g'.finrank y = g.finrank (S.fromSpecResidueField s y) :=
    Scheme.Hom.finrank_of_isPullback _ _ _ _ hsq y
  rw [Scheme.fromSpecResidueField_apply] at h₂
  exact h₂.symm.trans
    ((DCAG.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq g' d).1 hg' y)

include hT hs in
/-- **The degree of the zero scheme of a section that is nonzero on every fibre**: if
`χ(X_t, L_t) = d + 1 - g` for all `t`, then the zero scheme is finite locally free of degree `d`
over `T`. -/
theorem isFiniteLocallyFreeOfRank_zeroScheme (d : ℕ)
    (hχ : ∀ t : T, (Module.finrank (T.residueField t) (fibreCohomology fT L t 0) : ℤ) -
      Module.finrank (T.residueField t) (fibreCohomology fT L t 1) = d + 1 - genus f) :
    DCAG.Morphisms.IsFiniteLocallyFreeOfRank ((zeroScheme XT L s).subschemeι ≫ fT) d := by
  have : IsProper fT := MorphismProperty.of_isPullback hT inferInstance
  have : SmoothOfRelativeDimension 1 f := smoothOfRelativeDimension_one_of_isCurve k f
  have : SmoothOfRelativeDimension 1 fT :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback hT inferInstance
  have : DCAG.Morphisms.IsFiniteLocallyFree ((zeroScheme XT L s).subschemeι ≫ fT) :=
    (isFiniteLocallyFree_iff_isRelativeEffectiveCartierDivisor_of_isProper fT _).2
      (isRelativeEffectiveCartierDivisor_zeroScheme f a gT fT hT L s hs)
  refine isFiniteLocallyFreeOfRank_of_fibres _ d fun t ↦ ?_
  have hsq : IsPullback (fT.fiberι t) (fT.fiberToSpecResidueField t) fT
      (T.fromSpecResidueField t) := IsPullback.of_hasPullback _ _
  obtain ⟨q, hq⟩ := exists_isPullback_subschemeι_baseChange hsq (zeroScheme XT L s)
  exact ⟨_, _, q, hq, isFiniteLocallyFreeOfRank_comap_fiberι f a gT fT hT L s hs t d (hχ t)⟩

end DCAG.PicardCurve
