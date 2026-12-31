/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/CurvePicard/DegreeComponents.lean
StacksFrontier/AlgebraicGeometry/PicardScheme/CurvePicard/DegreeComponentProper.lean
StacksFrontier/AlgebraicGeometry/PicardScheme/CurvePicard/NormalizedRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; part of a file; names, texts,
proofs.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.FibreDegree
public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.OpenSubfunctor
public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.Translate
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.PicardSchemeCurve.PointedCurveStructureSheaf
public import SchemeTheory.Varieties.Curve.Defs
public import SchemeTheory.Varieties.Defs.Projective
import SchemeTheory.Varieties.TwoAffineCech.CurveCover

/-!
# The degree components of the Picard scheme of a curve

Let $X$ be a smooth projective curve over a field $k$ with a rational point, and suppose that the
Picard functor is represented by a scheme $\operatorname{Pic}_{X/k}$. The degree of the universal
element on the fibres is a locally constant function on $\operatorname{Pic}_{X/k}$. The open and
closed subscheme $\operatorname{Pic}^d_{X/k}$ on which it takes the value $d$ represents the
elements of the Picard functor of degree $d$.

## Main definitions

* `DCAG.PicardFunctor.universalPoint`: the universal element of the Picard functor.
* `DCAG.PicardFunctor.curveDegreeSubfunctor`: the elements of degree $d$.
* `DCAG.PicardFunctor.picardSchemeDegreeComponent`: the scheme $\operatorname{Pic}^d_{X/k}$.
* `DCAG.PicardFunctor.degreeComponentRepresentableBy`: it represents the elements of degree $d$.

## References

* [Stacks Project, Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0)
* [Stacks Project, Tag 0B9U](https://stacks.math.columbia.edu/tag/0B9U)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace DCAG.PicardFunctor

section Universal

variable (B : BigFppfSite.{u}) {X S : Scheme.{u}} (hX : B.Contains X) (hS : B.Contains S)
  (f : B.obj hX ⟶ B.obj hS)
  [(picardFunctor B hX hS f).IsRepresentable]

/-- The universal element of the Picard functor, over the Picard scheme. It is an abbreviation, so
that the results on `picardHomEquiv` apply. -/
abbrev universalPoint : (picardFunctor B hX hS f).obj (op (picardSchemeOver B hX hS f)) :=
  picardHomEquiv B hX hS f (𝟙 _)

/-- The element of the Picard functor given by a morphism `φ` to the Picard scheme is the pullback
of the universal element along `φ`. -/
theorem picardHomEquiv_eq_map {T : BigFppfOver B S hS} (φ : T ⟶ picardSchemeOver B hX hS f) :
    picardHomEquiv B hX hS f φ =
      (picardFunctor B hX hS f).map φ.op (universalPoint B hX hS f) := by
  rw [← (picardFunctor B hX hS f).representableBy.homEquiv_comp φ (𝟙 _), Category.comp_id]

end Universal

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk)

/-! ### Curves over a field -/

section Curve

include f

/-- A projective variety over `k` is a separated scheme. -/
theorem isSeparated_of_isProjectiveVariety [IsProjectiveVariety k (B.inclusion.map f)] :
    X.IsSeparated :=
  have : IsSeparated (B.inclusion.map f) := IsVariety.toIsSeparated (k := k)
  have : IsSeparated (terminal.from (B.inclusion.obj (B.obj hk))) :=
    inferInstanceAs (IsSeparated (terminal.from (Spec (.of k))))
  ⟨terminal.comp_from (B.inclusion.map f) ▸ inferInstance⟩

/-- A projective variety over `k` is a Noetherian scheme. -/
theorem isNoetherian_of_isProjectiveVariety [IsProjectiveVariety k (B.inclusion.map f)] :
    IsNoetherian X :=
  isNoetherian_of_locallyOfFiniteType (Y := Spec (.of k)) (B.inclusion.map f)

/-- A curve over `k` has dimension at most one. -/
theorem topologicalKrullDim_le_one_of_isCurve [IsCurve k (B.inclusion.map f)] :
    topologicalKrullDim X ≤ 1 :=
  (IsCurve.topologicalKrullDim_eq_one (k := k) (f := B.inclusion.map f)).le

/-- A projective curve over `k` is covered by two affine opens. -/
theorem exists_cover [IsCurve k (B.inclusion.map f)] [IsProjectiveVariety k (B.inclusion.map f)] :
    ∃ U : DCAG.TwoAffineCech.Cover.{u} → X.Opens,
      (⊤ : X.Opens) = ⨆ i, U i ∧ ∀ i, IsAffineOpen (U i) :=
  have := isSeparated_of_isProjectiveVariety B hX hk f
  have := isNoetherian_of_isProjectiveVariety B hX hk f
  DCAG.TwoAffineCech.exists_cover_isAffineOpen X (topologicalKrullDim_le_one_of_isCurve B hX hk f)

end Curve

variable (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 (Spec (.of k)))
  [IsCurve k (B.inclusion.map f)] [IsProjectiveVariety k (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)]

include σ hσ in
/-- For a smooth projective curve with a rational point `𝒪_T ≅ f_{T,*} 𝒪_{X_T}` for every test
scheme `T`. -/
@[stacks 0B9U "for the test schemes of the site"]
theorem isIso_baseChangeProj_c_of_isCurve (T : BigFppfOver B (Spec (.of k)) hk) :
    IsIso (baseChangeProj B hX hk f T).toLRSHom.toHom.c :=
  isIso_c_baseChange_of_isCurve_of_section (B.inclusion.map f) σ hσ (B.inclusion.map T.hom)

/-! ### The degree components -/

/-- The degree on the fibres of an element of the Picard functor of a smooth projective curve with a
rational point. It is an abbreviation, so that the results on `fibreDegree` apply. -/
abbrev curveFibreDegree (T : BigFppfOver B (Spec (.of k)) hk)
    (ξ : (picardFunctor B hX hk f).obj (op T))
    (t : (BigFppfOver.toScheme B (Spec (.of k)) hk).obj T) : ℤ :=
  fibreDegree B hX hk f σ hσ (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ) T ξ t

/-- The subfunctor of the elements of degree `d` of the Picard functor of a smooth projective curve
with a rational point. It is an abbreviation, so that the results on `degreeSubfunctor` apply. -/
abbrev curveDegreeSubfunctor (d : ℤ) : Subfunctor (picardFunctor B hX hk f) :=
  degreeSubfunctor B hX hk f σ hσ (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ) d

variable [(picardFunctor B hX hk f).IsRepresentable]

/-- **The degree of the universal element is a locally constant function on the Picard scheme.** -/
theorem isLocallyConstant_curveFibreDegree_universalPoint :
    IsLocallyConstant (curveFibreDegree B hX hk f σ hσ _ (universalPoint B hX hk f)) :=
  have ⟨U, hU, hUaff⟩ := exists_cover B hX hk f
  isLocallyConstant_fibreDegree B hX hk f σ hσ _ U hU hUaff _ _

/-- The open subset of the Picard scheme on which the universal element has degree `d`. -/
def picardDegreeLocus (d : ℤ) : (picardScheme B hX hk f).Opens :=
  ⟨{p | curveFibreDegree B hX hk f σ hσ _ (universalPoint B hX hk f) p = d},
    (isLocallyConstant_curveFibreDegree_universalPoint B hX hk f σ hσ).isOpen_fiber d⟩

/-- The image of a morphism `φ` to the Picard scheme lies in the locus of degree `d` if and only if
the element of the Picard functor given by `φ` has degree `d`. -/
theorem picardHomEquiv_mem_curveDegreeSubfunctor_iff {T : BigFppfOver B (Spec (.of k)) hk}
    (φ : T ⟶ picardSchemeOver B hX hk f) (d : ℤ) :
    picardHomEquiv B hX hk f φ ∈ (curveDegreeSubfunctor B hX hk f σ hσ d).obj (op T) ↔
      Set.range ⇑((BigFppfOver.toScheme B (Spec (.of k)) hk).map φ) ⊆
        (picardDegreeLocus B hX hk f σ hσ d : Set (picardScheme B hX hk f)) := by
  rw [picardHomEquiv_eq_map, Set.range_subset_iff]
  exact forall_congr' fun t ↦ by rw [fibreDegree_map]; rfl

/-- **The degree-`d` component `Pic^d_{X/k}` of the Picard scheme** of a smooth projective curve
with a rational point, as an object of the site over `k`. -/
@[stacks 0BA0 "the scheme Pic^d"]
def picardSchemeDegreeComponent (d : ℤ) : BigFppfOver B (Spec (.of k)) hk :=
  BigFppfOver.openSubObj B _ hk (picardSchemeOver B hX hk f) (picardDegreeLocus B hX hk f σ hσ d)

/-- The inclusion of `Pic^d_{X/k}` into the Picard scheme. -/
def picardSchemeDegreeComponentι (d : ℤ) :
    picardSchemeDegreeComponent B hX hk f σ hσ d ⟶ picardSchemeOver B hX hk f :=
  BigFppfOver.openSubHom B _ hk (picardSchemeOver B hX hk f) (picardDegreeLocus B hX hk f σ hσ d)

instance instIsOpenImmersionPicardSchemeDegreeComponentι (d : ℤ) :
    IsOpenImmersion (B.inclusion.map (picardSchemeDegreeComponentι B hX hk f σ hσ d).left) :=
  inferInstanceAs (IsOpenImmersion (picardDegreeLocus B hX hk f σ hσ d).ι)

/-- **`Pic^d_{X/k}` represents the elements of degree `d` of the Picard functor.** -/
@[stacks 0BA0 "the functor of Pic^d"]
def degreeComponentRepresentableBy (d : ℤ) :
    (curveDegreeSubfunctor B hX hk f σ hσ d).toFunctor.RepresentableBy
      (picardSchemeDegreeComponent B hX hk f σ hσ d) :=
  BigFppfOver.openSubfunctorRepresentableBy B _ hk (picardFunctor B hX hk f).representableBy _
    fun φ ↦ picardHomEquiv_mem_curveDegreeSubfunctor_iff B hX hk f σ hσ φ d

/-- **A morphism to the Picard scheme factors through `Pic^d_{X/k}` if and only if the element of
the Picard functor given by it has degree `d` on every fibre.** -/
theorem exists_comp_picardSchemeDegreeComponentι_iff {T : BigFppfOver B (Spec (.of k)) hk}
    (φ : T ⟶ picardSchemeOver B hX hk f) (d : ℤ) :
    (∃ ψ : T ⟶ picardSchemeDegreeComponent B hX hk f σ hσ d,
        ψ ≫ picardSchemeDegreeComponentι B hX hk f σ hσ d = φ) ↔
      ∀ t, curveFibreDegree B hX hk f σ hσ T (picardHomEquiv B hX hk f φ) t = d :=
  (BigFppfOver.exists_comp_openSubHom_eq_iff B _ hk _ _ φ).trans
    (picardHomEquiv_mem_curveDegreeSubfunctor_iff B hX hk f σ hσ φ d).symm

end DCAG.PicardFunctor

end
