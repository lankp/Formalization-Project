/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/CurvePicard/DegreeComponentProper.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.PicardOfCurve
public import SchemeTheory.Varieties.PicardScheme.CurvePicard.FibreDegreeAdd
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.CurvePicard.LocalCharts
public import SchemeTheory.PicardSchemesOfCurves.AbelMap.FibreEuler
public import SchemeTheory.PicardSchemesOfCurves.AbelMap.Surjective

/-!
# The degree components of the Picard scheme of a curve are proper

Let $X$ be a smooth projective curve of genus $g$ over a separably closed field $k$ with a rational
point, whose Picard functor is representable. The Abel map
$\operatorname{Hilb}^g_{X/k} \to \operatorname{Pic}^g_{X/k}$ is surjective and its source is proper
and irreducible, so $\operatorname{Pic}^g_{X/k}$ is universally closed, quasi-compact and
irreducible. The translation by a rational point of $\operatorname{Pic}^g_{X/k}$ is an isomorphism
$\operatorname{Pic}^0_{X/k} \cong \operatorname{Pic}^g_{X/k}$, so the same holds for
$\operatorname{Pic}^0_{X/k}$.

## Main definitions

* `DCAG.PicardFunctor.picardSchemeDegreeComponentTranslate`: the isomorphism
  $\operatorname{Pic}^d_{X/k} \cong \operatorname{Pic}^{d+e}_{X/k}$ given by an element of degree
  $e$.

## Main results

* `DCAG.PicardFunctor.exists_surjective_abelMap_genus`: the surjectivity of the Abel map.
* `DCAG.PicardFunctor.smoothOfRelativeDimension_picardSchemeDegreeComponent`: the components are
  smooth of relative dimension $g$.
* `DCAG.PicardFunctor.universallyClosed_picardSchemeDegreeComponent_genus`,
  `DCAG.PicardFunctor.universallyClosed_picardSchemeDegreeComponent_zero`: the components
  $\operatorname{Pic}^g_{X/k}$ and $\operatorname{Pic}^0_{X/k}$ are universally closed,
  quasi-compact and irreducible.

## References

* [Stacks Project, Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace DCAG.PicardFunctor

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk)
  [IsCurve k (B.inclusion.map f)] [GeometricallyIrreducible (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)] [IsProper (B.inclusion.map f)]
  [IsProjectiveVariety k (B.inclusion.map f)]
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 _)
  [(picardFunctor B hX hk f).IsRepresentable]

/-- A morphism of test schemes is a morphism of schemes over `k`. -/
private theorem inclusion_map_left_comp_inclusion_map_hom {Y Z : BigFppfOver B (Spec (.of k)) hk}
    (φ : Y ⟶ Z) : B.inclusion.map φ.left ≫ B.inclusion.map Z.hom = B.inclusion.map Y.hom := by
  rw [← Functor.map_comp, Over.w]

omit [(picardFunctor B hX hk f).IsRepresentable] in
/-- The elements of degree `d` of the Picard functor are the classes of the invertible modules with
Euler characteristic `d + 1 - g` on the fibres. -/
theorem isDegreeComponent_curveDegreeSubfunctor (d : ℕ) :
    DCAG.AbelMap.IsDegreeComponent B hX hk f d (curveDegreeSubfunctor B hX hk f σ hσ d) :=
  isDegreeComponent_degreeSubfunctor B hX hk f σ hσ _ d

/-! ### Translation between degree components -/

omit [GeometricallyIrreducible (B.inclusion.map f)]
    [(picardFunctor B hX hk f).IsRepresentable] in
variable {σ hσ} in
/-- The restriction to `T` of an element of `Pic_{X/k}(k)` of degree `e` has degree `e` on every
fibre. -/
theorem fibreDegree_restrictBase {e : ℤ} (c : (picardFunctor B hX hk f).obj (op (baseObj B hk)))
    (hc : c ∈ (curveDegreeSubfunctor B hX hk f σ hσ e).obj (op (baseObj B hk)))
    (T : BigFppfOver B (Spec (.of k)) hk) (t : (BigFppfOver.toScheme B (Spec (.of k)) hk).obj T) :
    curveFibreDegree B hX hk f σ hσ T (restrictBase B hX hk f c T) t = e := by
  rw [restrictBase, curveFibreDegree, fibreDegree_map]
  exact hc _

omit [(picardFunctor B hX hk f).IsRepresentable] in
/-- The translate `c + ξ` by an element `c` of degree `e` has degree `d'` if and only if `ξ` has
degree `d`, for `d' = d + e`. -/
theorem preimage_translate_curveDegreeSubfunctor {e : ℤ}
    (c : (picardFunctor B hX hk f).obj (op (baseObj B hk)))
    (hc : c ∈ (curveDegreeSubfunctor B hX hk f σ hσ e).obj (op (baseObj B hk)))
    (d d' : ℤ) (hd : d' = d + e) :
    (curveDegreeSubfunctor B hX hk f σ hσ d').preimage (translate B hX hk f c).hom =
      curveDegreeSubfunctor B hX hk f σ hσ d := by
  ext T ξ
  refine forall_congr' fun t ↦ ?_
  have h := (fibreDegree_add B hX hk f σ hσ (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ)
    T.unop (restrictBase B hX hk f c T.unop) ξ t).trans
      (congrArg (· + _) (fibreDegree_restrictBase B hX hk f c hc T.unop t))
  exact (iff_of_eq (congrArg (· = d') h)).trans (by rw [hd, add_comm d, add_right_inj])

/-- **The translation by an element of degree `e` is an isomorphism from the subfunctor of the
elements of degree `d` to that of the elements of degree `d' = d + e`.** -/
def degreeTranslateIso {e : ℤ} (c : (picardFunctor B hX hk f).obj (op (baseObj B hk)))
    (hc : c ∈ (curveDegreeSubfunctor B hX hk f σ hσ e).obj (op (baseObj B hk)))
    (d d' : ℤ) (hd : d' = d + e) :
    (curveDegreeSubfunctor B hX hk f σ hσ d).toFunctor ≅
      (curveDegreeSubfunctor B hX hk f σ hσ d').toFunctor :=
  (eqToIso (congrArg Subfunctor.toFunctor
    (preimage_translate_curveDegreeSubfunctor B hX hk f σ hσ c hc d d' hd))).symm ≪≫
      Subfunctor.preimageIso (translate B hX hk f c) _

/-- **The translation by an element of degree `e` is an isomorphism
`Pic^d_{X/k} ≅ Pic^{d'}_{X/k}`**, for `d' = d + e`. -/
def picardSchemeDegreeComponentTranslate {e : ℤ}
    (c : (picardFunctor B hX hk f).obj (op (baseObj B hk)))
    (hc : c ∈ (curveDegreeSubfunctor B hX hk f σ hσ e).obj (op (baseObj B hk)))
    (d d' : ℤ) (hd : d' = d + e) :
    picardSchemeDegreeComponent B hX hk f σ hσ d ≅ picardSchemeDegreeComponent B hX hk f σ hσ d' :=
  (degreeComponentRepresentableBy B hX hk f σ hσ d).uniqueUpToIso
    ((degreeComponentRepresentableBy B hX hk f σ hσ d').ofIso
      (degreeTranslateIso B hX hk f σ hσ c hc d d' hd).symm)

/-! ### Properness -/

include σ hσ in
/-- **There is a surjective morphism to `Pic^g_{X/k}` from a proper irreducible scheme over `k`**,
the Abel map from the Hilbert scheme of degree `g`. -/
theorem exists_surjective_abelMap_genus :
    ∃ (H : BigFppfOver B (Spec (.of k)) hk)
      (γ : H ⟶ picardSchemeDegreeComponent B hX hk f σ hσ (genus (B.inclusion.map f))),
      Surjective (B.inclusion.map γ.left) ∧ IsProper (B.inclusion.map H.hom) ∧
        IrreducibleSpace (B.inclusion.obj H.left) := by
  obtain ⟨H, ⟨hH⟩⟩ := exists_hilbertScheme B hX hk f
  have hP := isDegreeComponent_curveDegreeSubfunctor B hX hk f σ hσ (genus (B.inclusion.map f))
  let R := degreeComponentRepresentableBy B hX hk f σ hσ (genus (B.inclusion.map f))
  refine ⟨H, DCAG.AbelMap.abelMap B hX hk f H hH hP R,
    DCAG.AbelMap.surjective_abelMap B hX hk f hP H hH R σ hσ le_rfl,
    (DCAG.Hilbert.smoothOfRelativeDimension_and_isProper_of_isCurve k
      (B.inclusion.map f) _ _ hH).2, ?_⟩
  have := (DCAG.Hilbert.isVariety_and_topologicalKrullDim_of_isCurve k
    (B.inclusion.map f) _ _ hH).1
  exact inferInstanceAs (IrreducibleSpace (Over.mk (B.inclusion.map H.hom)).left)

include σ hσ in
/-- **`Pic^g_{X/k}` is universally closed over `k`, quasi-compact and irreducible.** -/
theorem universallyClosed_picardSchemeDegreeComponent_genus :
    UniversallyClosed (B.inclusion.map
        (picardSchemeDegreeComponent B hX hk f σ hσ (genus (B.inclusion.map f))).hom) ∧
      CompactSpace (B.inclusion.obj
        (picardSchemeDegreeComponent B hX hk f σ hσ (genus (B.inclusion.map f))).left) ∧
      IrreducibleSpace (B.inclusion.obj
        (picardSchemeDegreeComponent B hX hk f σ hσ (genus (B.inclusion.map f))).left) := by
  obtain ⟨H, γ, hγ, hHp, hHi⟩ := exists_surjective_abelMap_genus B hX hk f σ hσ
  have hUC : UniversallyClosed (B.inclusion.map γ.left ≫ B.inclusion.map
      (picardSchemeDegreeComponent B hX hk f σ hσ (genus (B.inclusion.map f))).hom) := by
    rw [inclusion_map_left_comp_inclusion_map_hom]
    infer_instance
  have : CompactSpace (B.inclusion.obj (B.obj hk)) := inferInstanceAs (CompactSpace (Spec (.of k)))
  have : CompactSpace (B.inclusion.obj H.left) :=
    QuasiCompact.compactSpace_of_compactSpace (B.inclusion.map H.hom)
  exact ⟨UniversallyClosed.of_comp_surjective (B.inclusion.map γ.left) _,
    (B.inclusion.map γ.left).surjective.compactSpace (B.inclusion.map γ.left).continuous,
    (B.inclusion.map γ.left).surjective.irreducibleSpace (B.inclusion.map γ.left).continuous⟩

variable [IsSepClosed k]

include σ hσ in
/-- **The components `Pic^d_{X/k}` of the Picard scheme are smooth of relative dimension `g`.** -/
theorem smoothOfRelativeDimension_picardSchemeDegreeComponent (d : ℤ) :
    SmoothOfRelativeDimension (genus (B.inclusion.map f))
      (B.inclusion.map (picardSchemeDegreeComponent B hX hk f σ hσ d).hom) := by
  rw [← inclusion_map_left_comp_inclusion_map_hom B hk
    (picardSchemeDegreeComponentι B hX hk f σ hσ d)]
  exact IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension (genus (B.inclusion.map f)))
    (smoothOfRelativeDimension_picardScheme B hX hk f σ hσ) _

/-- A rational point of a test scheme, as a morphism from the test scheme `Spec k`. -/
private def baseObjHomOfSection (Y : BigFppfOver B (Spec (.of k)) hk)
    (q : Spec (.of k) ⟶ B.inclusion.obj Y.left) (hq : q ≫ B.inclusion.map Y.hom = 𝟙 _) :
    baseObj B hk ⟶ Y :=
  Over.homMk (B.inclusion.preimage (X := B.obj hk) (Y := Y.left) q) (by
    apply B.inclusion.map_injective
    rw [Functor.map_comp, Functor.map_preimage]
    exact hq.trans (B.inclusion.map_id (B.obj hk)).symm)

include σ hσ in
/-- There is an element of `Pic_{X/k}(k)` of degree `g`, since `Pic^g_{X/k}` is nonempty and smooth
over the separably closed field `k`. -/
theorem exists_mem_curveDegreeSubfunctor_genus :
    ∃ c : (picardFunctor B hX hk f).obj (op (baseObj B hk)),
      c ∈ (curveDegreeSubfunctor B hX hk f σ hσ (genus (B.inclusion.map f))).obj
        (op (baseObj B hk)) := by
  obtain ⟨H, γ, hγ, -, hHi⟩ := exists_surjective_abelMap_genus B hX hk f σ hσ
  have : Nonempty (B.inclusion.obj H.left) := hHi.toNonempty
  have : Nonempty (B.inclusion.obj
      (picardSchemeDegreeComponent B hX hk f σ hσ (genus (B.inclusion.map f))).left) :=
    ⟨B.inclusion.map γ.left (Classical.arbitrary _)⟩
  have := (smoothOfRelativeDimension_picardSchemeDegreeComponent B hX hk f σ hσ
    (genus (B.inclusion.map f))).smooth
  obtain ⟨q, hq⟩ := DCAG.RigidifiedPicard.exists_section_of_smooth_of_isSepClosed k
    (B.inclusion.map (picardSchemeDegreeComponent B hX hk f σ hσ (genus (B.inclusion.map f))).hom)
  exact ⟨_, ((degreeComponentRepresentableBy B hX hk f σ hσ _).homEquiv
    (baseObjHomOfSection B hk _ q hq)).2⟩

include σ hσ in
/-- The schemes `Pic^0_{X/k}` and `Pic^g_{X/k}` are isomorphic. -/
theorem nonempty_picardSchemeDegreeComponent_zero_iso_genus :
    Nonempty (picardSchemeDegreeComponent B hX hk f σ hσ 0 ≅
      picardSchemeDegreeComponent B hX hk f σ hσ (genus (B.inclusion.map f))) := by
  obtain ⟨c, hc⟩ := exists_mem_curveDegreeSubfunctor_genus B hX hk f σ hσ
  exact ⟨picardSchemeDegreeComponentTranslate B hX hk f σ hσ c hc 0 _ (zero_add _).symm⟩

include σ hσ in
/-- **`Pic^0_{X/k}` is universally closed over `k`, quasi-compact and irreducible.** -/
theorem universallyClosed_picardSchemeDegreeComponent_zero :
    UniversallyClosed (B.inclusion.map (picardSchemeDegreeComponent B hX hk f σ hσ 0).hom) ∧
      CompactSpace (B.inclusion.obj (picardSchemeDegreeComponent B hX hk f σ hσ 0).left) ∧
      IrreducibleSpace (B.inclusion.obj (picardSchemeDegreeComponent B hX hk f σ hσ 0).left) := by
  obtain ⟨e⟩ := nonempty_picardSchemeDegreeComponent_zero_iso_genus B hX hk f σ hσ
  obtain ⟨h1, h2, h3⟩ := universallyClosed_picardSchemeDegreeComponent_genus B hX hk f σ hσ
  let e' : B.inclusion.obj (picardSchemeDegreeComponent B hX hk f σ hσ 0).left ≅
      B.inclusion.obj
        (picardSchemeDegreeComponent B hX hk f σ hσ (genus (B.inclusion.map f))).left :=
    (Over.forget _ ⋙ B.inclusion).mapIso e
  have := h2
  have := h3
  refine ⟨?_, e'.inv.homeomorph.compactSpace,
    e'.inv.homeomorph.surjective.irreducibleSpace e'.inv.continuous⟩
  rw [← inclusion_map_left_comp_inclusion_map_hom B hk e.hom]
  have : IsIso (B.inclusion.map e.hom.left) := inferInstanceAs (IsIso e'.hom)
  infer_instance

end DCAG.PicardFunctor

end
