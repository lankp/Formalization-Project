/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BlowupSecondCentreChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupPropernessReesChart
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImageFlatBaseChange
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.SheavesOfModules.ProjTwistMono.Trivialized
public import SchemeTheory.Divisors.SecondCentreExistence
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Contains
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupAnyCentre

/-!
# The second centre of a blowup of an algebraic space, on a chart

Let `b : X' ⟶ X` be the blowup of a quasi-compact algebraic space in a closed subspace `Z` of finite
presentation, with exceptional divisor `E`, and `Z' ⊆ X'` a closed subspace of finite presentation.
On an affine étale chart of `X` the map `b` is a blowup of schemes, and there are a degree `d` and
an ideal `J` of finite type on the chart whose inverse image is the ideal of `Z' + dE`
(Stacks 080B).
This is the local part of the proof that a composite of two blowups is a blowup,
`AlgebraicGeometry.Space.exists_isCompositeCentre_isBlowupAlong` (Stacks 0860).

## Main definitions

* `AlgebraicGeometry.Space.exceptionalSum`: the closed subspace `Z' + dE` of `X'`.
* `AlgebraicGeometry.Space.exceptionalSumImage`: its scheme-theoretic image in `X`.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.comap_injective_of_flat_of_surjective`: the inverse image
  of ideal sheaves along a flat surjective morphism of schemes is injective.
* `AlgebraicGeometry.Space.chartKer_sumClosedSubspaces_eq_mul`: on every scheme chart the ideal of a
  sum is the product of the ideals.
* `AlgebraicGeometry.Space.le_of_chartKer_le`: an inclusion of closed subspaces is checked on one
  surjective étale chart.
* `AlgebraicGeometry.Space.exists_isPullback_iso_blowUp`: the base change of the blowup to an étale
  chart is a blowup of schemes.
* `AlgebraicGeometry.Space.exists_chart_le_chartKer_exceptionalSumImage`: the second centre on a
  chart.

## References

* [Stacks Project, Tag 0860](https://stacks.math.columbia.edu/tag/0860)
* [Stacks Project, Tag 080B](https://stacks.math.columbia.edu/tag/080B)
* [Stacks Project, Tag 085R](https://stacks.math.columbia.edu/tag/085R)
* [Stacks Project, Tag 085S](https://stacks.math.columbia.edu/tag/085S)
* [Stacks Project, Tag 083U](https://stacks.math.columbia.edu/tag/083U)
* [Stacks Project, Tag 082X](https://stacks.math.columbia.edu/tag/082X)
* [Stacks Project, Tag 089E](https://stacks.math.columbia.edu/tag/089E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

/-- The kernel of a flat surjective morphism of schemes is zero. -/
theorem Scheme.Hom.ker_eq_bot_of_flat_of_surjective {V W : Scheme.{u}} (q : V ⟶ W) [Flat q]
    [Surjective q] : q.ker = ⊥ := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (fun U : W.affineOpens ↦ U)
    (iSup_affineOpens_eq_top W) fun U ↦ ?_
  simp only [Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
  refine le_antisymm (fun s hs ↦ ?_) bot_le
  have h0 : (q.app U.1).hom s = 0 := q.ideal_ker_le U hs
  have key (y : V) (hy : q y ∈ U.1) : W.presheaf.germ U.1 (q y) hy s = 0 := by
    refine q.stalkMap_injective_of_flat y ?_
    rw [map_zero, Scheme.Hom.germ_stalkMap_apply, h0, map_zero]
  refine Ideal.mem_bot.mpr (TopCat.Presheaf.section_ext W.sheaf U.1 s 0 fun x hx ↦ ?_)
  obtain ⟨y, rfl⟩ := Surjective.surj (f := q) x
  rw [map_zero]
  exact key y hx

/-- An ideal sheaf is the direct image of its inverse image along a flat surjective morphism. -/
theorem Scheme.IdealSheafData.map_comap_of_flat_of_surjective {V W : Scheme.{u}} (q : V ⟶ W)
    [Flat q] [Surjective q] (I : W.IdealSheafData) : (I.comap q).map q = I := by
  have h1 : (I.comap q).subschemeι ≫ q =
      (I.comapIso q).hom ≫ pullback.snd q I.subschemeι ≫ I.subschemeι := by
    rw [← Scheme.IdealSheafData.comapIso_hom_fst I q, Category.assoc, pullback.condition]
  calc (I.comap q).map q
      = ((I.comap q).subschemeι ≫ q).ker := by
        rw [← Scheme.IdealSheafData.map_ker, Scheme.IdealSheafData.ker_subschemeι]
    _ = ((I.comapIso q).hom ≫ pullback.snd q I.subschemeι ≫ I.subschemeι).ker := by rw [h1]
    _ = (pullback.snd q I.subschemeι ≫ I.subschemeι).ker := Scheme.Hom.ker_comp_of_isIso _ _
    _ = (pullback.snd q I.subschemeι).ker.map I.subschemeι :=
        (Scheme.IdealSheafData.map_ker _ _).symm
    _ = I := by
        rw [Scheme.Hom.ker_eq_bot_of_flat_of_surjective, Scheme.IdealSheafData.map_bot,
          Scheme.IdealSheafData.ker_subschemeι]

/-- The inverse image of ideal sheaves along a flat surjective morphism is injective. -/
theorem Scheme.IdealSheafData.comap_injective_of_flat_of_surjective {V W : Scheme.{u}}
    (q : V ⟶ W) [Flat q] [Surjective q] {I J : W.IdealSheafData}
    (h : I.comap q = J.comap q) : I = J := by
  rw [← map_comap_of_flat_of_surjective q I, ← map_comap_of_flat_of_surjective q J, h]

end AlgebraicGeometry

namespace DCAG.Blowup

open _root_.AlgebraicGeometry

/-- Let `g : T ⟶ Y` be isomorphic over `Y` to the blowup of a quasi-compact quasi-separated scheme
`Y` in an ideal sheaf `I` of finite type, and `Z` an ideal sheaf of finite type on `T`.  Then there
are `d > 0` and an ideal sheaf `J ≤ I ^ d` of finite type on `Y` with inverse image `(g⁻¹I) ^ d * Z`
(Stacks 080B). -/
theorem exists_secondCentre_of_iso {Y T : Scheme.{u}} [CompactSpace Y] [QuasiSeparatedSpace Y]
    (I : Y.IdealSheafData) (hI : I.IsFiniteType) (g : T ⟶ Y)
    (e : T ≅ AlgebraicGeometry.blowUp I) (he : e.hom ≫ AlgebraicGeometry.blowUpToBase I = g)
    (Z : T.IdealSheafData) (hZ : Z.IsFiniteType) :
    ∃ (d : ℕ) (J : Y.IdealSheafData), 0 < d ∧ J.IsFiniteType ∧ J ≤ I ^ d ∧
      J.comap g = I.comap g ^ d * Z := by
  obtain ⟨d, J, hd, hJ, hJI, hJZ⟩ := exists_secondCentre I hI (Z.comap e.inv) (hZ.comap _)
  refine ⟨d, J, hd, hJ, hJI, ?_⟩
  have h2 : (Z.comap e.inv).comap e.hom = Z := by
    rw [← Scheme.IdealSheafData.comap_comp, e.hom_inv_id, Scheme.IdealSheafData.comap_id]
  rw [← he, Scheme.IdealSheafData.comap_comp, hJZ, DCAG.IdealSheaf.comap_mul,
    DCAG.IdealSheaf.comap_pow, h2, Scheme.IdealSheafData.comap_comp]

end DCAG.Blowup

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Every ideal sheaf on a scheme of the site is the kernel of a closed immersion of the site. -/
theorem exists_isClosedImmersion_ker_eq {V : BigFppfOver B S hS}
    (K : ((BigFppfOver.toScheme B S hS).obj V).IdealSheafData) :
    ∃ (R : BigFppfOver B S hS) (q : R ⟶ V),
      AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map q) ∧
      ((BigFppfOver.toScheme B S hS).map q).ker = K := by
  have hI : B.Contains K.subscheme :=
    lt_of_le_of_lt (Scheme.size_le_of_mono_quasiCompact K.subschemeι) V.left.property
  let qI : B.obj hI ⟶ V.left := B.inclusion.preimage (X := B.obj hI) (Y := V.left)
    K.subschemeι
  have hqI : B.inclusion.map qI = K.subschemeι :=
    B.inclusion.map_preimage (X := B.obj hI) (Y := V.left) K.subschemeι
  refine ⟨Over.mk (qI ≫ V.hom), Over.homMk qI, ?_, ?_⟩
  · change AlgebraicGeometry.IsClosedImmersion (B.inclusion.map qI)
    rw [hqI]; infer_instance
  · change (B.inclusion.map qI).ker = _
    rw [hqI, Scheme.IdealSheafData.ker_subschemeι]

/-- If every morphism that factors through `g` factors through `j`, then the kernel of `j` lies in
the kernel of `g`. -/
theorem ker_le_of_range_yoneda_map_le {T R V : BigFppfOver B S hS} (j : R ⟶ V) (g : T ⟶ V)
    (h : Subfunctor.range (yoneda.map g) ≤ Subfunctor.range (yoneda.map j)) :
    ((BigFppfOver.toScheme B S hS).map j).ker ≤ ((BigFppfOver.toScheme B S hS).map g).ker := by
  obtain ⟨l, hl⟩ := h (op T) (show g ∈ (Subfunctor.range (yoneda.map g)).obj (op T) from
    ⟨𝟙 T, by simp⟩)
  change l ≫ j = g at hl
  rw [← hl, (BigFppfOver.toScheme B S hS).map_comp]
  exact Scheme.Hom.le_ker_comp _ _

/-- A morphism of the site factors through a closed immersion of the site whose kernel lies in its
own. -/
theorem exists_comp_eq_of_ker_le_of_isClosedImmersion {T R V : BigFppfOver B S hS} (j : R ⟶ V)
    (g : T ⟶ V)
    [AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map j)]
    (h : ((BigFppfOver.toScheme B S hS).map j).ker ≤
      ((BigFppfOver.toScheme B S hS).map g).ker) :
    ∃ l : T ⟶ R, l ≫ j = g := by
  set k := IsClosedImmersion.lift ((BigFppfOver.toScheme B S hS).map j)
    ((BigFppfOver.toScheme B S hS).map g) h
  have hk : k ≫ (BigFppfOver.toScheme B S hS).map j = (BigFppfOver.toScheme B S hS).map g :=
    IsClosedImmersion.lift_fac _ _ h
  have hk₀ : B.inclusion.preimage k ≫ j.left = g.left := by
    refine B.inclusion.map_injective ?_
    rw [B.inclusion.map_comp, B.inclusion.map_preimage k]
    exact hk
  exact ⟨Over.homMk (B.inclusion.preimage k)
    (by rw [← j.w, ← Category.assoc, hk₀, g.w]), Over.OverMorphism.ext hk₀⟩

/-- On every scheme chart the ideal of a sum of two closed subspaces is the product of their ideals
(Stacks 083U). -/
theorem chartKer_sumClosedSubspaces_eq_mul (X : AlgebraicSpaces B S hS)
    (D₁ D₂ : ClosedSubspaces B S hS X.1) {U : BigFppfOver B S hS} (φ : yoneda.obj U ⟶ X.1) :
    chartKer B S hS X (sumClosedSubspaces B S hS X D₁ D₂) φ =
      chartKer B S hS X D₁ φ * chartKer B S hS X D₂ φ := by
  have hE := atlasHom_etale B S hS X
  have hSu := atlasHom_surjective B S hS X
  set h := hE.rep.snd φ
  set k := hE.rep.fst' φ
  have : Etale ((BigFppfOver.toScheme B S hS).map h) := hE.property_snd φ
  have : Surjective ((BigFppfOver.toScheme B S hS).map h) := hSu.property_snd φ
  have hw : yoneda.map k ≫ atlasHom B S hS X = yoneda.map h ≫ φ := by
    rw [hE.rep.map_fst' φ]; exact hE.rep.w φ
  refine Scheme.IdealSheafData.comap_injective_of_flat_of_surjective
    ((BigFppfOver.toScheme B S hS).map h) ?_
  have key : ∀ D : ClosedSubspaces B S hS X.1,
      (chartKer B S hS X D φ).comap ((BigFppfOver.toScheme B S hS).map h) =
        (chartKer B S hS X D (atlasHom B S hS X)).comap
          ((BigFppfOver.toScheme B S hS).map k) := fun D ↦
    (comap_chartKer B S hS X D φ h _ rfl).trans
      (comap_chartKer B S hS X D (atlasHom B S hS X) k _ hw).symm
  rw [DCAG.IdealSheaf.comap_mul, key, key D₁, key D₂, chartKer_sumClosedSubspaces,
    DCAG.IdealSheaf.comap_mul]

/-- A closed subspace lies in another if it does on one surjective étale chart. -/
theorem le_of_chartKer_le (X : AlgebraicSpaces B S hS) (Z W : ClosedSubspaces B S hS X.1)
    {U : BigFppfOver B S hS} {φ : yoneda.obj U ⟶ X.1}
    (hfS : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ)
    (hfE : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ)
    (h : chartKer B S hS X W φ ≤ chartKer B S hS X Z φ) : Z.1 ≤ W.1 := by
  intro T x hx
  set U' : SmallEtale B S hS X.1 := ⟨CostructuredArrow.mk φ, hfE⟩
  set τ : yoneda.obj T.unop ⟶ X.1 := yonedaEquiv.symm x with hτ
  refine mem_obj_of_surjective_etale B S hS X.2.isSheaf W.1 W.2.1.isSheaf
    (hfE.rep.snd τ) (hfS.property_snd τ) (hfE.property_snd τ) _ ?_
  have hw : yoneda.map (hfE.rep.fst' τ) ≫ φ = yoneda.map (hfE.rep.snd τ) ≫ τ := by
    rw [hfE.rep.map_fst' τ]
    exact hfE.rep.w τ
  have hval : X.1.map (hfE.rep.snd τ).op x =
      U'.1.hom.app (op (hfE.rep.pullback τ)) (hfE.rep.fst' τ) := by
    rw [show U'.1.hom = φ from rfl,
      ← yonedaEquiv_yoneda_map_comp B S hS φ (hfE.rep.fst' τ), hw,
      ← yonedaEquiv_naturality, hτ, Equiv.apply_symm_apply]
  have hZ : U'.1.hom.app (op (hfE.rep.pullback τ)) (hfE.rep.fst' τ) ∈
      Z.1.obj (op (hfE.rep.pullback τ)) := by
    rw [← hval]
    exact Z.1.map (hfE.rep.snd τ).op hx
  rw [hval]
  exact (mem_obj_iff_ker_le B S hS X W U' _).2
    (h.trans ((mem_obj_iff_ker_le B S hS X Z U' _).1 hZ))

section SecondCentre

variable {X X' : AlgebraicSpaces B S hS}

/-- The closed subspace `Z' + dE` of `X'`, where `E = b⁻¹(Z)`. -/
abbrev exceptionalSum (b : X' ⟶ X) (Z : ClosedSubspaces B S hS X.1)
    (Z' : ClosedSubspaces B S hS X'.1) (d : ℕ) : ClosedSubspaces B S hS X'.1 :=
  sumClosedSubspacesList X' (fun _ : Unit ↦ preimageClosedSubspace b Z) Z'
    (List.replicate d ())

/-- The scheme-theoretic image in `X` of `Z' + dE`, where `E = b⁻¹(Z)`. -/
abbrev exceptionalSumImage (b : X' ⟶ X) (Z : ClosedSubspaces B S hS X.1)
    (Z' : ClosedSubspaces B S hS X'.1) (d : ℕ) : ClosedSubspaces B S hS X.1 :=
  schemeTheoreticImage B S hS ((exceptionalSum b Z Z' d).1.ι ≫ b.hom) X.2

/-- `Z' + dE` lies in the inverse image of its scheme-theoretic image. -/
theorem exceptionalSum_le_preimage_exceptionalSumImage (b : X' ⟶ X)
    (Z : ClosedSubspaces B S hS X.1) (Z' : ClosedSubspaces B S hS X'.1) (d : ℕ) :
    (exceptionalSum b Z Z' d).1 ≤
      (preimageClosedSubspace b (exceptionalSumImage b Z Z' d)).1 := fun T x hx ↦
  range_le_schemeTheoreticImageSubfunctor B S hS ((exceptionalSum b Z Z' d).1.ι ≫ b.hom) T
    ⟨⟨x, hx⟩, rfl⟩

/-- On every scheme chart the ideal of `Z' + dE` is `𝓘_E ^ d * 𝓘_{Z'}`. -/
theorem chartKer_exceptionalSum (b : X' ⟶ X) (Z : ClosedSubspaces B S hS X.1)
    (Z' : ClosedSubspaces B S hS X'.1) {U : BigFppfOver B S hS} (r : yoneda.obj U ⟶ X'.1) :
    ∀ d : ℕ, chartKer B S hS X' (exceptionalSum b Z Z' d) r =
      chartKer B S hS X' (preimageClosedSubspace b Z) r ^ d * chartKer B S hS X' Z' r
  | 0 => by rw [pow_zero, one_mul]; rfl
  | d + 1 => by
    change chartKer B S hS X' (sumClosedSubspaces B S hS X' (preimageClosedSubspace b Z)
      (exceptionalSum b Z Z' d)) r = _
    rw [chartKer_sumClosedSubspaces_eq_mul, chartKer_exceptionalSum b Z Z' r d, pow_succ',
      mul_assoc]

/-- On a chart that lies over a chart of `X`, the ideal of the inverse image of `T` is the inverse
image of the ideal of `T`. -/
theorem chartKer_preimageClosedSubspace (b : X' ⟶ X) (T : ClosedSubspaces B S hS X.1)
    {V U' : BigFppfOver B S hS} (p : yoneda.obj V ⟶ X.1) (π : U' ⟶ V)
    (r : yoneda.obj U' ⟶ X'.1)
    (hrE : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf r)
    (hw : yoneda.map π ≫ p = r ≫ b.hom) :
    chartKer B S hS X' (preimageClosedSubspace b T) r =
      (chartKer B S hS X T p).comap ((BigFppfOver.toScheme B S hS).map π) :=
  chartKer_preimage B S hS b T ⟨CostructuredArrow.mk r, hrE⟩ p π hw

/-- The ideal that the inverse image of `T` along a chart `p : V ⟶ X` cuts out on `V` is the ideal
of `T` on that chart. -/
private theorem comap_id_chartKer {X : AlgebraicSpaces B S hS} {V : BigFppfOver B S hS}
    (p : schemeSpace V ⟶ X) (T : ClosedSubspaces B S hS X.1) :
    chartKer B S hS (schemeSpace V) (preimageClosedSubspace p T) (𝟙 _) =
      chartKer B S hS X T p.hom := by
  rw [chartKer_preimageClosedSubspace p T p.hom (𝟙 V) (𝟙 _) (selfPresentation B S hS V).etale
    (by rw [CategoryTheory.Functor.map_id]; rfl),
    CategoryTheory.Functor.map_id, Scheme.IdealSheafData.comap_id]

/-- Let `D` be a closed subspace of `X'` and `U' = V ×_X X'` a cartesian square with projections `π`
and `r`.  If `q : R ⟶ V` is a closed immersion whose ideal has inverse image in the ideal of `D` on
`U'`, then the projection `D ×_X V ⟶ V` factors through `q`. -/
private theorem range_pullback_snd_le_range (b : X' ⟶ X) (D : ClosedSubspaces B S hS X'.1)
    {V U' : BigFppfOver B S hS} {p : yoneda.obj V ⟶ X.1} {π : U' ⟶ V} {r : yoneda.obj U' ⟶ X'.1}
    (sq : IsPullback (yoneda.map π) r p b.hom)
    {R : BigFppfOver B S hS} (q : R ⟶ V)
    [AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map q)]
    (hq : ((BigFppfOver.toScheme B S hS).map q).ker.comap ((BigFppfOver.toScheme B S hS).map π) ≤
      chartKer B S hS X' D r) :
    Subfunctor.range (pullback.snd (D.1.ι ≫ b.hom) p) ≤ Subfunctor.range (yoneda.map q) := by
  set j := D.2.2.rep.snd r
  have hj : ((BigFppfOver.toScheme B S hS).map q).ker ≤
      ((BigFppfOver.toScheme B S hS).map (j ≫ π)).ker := by
    rw [Functor.map_comp, ← Scheme.IdealSheafData.map_ker]
    exact Scheme.IdealSheafData.le_map_iff_comap_le.2 (hq.trans (chartKer_eq B S hS X' D r).le)
  obtain ⟨l, hl⟩ := exists_comp_eq_of_ker_le_of_isClosedImmersion q (j ≫ π) hj
  set s : pullback (D.1.ι ≫ b.hom) p ⟶ yoneda.obj U' :=
    sq.lift (pullback.snd _ p) (pullback.fst _ p ≫ D.1.ι)
      (by rw [Category.assoc, ← pullback.condition])
  have hs : s ≫ r = pullback.fst _ p ≫ D.1.ι := sq.lift_snd _ _ _
  have hk : (D.2.2.rep.isPullback r).lift (pullback.fst _ p) s hs.symm ≫ yoneda.map j = s :=
    (D.2.2.rep.isPullback r).lift_snd _ _ _
  have hfac : pullback.snd (D.1.ι ≫ b.hom) p =
      ((D.2.2.rep.isPullback r).lift (pullback.fst _ p) s hs.symm ≫ yoneda.map l) ≫
        yoneda.map q := by
    rw [Category.assoc, ← yoneda.map_comp, hl, yoneda.map_comp, ← Category.assoc, hk]
    exact (sq.lift_fst _ _ _).symm
  rw [hfac]
  exact Subfunctor.range_comp_le _ _

/-- Let `b : X' ⟶ X` be quasi-compact and `U' = V ×_X X'` a cartesian square over an étale chart
`p : V ⟶ X`, with projections `π` and `r`.  If the inverse image of an ideal sheaf `J` on `V` is the
ideal of `Z' + dE` on `U'`, then `J` lies in the ideal of the scheme-theoretic image of `Z' + dE` in
`X`. -/
theorem le_chartKer_exceptionalSumImage (b : X' ⟶ X) (hb : IsQuasiCompact B S hS b.hom)
    (Z : ClosedSubspaces B S hS X.1) (Z' : ClosedSubspaces B S hS X'.1) (d : ℕ)
    {V U' : BigFppfOver B S hS} {p : yoneda.obj V ⟶ X.1} {π : U' ⟶ V} {r : yoneda.obj U' ⟶ X'.1}
    (sq : IsPullback (yoneda.map π) r p b.hom)
    (hp : IsEtale B S hS p) (J : ((BigFppfOver.toScheme B S hS).obj V).IdealSheafData)
    (hJ : J.comap ((BigFppfOver.toScheme B S hS).map π) =
      chartKer B S hS X' (exceptionalSum b Z Z' d) r) :
    J ≤ chartKer B S hS X (exceptionalSumImage b Z Z' d) p := by
  obtain ⟨R, q, hq, rfl⟩ := exists_isClosedImmersion_ker_eq J
  set D := exceptionalSum b Z Z' d
  have hD : IsQuasiCompact B S hS (D.1.ι ≫ b.hom) :=
    isQuasiCompact_comp B S hS X'.2 X.2 D.1.ι b.hom
      (isQuasiCompact_of_isClosedImmersion' B S hS D.2.2) hb
  have himg : schemeTheoreticImageSubfunctor B S hS (pullback.snd (D.1.ι ≫ b.hom) p) ≤
      Subfunctor.range (yoneda.map q) :=
    schemeTheoreticImageSubfunctor_le B S hS _ (isClosedSubspace_range_yoneda_map B S hS q hq)
      (range_pullback_snd_le_range b D sq q hJ.le)
  have hflat := schemeTheoreticImageSubfunctor_pullback_snd_of_isFlat_of_isQuasiCompact
    B S hS (ObjectProperty.homMk p : schemeSpace V ⟶ X)
    (ObjectProperty.homMk (D.1.ι ≫ b.hom) :
      (⟨D.1.toFunctor, D.2.1⟩ : AlgebraicSpaces B S hS) ⟶ X)
    (isFlat_of_isEtale B S hS hp) hD
  set C := exceptionalSumImage b Z Z' d
  have hC : Subfunctor.range (yoneda.map (C.2.2.rep.snd p)) =
      schemeTheoreticImageSubfunctor B S hS (pullback.snd (D.1.ι ≫ b.hom) p) := by
    rw [range_yoneda_snd_eq_preimage B S hS p C.2.2.rep]
    exact hflat.symm
  exact ker_le_of_range_yoneda_map_le q (C.2.2.rep.snd p) (hC.le.trans himg)

end SecondCentre

section Main

variable {X X' : AlgebraicSpaces B S hS}

/-- The ideal of the Rees algebra of `p⁻¹(Z)` on the chart `V` is the ideal that `Z` cuts out on
`V`, for a morphism `p : V ⟶ X`. -/
private theorem reesChartIdeal_preimage_eq_chartKer {V : BigFppfOver B S hS} (p : schemeSpace V ⟶ X)
    (Z : ClosedSubspaces B S hS X.1) :
    reesChartIdeal (centreIdeal (preimageClosedSubspace p Z))
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ _) (selfPresentation B S hS V) =
        chartKer B S hS X Z p.hom := by
  rw [← comap_id_chartKer p Z]
  exact (ker_rep_snd_eq_reesChartIdeal B S hS (schemeSpace V) (preimageClosedSubspace p Z)
    (selfPresentation B S hS V)).symm

/-- Let `b : X' ⟶ X` be the blowup of `X` in a closed subspace `Z`, and `p : V ⟶ X` an étale
morphism from a scheme.  Then the base change of `b` to `V` is the blowup of `V` in the ideal that
`Z` cuts out there. -/
theorem exists_isPullback_iso_blowUp {Z : ClosedSubspaces B S hS X.1}
    {b : X' ⟶ X} (hb : IsBlowupAlong B S hS Z b)
    {V : BigFppfOver B S hS} (p : schemeSpace V ⟶ X) (hp : IsEtale B S hS p.hom) :
    ∃ (U' : BigFppfOver B S hS) (π : U' ⟶ V) (r : yoneda.obj U' ⟶ X'.1)
      (e : (BigFppfOver.toScheme B S hS).obj U' ≅
        AlgebraicGeometry.blowUp (chartKer B S hS X Z p.hom)),
      IsPullback (yoneda.map π) r p.hom b.hom ∧
        e.hom ≫ AlgebraicGeometry.blowUpToBase (chartKer B S hS X Z p.hom) =
          (BigFppfOver.toScheme B S hS).map π := by
  let ZV := preimageClosedSubspace p Z
  let I₀ := reesChartIdeal (centreIdeal ZV)
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ ZV)
    (selfPresentation B S hS V)
  have hcU := contains_relativeProj_reesChartSituation (centreIdeal ZV)
    (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ ZV) (selfPresentation B S hS V)
  let π := reesProjChartHom (centreIdeal ZV)
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ ZV)
    (selfPresentation B S hS V) hcU
  have sqF := AlgebraicSpaces.isPullback_fiberProduct B S hS p b
  obtain ⟨e, he⟩ := exists_iso_schemeSpace_reesProjChart_of_isEtale hb V hp hcU
    (contains_relativeProj_reesRelationSituation _ _ _)
    (contains_relativeProj_reesDoubleSituation _ _ _) sqF
  have sqA : IsPullback (schemeSpaceMap π)
      (e.inv ≫ (ObjectProperty.homMk (pullback.snd p.hom b.hom) :
        AlgebraicSpaces.fiberProduct B S hS p b ⟶ X')) p b :=
    IsPullback.of_iso sqF e (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by rw [Iso.refl_hom, Category.comp_id]; exact he.symm)
      (by rw [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc])
      (by rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id])
      (by rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id])
  have key : ∃ e : (BigFppfOver.toScheme B S hS).obj _ ≅ AlgebraicGeometry.blowUp I₀,
      e.hom ≫ AlgebraicGeometry.blowUpToBase I₀ = (BigFppfOver.toScheme B S hS).map π :=
    ⟨DCAG.Blowup.reesSituationBlowUpIso I₀,
      (DCAG.Blowup.reesSituationBlowUpIso_hom_blowUpToBase I₀).trans
        (toScheme_map_reesProjChartHom _ _ _ hcU).symm⟩
  rw [show I₀ = _ from reesChartIdeal_preimage_eq_chartKer p Z] at key
  obtain ⟨e', he'⟩ := key
  exact ⟨_, π, _, e', AlgebraicSpaces.isPullback_hom B S hS sqA, he'⟩

/-- Let `X` be a quasi-compact algebraic space, `b : X' ⟶ X` its blowup in a closed subspace `Z` of
finite presentation, with exceptional divisor `E`, and `Z' ⊆ X'` a closed subspace of finite
presentation.  Then there are a degree `d`, an étale chart `p : V ⟶ X` with `V` quasi-compact, and
an ideal sheaf `J₀` of finite type on `V` that lies in the ideal of the scheme-theoretic image of
`Z' + dE`, such that `b⁻¹(T) ⊆ Z' + dE` for every closed subspace `T ⊆ X` whose ideal on `V`
contains `J₀`. -/
theorem exists_chart_le_chartKer_exceptionalSumImage (hX : IsQuasiCompactSpace B S hS X.1)
    {Z : ClosedSubspaces B S hS X.1} (hZfp : IsFinitePresentation B S hS Z.1.ι)
    {b : X' ⟶ X} (hb : IsBlowupAlong B S hS Z b)
    {Z' : ClosedSubspaces B S hS X'.1} (hZ'fp : IsFinitePresentation B S hS Z'.1.ι) :
    ∃ (d : ℕ) (V : BigFppfOver B S hS) (p : yoneda.obj V ⟶ X.1)
      (J₀ : ((BigFppfOver.toScheme B S hS).obj V).IdealSheafData),
      CompactSpace ((BigFppfOver.toScheme B S hS).obj V) ∧
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf p ∧
      J₀.IsFiniteType ∧ J₀ ≤ chartKer B S hS X (exceptionalSumImage b Z Z' d) p ∧
      ∀ T : ClosedSubspaces B S hS X.1, J₀ ≤ chartKer B S hS X T p →
        (preimageClosedSubspace b T).1 ≤ (exceptionalSum b Z Z' d).1 := by
  obtain ⟨V, p, haff, hpS, hpE⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).1 hX
  have := haff
  have hpE' := presheaf_etale_of_isEtale B S hS hpE
  obtain ⟨U', π, r, e, sq, he⟩ :=
    exists_isPullback_iso_blowUp hb (ObjectProperty.homMk p) hpE
  have hrS := (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback sq hpS
  have hrE := (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback sq hpE'
  have hI : (chartKer B S hS X Z p).IsFiniteType :=
    (isFinitePresentation_iff_fg_ker_of_surjectiveEtaleChart B S hS
      (Z := ⟨Z.1.toFunctor, Z.2.1⟩) (X := X) (ObjectProperty.homMk Z.1.ι) Z.2.2 hpE' hpS).1 hZfp
  have hZ' : (chartKer B S hS X' Z' r).IsFiniteType :=
    (isFinitePresentation_iff_fg_ker_of_surjectiveEtaleChart B S hS
      (Z := ⟨Z'.1.toFunctor, Z'.2.1⟩) (X := X') (ObjectProperty.homMk Z'.1.ι) Z'.2.2
      hrE hrS).1 hZ'fp
  obtain ⟨d, J, -, hJft, -, hJ⟩ := DCAG.Blowup.exists_secondCentre_of_iso _ hI
    ((BigFppfOver.toScheme B S hS).map π) e he (chartKer B S hS X' Z' r) hZ'
  have hJD : J.comap ((BigFppfOver.toScheme B S hS).map π) =
      chartKer B S hS X' (exceptionalSum b Z Z' d) r := by
    rw [hJ, chartKer_exceptionalSum, chartKer_preimageClosedSubspace b Z p π r hrE sq.w]
  refine ⟨d, V, p, J, inferInstance, hpE', hJft, le_chartKer_exceptionalSumImage b
    (isProper_of_isBlowupAlong_of_isFinitePresentation B S hS Z b hZfp hb).2.1.2 Z Z' d sq hpE J
    hJD, fun T hT ↦ le_of_chartKer_le X' _ _ hrS hrE ?_⟩
  rw [← hJD, chartKer_preimageClosedSubspace b T p π r hrE sq.w]
  exact Scheme.IdealSheafData.comap_mono _ hT

end Main

end AlgebraicGeometry.Space

end
