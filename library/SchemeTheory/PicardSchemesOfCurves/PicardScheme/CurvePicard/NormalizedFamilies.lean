/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/CurvePicard/NormalizedFamilies.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import Preliminaries.SheavesOfModules.PicardScheme.PicardLocallyTrivial
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections
public import SchemeTheory.Divisors.PicardScheme.CurvePicard.NormalizedDivisors
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.FlatCover
public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.FibreRank
public import SchemeTheory.Schemes.QuasiCoherent.IdealSheafComap
public import SchemeTheory.Varieties.TwoAffineCech.CurveCover

/-!
# Effective divisors in Picard classes with a one-dimensional space of sections

Let $X$ be a smooth proper geometrically irreducible curve of genus $g$ over a field $k$, and let
$T$ be a scheme over $k$. Consider Picard classes on $X_T = X \times_k T$ with $H^1 = 0$ and
$\dim H^0 = 1$ on every fibre over $T$. Locally on $T$ such a class is the class of $\mathcal{O}(D)$
for a relative effective divisor $D$ of degree $g$. The divisor is unique: if the classes of
$\mathcal{O}(D)$ and $\mathcal{O}(D')$ differ by a class of $T$, then $D = D'$.

## Main results

* `DCAG.PicardCurve.eq_of_picardClass_eq_add`: uniqueness.
* `DCAG.PicardCurve.exists_hilbertFamily_picardClass_eq_of_section`: the zero scheme of a section
  that is nonzero on every fibre is a divisor in the class.
* `DCAG.PicardCurve.exists_hilbertFamily_picardClass_eq`: local existence.

## References

* [Stacks Project, Tag 0B9X](https://stacks.math.columbia.edu/tag/0B9X)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open DCAG.Divisors (IsEffectiveCartierDivisor IsRelativeEffectiveCartierDivisor divisorSheaf
  invertibleSheaf')
open DCAG.FibreCohomology (fibreCohomology)

universe u

namespace DCAG.PicardCurve

variable {k : Type u} [Field k]

/-! ### Affine charts of the base -/

/-- Every point of an open `O` of a scheme `T` over `k` lies in the image of an open immersion
`Spec R ⟶ T` over `k` with image in `O`, for a `k`-algebra `R`. -/
private theorem exists_chart {T : Scheme.{u}} (a : T ⟶ Spec (.of k)) (O : T.Opens) (t : T)
    (ht : t ∈ O) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (ι : Spec (.of R) ⟶ T),
      IsOpenImmersion ι ∧ Set.range ι ⊆ (O : Set T) ∧ t ∈ Set.range ι ∧
        Spec.map (CommRingCat.ofHom (algebraMap k R)) = ι ≫ a := by
  obtain ⟨V, hV, htV, hVO⟩ := exists_isAffineOpen_mem_and_subset (X := T) (x := t) (U := O) ht
  have hr : Set.range hV.fromSpec = V := hV.range_fromSpec
  exact ⟨Γ(T, V), inferInstance, (Spec.preimage (hV.fromSpec ≫ a)).hom.toAlgebra, hV.fromSpec,
    inferInstance, hr.trans_subset hVO, hr.symm ▸ htV, Spec.map_preimage _⟩

/-- For a morphism `g : Y ⟶ Spec R` and a point `y` of `Y` the kernel of `R → κ(y)` is the
prime `g y`. -/
private theorem ker_preimage_fromSpecResidueField_comp {R : Type u} [CommRing R] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of R)) (y : Y) :
    RingHom.ker (Spec.preimage (Y.fromSpecResidueField y ≫ g)).hom = (g y).asIdeal := by
  let c : Spec (Y.residueField y) := IsLocalRing.closedPoint (Y.residueField y)
  have h : Spec.map (Spec.preimage (Y.fromSpecResidueField y ≫ g)) c = g y := by
    rw [Spec.map_preimage, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  rw [← h, RingHom.ker_eq_comap_bot]
  exact congrArg (Ideal.comap _) IsLocalRing.maximalIdeal_eq_bot.symm

/-- Let `Y' ⟶ S` be the base change of `Y ⟶ Spec R` along `g : S ⟶ Spec R`. If the pullback of a
section `s` to the base change of `Y` to a field `K` is nonzero for all `R → K` with kernel `g x`,
then the pullback of `s` to the fibre of `Y'` over `x` is nonzero. -/
private theorem pullbackGlobalSections_fiberι_ne_zero {R : Type u} [CommRing R]
    {S Y Y' : Scheme.{u}} {p : Y ⟶ Spec (.of R)} {p' : Y' ⟶ S} {q : Y' ⟶ Y}
    {g : S ⟶ Spec (.of R)} (hq : IsPullback q p' p g) (L : Y.Modules) (s : Γ(L, ⊤)) (x : S)
    (hs : ∀ (K : Type u) [Field K] (φ : R →+* K), RingHom.ker φ = (g x).asIdeal →
      ∀ {Z : Scheme.{u}} (f : Z ⟶ Spec (.of K)) (r : Z ⟶ Y),
        IsPullback r f p (Spec.map (CommRingCat.ofHom φ)) → pullbackGlobalSections r L s ≠ 0) :
    pullbackGlobalSections (p'.fiberι x) _ (pullbackGlobalSections q L s) ≠ 0 := by
  intro h
  have hφ : Spec.map (CommRingCat.ofHom (Spec.preimage (S.fromSpecResidueField x ≫ g)).hom) =
      S.fromSpecResidueField x ≫ g := Spec.map_preimage _
  refine hs _ _ (ker_preimage_fromSpecResidueField_comp g x) (p'.fiberToSpecResidueField x)
    (p'.fiberι x ≫ q) ?_ ?_
  · exact hφ.symm ▸ (IsPullback.of_hasPullback p' _).paste_horiz hq
  · rw [← AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_comp, h, map_zero]

/-- For a `k`-algebra `R` the scheme `X ×_k Spec R` is the base change of `X` to `R`. -/
private theorem isPullback_fst_chart {X : Scheme.{u}} (fX : X ⟶ Spec (.of k)) {R : Type u}
    [CommRing R] [Algebra k R] {b : Spec (.of R) ⟶ Spec (.of k)}
    (h : Spec.map (CommRingCat.ofHom (algebraMap k R)) = b) :
    IsPullback (pullback.fst fX b) ((Over.pullback (Over.mk b).hom).obj (Over.mk fX)).hom fX
      (Spec.map (CommRingCat.ofHom (algebraMap k R))) :=
  h.symm ▸ IsPullback.of_hasPullback fX b

/-- The projection `X ×_k T ⟶ T` is proper if `X` is proper over `k`. -/
private instance instIsProperPullbackObjHom {X : Scheme.{u}} (fX : X ⟶ Spec (.of k)) [IsProper fX]
    (T : Over (Spec (.of k))) : IsProper ((Over.pullback T.hom).obj (Over.mk fX)).hom :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback fX T.hom) inferInstance

section Families

attribute [local instance] AlgebraicGeometry.smoothOfRelativeDimension_one_of_isCurve

variable {X : Scheme.{u}} (fX : X ⟶ Spec (.of k)) [IsCurve k fX] [Smooth fX] [IsProper fX]

omit [Smooth fX] [IsProper fX] in
include fX in
/-- A curve is covered by two affine opens. -/
private theorem exists_affineCover : ∃ U : DCAG.TwoAffineCech.Cover.{u} → X.Opens,
    (⊤ : X.Opens) = ⨆ i, U i ∧ ∀ i, IsAffineOpen (U i) := by
  have : IsSeparated (terminal.from (Spec (.of k))) := inferInstance
  have : X.IsSeparated := ⟨terminal.comp_from fX ▸ inferInstance⟩
  have : IsNoetherian X := isNoetherian_of_locallyOfFiniteType (Y := Spec (.of k)) fX
  exact DCAG.TwoAffineCech.exists_cover_isAffineOpen X
    (IsCurve.topologicalKrullDim_eq_one (k := k) (f := fX)).le

/-! ### Uniqueness -/

omit [IsProper fX] in
/-- The fibre ranks of the class of `𝒪(D)` are the dimensions of the cohomology of `𝒪(D)` on the
fibres. -/
private theorem finrank_fibreCohomology_divisorSheaf {T : Over (Spec (.of k))} {d : ℕ}
    (D : DCAG.Hilbert.HilbertFamily (Over.mk fX) T d) (t : T.left) (n : ℕ) :
    Module.finrank (T.left.residueField t) (fibreCohomology
      ((Over.pullback T.hom).obj (Over.mk fX)).hom (divisorSheaf D.ideal) t n) =
        classFibreRank ((Over.pullback T.hom).obj (Over.mk fX)).hom D.picardClass t n :=
  (classFibreRank_picardClass _ _ (DCAG.Divisors.isInvertible_invertibleSheaf_picard D.ideal)
    t n).symm

/-- The base changes of two divisors `D₁` and `D₂` to a chart `g : Spec R ⟶ T` are equal if their
classes agree there and `𝒪(D₁)` has `H¹ = 0` and `dim H⁰ = 1` on every fibre. -/
private theorem baseChange_eq_of_chart {U : DCAG.TwoAffineCech.Cover.{u} → X.Opens}
    (hU : (⊤ : X.Opens) = ⨆ i, U i) (hUaff : ∀ i, IsAffineOpen (U i))
    {T : Scheme.{u}} (a : T ⟶ Spec (.of k)) {d : ℕ}
    (D₁ D₂ : DCAG.Hilbert.HilbertFamily (Over.mk fX) (Over.mk a) d)
    (h1 : ∀ t : T, classFibreRank ((Over.pullback (Over.mk a).hom).obj (Over.mk fX)).hom
      D₁.picardClass t 1 = 0)
    (h0 : ∀ t : T, classFibreRank ((Over.pullback (Over.mk a).hom).obj (Over.mk fX)).hom
      D₁.picardClass t 0 = 1)
    {R : Type u} [CommRing R] [Algebra k R] {b : Spec (.of R) ⟶ Spec (.of k)}
    (hb : Spec.map (CommRingCat.ofHom (algebraMap k R)) = b)
    (g : (Over.mk b : Over (Spec (.of k))) ⟶ Over.mk a)
    (h : DCAG.Picard.schemePullbackClass (DCAG.Hilbert.familyBaseChangeMap (Over.mk fX) g)
        D₂.picardClass =
      DCAG.Picard.schemePullbackClass (DCAG.Hilbert.familyBaseChangeMap (Over.mk fX) g)
        D₁.picardClass) :
    DCAG.Hilbert.baseChange (Over.mk fX) g D₁ = DCAG.Hilbert.baseChange (Over.mk fX) g D₂ := by
  have hrank (x : Spec (.of R)) (n : ℕ) := (finrank_fibreCohomology_divisorSheaf fX
    (DCAG.Hilbert.baseChange (Over.mk fX) g D₁) x n).trans
      ((congrArg (classFibreRank _ · x n) (D₁.picardClass_baseChange g).symm).trans
        (classFibreRank_schemePullbackClass _ _ _ _
          (DCAG.Hilbert.isPullback_familyBaseChangeMap (Over.mk fX) g) D₁.picardClass x n))
  rw [DCAG.Hilbert.HilbertFamily.picardClass_baseChange,
    DCAG.Hilbert.HilbertFamily.picardClass_baseChange] at h
  obtain ⟨e⟩ := (DCAG.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).1 h
  exact DCAG.Hilbert.HilbertFamily.ext <| eq_of_divisorSheaf_iso fX U hU hUaff _ _
    (isPullback_fst_chart fX hb) _ _
    (DCAG.Hilbert.baseChange (Over.mk fX) g D₁).isRelativeEffectiveCartierDivisor
    (DCAG.Hilbert.baseChange (Over.mk fX) g D₂).isRelativeEffectiveCartierDivisor e
    (fun x ↦ (hrank x 1).trans (h1 _)) fun x ↦ (hrank x 0).trans (h0 _)

/-- **Uniqueness of the divisor.** Let `D₁` and `D₂` be relative effective divisors of degree `d` on
`X_T` such that `𝒪(D₁)` has `H¹ = 0` and `dim H⁰ = 1` on every fibre. If the classes of `𝒪(D₁)` and
`𝒪(D₂)` differ by a class of `T`, then `D₁ = D₂`. -/
theorem eq_of_picardClass_eq_add {T : Scheme.{u}} (a : T ⟶ Spec (.of k)) {d : ℕ}
    (D₁ D₂ : DCAG.Hilbert.HilbertFamily (Over.mk fX) (Over.mk a) d)
    (N : DCAG.Picard.ofScheme T)
    (hcls : D₂.picardClass = D₁.picardClass +
      DCAG.Picard.schemePullbackClass ((Over.pullback (Over.mk a).hom).obj (Over.mk fX)).hom N)
    (h1 : ∀ t : T, Module.finrank (T.residueField t) (fibreCohomology
      ((Over.pullback (Over.mk a).hom).obj (Over.mk fX)).hom (divisorSheaf D₁.ideal) t 1) = 0)
    (h0 : ∀ t : T, Module.finrank (T.residueField t) (fibreCohomology
      ((Over.pullback (Over.mk a).hom).obj (Over.mk fX)).hom (divisorSheaf D₁.ideal) t 0) = 1) :
    D₁ = D₂ := by
  obtain ⟨U, hU, hUaff⟩ := exists_affineCover fX
  choose O hO hNO using DCAG.Picard.exists_mem_schemePullbackClass_eq_zero N
  choose R instR instA ι hι hιO htι hRk using fun t ↦ exists_chart a (O t) t (hO t)
  refine DCAG.Hilbert.hilbertFamily_ext_of_baseChange_eq (Over.mk fX)
    (fun t ↦ (Over.homMk (ι t) rfl : Over.mk (ι t ≫ a) ⟶ Over.mk a))
    (fun t ↦ have := hι t; inferInstanceAs (Flat (ι t))) (fun t ↦ ⟨t, htι t⟩) fun t ↦ ?_
  have hN : DCAG.Picard.schemePullbackClass (ι t) N = 0 := by
    rw [← IsOpenImmersion.lift_fac (O t).ι (ι t) ((hιO t).trans (O t).range_ι.superset),
      ← DCAG.Picard.schemePullbackClass_comp, hNO t]
    exact map_zero (DCAG.Picard.schemePullbackClassHom _)
  refine baseChange_eq_of_chart fX hU hUaff a D₁ D₂
    (fun t ↦ (finrank_fibreCohomology_divisorSheaf fX D₁ t 1).symm.trans (h1 t))
    (fun t ↦ (finrank_fibreCohomology_divisorSheaf fX D₁ t 0).symm.trans (h0 t)) (hRk t) _ ?_
  rw [hcls, DCAG.Picard.schemePullbackClass_add, DCAG.Picard.schemePullbackClass_comp,
    DCAG.Hilbert.familyBaseChangeMap_comp_hom, ← DCAG.Picard.schemePullbackClass_comp]
  exact add_eq_left.2 ((congrArg _ hN).trans (map_zero (DCAG.Picard.schemePullbackClassHom _)))

/-! ### Existence -/

/-- If the zero scheme `D` of a section of an invertible module `L` is an effective Cartier divisor,
then `𝒪(D)` and `L` have the same class. -/
private theorem picardClass_zeroScheme {Z : Scheme.{u}} (L : Z.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 L)
    [DCAG.SheafOfModules.IsInvertible Z.sheaf.obj Z.ringCatSheaf.property L] (s : Γ(L, ⊤))
    [IsEffectiveCartierDivisor (zeroScheme Z L s)] :
    DCAG.Divisors.picardClass (zeroScheme Z L s) =
      DCAG.SheafOfModules.picardClass Z.presheaf Z.ringCatSheaf.2 L hL := by
  have hs := DCAG.Divisors.sectionsOfTop_eval_top L s
  have hreg := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection Z L
    (DCAG.Divisors.sectionsOfTop L s)).1 (hs.symm ▸ inferInstance)
  have hinj := injective_smul_res_of_isRegularSection L _ hreg
  rw [hs] at hinj
  exact (DCAG.SheafOfModules.picardClass_eq_iff _ _ _ _ _ hL).2
    ⟨(invertibleSheafIsoZeroScheme L s hinj).symm⟩

variable [GeometricallyIrreducible fX]

/-- **The divisor of a section.** Let `L` be an invertible module on `X_T` with `H¹ = 0` and
`dim H⁰ = 1` on every fibre, and let `s` be a section of `L` that is nonzero on every fibre. Then
the class of `L` is that of `𝒪(D)` for a relative effective divisor `D` of degree `g`, the zero
scheme of `s`. -/
theorem exists_hilbertFamily_picardClass_eq_of_section (T : Over (Spec (.of k)))
    (L : ((Over.pullback T.hom).obj (Over.mk fX)).left.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible ((Over.pullback T.hom).obj (Over.mk fX)).left.presheaf
      ((Over.pullback T.hom).obj (Over.mk fX)).left.ringCatSheaf.2 L) (s : Γ(L, ⊤))
    (hs : ∀ t : T.left, pullbackGlobalSections
      (((Over.pullback T.hom).obj (Over.mk fX)).hom.fiberι t) L s ≠ 0)
    (h1 : ∀ t : T.left, Module.finrank (T.left.residueField t)
      (fibreCohomology ((Over.pullback T.hom).obj (Over.mk fX)).hom L t 1) = 0)
    (h0 : ∀ t : T.left, Module.finrank (T.left.residueField t)
      (fibreCohomology ((Over.pullback T.hom).obj (Over.mk fX)).hom L t 0) = 1) :
    ∃ D : DCAG.Hilbert.HilbertFamily (Over.mk fX) T (genus fX),
      D.picardClass = DCAG.SheafOfModules.picardClass _ _ L hL := by
  have hL' : DCAG.SheafOfModules.IsInvertible (pullback fX T.hom).sheaf.obj
      (pullback fX T.hom).ringCatSheaf.property L := hL
  have : DCAG.SheafOfModules.IsInvertible ((Over.pullback T.hom).obj (Over.mk fX)).left.sheaf.obj
      ((Over.pullback T.hom).obj (Over.mk fX)).left.ringCatSheaf.property L := hL'
  have hT : IsPullback (pullback.fst fX T.hom) ((Over.pullback T.hom).obj (Over.mk fX)).hom fX
      T.hom := IsPullback.of_hasPullback _ _
  have hD := isFiniteLocallyFreeOfRank_zeroScheme fX T.hom _ _ hT L s hs (genus fX) fun t ↦ by
    rw [h0, h1]
    push_cast
    ring
  have : IsEffectiveCartierDivisor (zeroScheme ((Over.pullback T.hom).obj (Over.mk fX)).left L s) :=
    (isRelativeEffectiveCartierDivisor_zeroScheme fX T.hom _ _ hT L s hs).1
  exact ⟨⟨zeroScheme _ L s, hD⟩, picardClass_zeroScheme L hL s⟩

/-- **Local existence of the divisor.** Let `x` be a Picard class of `X_T` with `H¹ = 0` and
`dim H⁰ = 1` on every fibre. Every point of `T` has an open neighbourhood `O` with a relative
effective divisor `D` of degree `g` on `X_O` such that the class of `𝒪(D)` is the restriction
of `x`. -/
theorem exists_hilbertFamily_picardClass_eq {T : Scheme.{u}} (a : T ⟶ Spec (.of k))
    (x : DCAG.Picard.ofScheme ((Over.pullback (Over.mk a).hom).obj (Over.mk fX)).left)
    (h1 : ∀ t : T, classFibreRank ((Over.pullback (Over.mk a).hom).obj (Over.mk fX)).hom x t 1 = 0)
    (h0 : ∀ t : T, classFibreRank ((Over.pullback (Over.mk a).hom).obj (Over.mk fX)).hom x t 0 = 1)
    (t₀ : T) :
    ∃ (O : T.Opens) (_ : t₀ ∈ O) (D : DCAG.Hilbert.HilbertFamily (Over.mk fX)
        (Over.mk (O.ι ≫ a)) (genus fX)),
      D.picardClass = DCAG.Picard.schemePullbackClass
        (DCAG.Hilbert.familyBaseChangeMap (Over.mk fX)
          (Over.homMk O.ι rfl : (Over.mk (O.ι ≫ a) : Over (Spec (.of k))) ⟶ Over.mk a)) x := by
  obtain ⟨U, hU, hUaff⟩ := exists_affineCover fX
  obtain ⟨R, _, _, ι, _, -, ⟨y, rfl⟩, hR⟩ := exists_chart a ⊤ t₀ trivial
  let g : (Over.mk (ι ≫ a) : Over (Spec (.of k))) ⟶ Over.mk a := Over.homMk ι rfl
  let z := DCAG.Picard.schemePullbackClass (DCAG.Hilbert.familyBaseChangeMap (Over.mk fX) g) x
  have hz (r : Spec (.of R)) (n : ℕ) := classFibreRank_schemePullbackClass _ _ _ _
    (DCAG.Hilbert.isPullback_familyBaseChangeMap (Over.mk fX) g) x r n
  obtain ⟨s, V, hV, hyV, hs⟩ := DCAG.TwoAffineCech.exists_section_ne_zero_on_fieldPoints
    fX U hU hUaff _ _ (isPullback_fst_chart fX hR) (rep z)
    (fun r ↦ (hz r 1).trans (h1 _)) (fun r ↦ (hz r 0).trans (h0 _)) y
  -- the image of the neighbourhood `V` of `y`
  let W : (Spec (.of R)).Opens := ⟨V, hV⟩
  let j : (ι ''ᵁ W : T.Opens).toScheme ⟶ Spec (.of R) := (ι.isoImage W).inv ≫ W.ι
  have hj : j ≫ ι = (ι ''ᵁ W).ι := (Category.assoc _ _ _).trans (ι.isoImage_inv_ι W)
  have hjV (w) : j w ∈ V := W.range_ι.subset ⟨(ι.isoImage W).inv w, rfl⟩
  let g' : (Over.mk ((ι ''ᵁ W).ι ≫ a) : Over (Spec (.of k))) ⟶ Over.mk (ι ≫ a) :=
    Over.homMk j ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ a) hj))
  have hg : g' ≫ g = Over.homMk (ι ''ᵁ W).ι rfl := Over.OverMorphism.ext hj
  let q := DCAG.Hilbert.familyBaseChangeMap (Over.mk fX) g'
  have hq := DCAG.Hilbert.isPullback_familyBaseChangeMap (Over.mk fX) g'
  have hL := DCAG.InvertiblePullback.isInvertibleModule_pullback q (rep z)
  obtain ⟨e⟩ := nonempty_rep_schemePullbackClass_iso q z
  have hrank (w) (n : ℕ) := (finrank_fibreCohomology_congr
    ((Over.pullback _).obj (Over.mk fX)).hom e w n).symm.trans
      ((classFibreRank_schemePullbackClass _ q _ _ hq z w n).trans (hz _ n))
  obtain ⟨D, hD⟩ := exists_hilbertFamily_picardClass_eq_of_section fX _ _ hL
    (pullbackGlobalSections q (rep z) s) (fun w ↦ pullbackGlobalSections_fiberι_ne_zero hq _ s w
      fun K _ φ hφ _ f r hr ↦ hs K φ (j w) (hjV w) hφ f r hr)
    (fun w ↦ (hrank w 1).trans (h1 _)) fun w ↦ (hrank w 0).trans (h0 _)
  refine ⟨ι ''ᵁ W, ⟨y, hyV, rfl⟩, D, hD.trans ?_⟩
  rw [← hg, DCAG.Hilbert.familyBaseChangeMap_comp, ← DCAG.Picard.schemePullbackClass_comp]
  exact ((DCAG.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).2 ⟨e.symm⟩).trans
    (DCAG.Picard.classOf_picardRepresentative _ _)

end Families

end DCAG.PicardCurve
