/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorAffineSpaceChartsRepresentable.lean
StacksFrontier/AlgebraicGeometry/Picard/HilbertAffineLine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, names, texts,
proofs.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.FieldTarget
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.AffineSpaceCharts
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.ChartAlgebra
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.FlatCover

/-!
# The charts of the Hilbert functor of an affine space are representable

Let $S$ be an affine scheme and $W_1, \dots, W_d$ polynomials over $R = \Gamma(S, \mathcal{O}_S)$ in
the variables $x_i$, $i \in n$. The subfunctor $F_W$ of the Hilbert functor
$\mathrm{Hilb}^d_{\mathbb{A}^n_S/S}$ is represented by the spectrum of the universal $R$-algebra
$R_{\mathrm{univ}}$ of `DCAG.Hilbert.ChartAlgebra.Univ`.

## Main definitions

* `DCAG.Hilbert.chartScheme`: the spectrum of $R_{\mathrm{univ}}$ over $S$.
* `DCAG.Hilbert.univFamily`: the universal family over it, the spectrum of an algebra
  $C_{\mathrm{univ}}$ that is free over $R_{\mathrm{univ}}$ on the $W_l$.

## Main results

* `DCAG.Hilbert.eq_of_isChart_of_coords`: a family over an affine scheme that satisfies the chart
  condition is determined by the coordinates of the monomials.
* `DCAG.Hilbert.chartSubfunctor_representableBy`: $F_W$ is representable.

## References

* [Stacks Project, Tag 0B99](https://stacks.math.columbia.edu/tag/0B99)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Hilbert

/-- The homomorphism of an isomorphism of schemes on global functions is bijective. -/
private theorem bijective_appTop_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    Function.Bijective f.appTop :=
  have : IsIso f.appTop := inferInstanceAs (IsIso (Scheme.Γ.map f.op))
  ConcreteCategory.bijective_of_isIso f.appTop

/-! ### Families that satisfy the chart condition -/

variable {S : Scheme.{u}} {n : Type u} {d : ℕ}

/-- The chart map is the linear map over `Γ(T, 𝒪_T)` with `e_l ↦ W_l|_Z`. -/
theorem chartMap_eq_linearCombination {T : Over S} (Z : HilbertFamily (affineSpaceOver S n) T d)
    (W : Fin d → MvPolynomial n Γ(S, ⊤)) (c : Fin d → Γ(T.left, ⊤)) :
    letI := Z.structural.appTop.hom.toAlgebra
    chartMap Z W c =
      Fintype.linearCombination Γ(T.left, ⊤)
        (fun l ↦ Z.toAmbient.appTop (polyFun S n (W l))) c := by
  let := Z.structural.appTop.hom.toAlgebra
  rw [Fintype.linearCombination_apply]
  exact Finset.sum_congr rfl fun l _ ↦ (Algebra.smul_def _ _).symm

/-- **The chart map of a family over an affine scheme that satisfies the chart condition is
injective.** -/
theorem IsChart.injective {T : Over S} [IsAffine T.left]
    {Z : HilbertFamily (affineSpaceOver S n) T d} {W : Fin d → MvPolynomial n Γ(S, ⊤)}
    (hZ : IsChart Z W) : Function.Injective (chartMap Z W) := by
  let := Z.structural.appTop.hom.toAlgebra
  have hlf : Module.IsFiniteLocallyFreeOfRank Γ(T.left, ⊤) Γ(Z.ideal.subscheme, ⊤) d :=
    (DCAG.Morphisms.isFiniteLocallyFreeOfRank_iff_module_of_isAffine Z.structural d
      rfl).mp inferInstance
  have heq : chartMap Z W = Fintype.linearCombination Γ(T.left, ⊤)
      (fun l ↦ Z.toAmbient.appTop (polyFun S n (W l))) :=
    funext (chartMap_eq_linearCombination Z W)
  have hs : Function.Surjective (Fintype.linearCombination Γ(T.left, ⊤)
      (fun l ↦ Z.toAmbient.appTop (polyFun S n (W l)))) := heq ▸ hZ
  rw [heq]
  exact (Module.bijective_of_surjective_of_isFiniteLocallyFreeOfRank hlf _ hs).1

/-- The chart map is linear over `Γ(T, 𝒪_T)`. -/
theorem chartMap_smul {T : Over S} (Z : HilbertFamily (affineSpaceOver S n) T d)
    (W : Fin d → MvPolynomial n Γ(S, ⊤)) (a : Γ(T.left, ⊤)) (c : Fin d → Γ(T.left, ⊤)) :
    chartMap Z W (a • c) = Z.structural.appTop a * chartMap Z W c := by
  simp [chartMap, Finset.mul_sum, mul_assoc]

/-- The chart map commutes with finite sums. -/
theorem chartMap_sum {T : Over S} (Z : HilbertFamily (affineSpaceOver S n) T d)
    (W : Fin d → MvPolynomial n Γ(S, ⊤)) {ι : Type*} (s : Finset ι)
    (c : ι → Fin d → Γ(T.left, ⊤)) :
    chartMap Z W (∑ i ∈ s, c i) = ∑ i ∈ s, chartMap Z W (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, chartMap_add, ih]

/-- The chart map sends `e_l` to `W_l|_Z`. -/
theorem chartMap_single {T : Over S} (Z : HilbertFamily (affineSpaceOver S n) T d)
    (W : Fin d → MvPolynomial n Γ(S, ⊤)) (l : Fin d) :
    chartMap Z W (Pi.single l 1) = Z.toAmbient.appTop (polyFun S n (W l)) := by
  classical
  rw [chartMap, Finset.sum_eq_single l (fun k _ hk ↦ by simp [hk])
    (by simp)]
  simp

/-- The global functions on `T` as an algebra over the global functions on `S`; reducible, since it
is an algebra structure. -/
abbrev algebraOver (T : Over S) : Algebra Γ(S, ⊤) Γ(T.left, ⊤) :=
  T.hom.appTop.hom.toAlgebra

/-- If the monomials `x^m` restrict to `∑_l v(m)_l W_l|_Z` on a family `Z`, then every polynomial
`P` restricts to `∑_l v(P)_l W_l|_Z`. -/
theorem toAmbient_polyFun_eq_chartMap {T : Over S} (Z : HilbertFamily (affineSpaceOver S n) T d)
    (W : Fin d → MvPolynomial n Γ(S, ⊤)) {v : (n →₀ ℕ) → Fin d → Γ(T.left, ⊤)}
    (hv : ∀ m, Z.toAmbient.appTop (monomialFun S n m) = chartMap Z W (v m))
    (P : MvPolynomial n Γ(S, ⊤)) :
    letI := algebraOver T
    Z.toAmbient.appTop (polyFun S n P) = chartMap Z W (ChartAlgebra.coordMap v P) := by
  let := algebraOver T
  induction P using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [polyFun_monomial, map_mul, toAmbient_appTop_over, hv, ChartAlgebra.coordMap_monomial]
    exact (chartMap_smul Z W _ _).symm
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, chartMap_add]

/-- **The coordinates of the monomials in a family that satisfies the chart condition satisfy the
equations of a chart.** -/
theorem isDatum_of_isChart {T : Over S} [IsAffine T.left]
    {Z : HilbertFamily (affineSpaceOver S n) T d} {W : Fin d → MvPolynomial n Γ(S, ⊤)}
    (hZ : IsChart Z W) {v : (n →₀ ℕ) → Fin d → Γ(T.left, ⊤)}
    (hv : ∀ m, Z.toAmbient.appTop (monomialFun S n m) = chartMap Z W (v m)) :
    letI := algebraOver T
    ChartAlgebra.IsDatum W v := by
  let := algebraOver T
  refine ⟨fun l ↦ hZ.injective ?_, fun m m' ↦ hZ.injective ?_⟩
  · rw [← toAmbient_polyFun_eq_chartMap Z W hv, chartMap_single]
  · rw [← hv, chartMap_sum]
    simp only [chartMap_smul, ← toAmbient_polyFun_eq_chartMap Z W hv]
    have hmul : monomialFun S n (m + m') = monomialFun S n m * monomialFun S n m' := by
      rw [monomialFun, monomialFun, monomialFun, ← map_mul, MvPolynomial.monomial_mul_monomial,
        one_mul]
    rw [hmul, map_mul, hv m', chartMap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, map_mul, ← mul_assoc, mul_comm (Z.toAmbient.appTop (monomialFun S n m)),
      mul_assoc, monomialFun]

/-- **A family over an affine scheme that satisfies the chart condition is determined by the
coordinates of the monomials.** -/
theorem eq_of_isChart_of_coords [IsAffine S] {T : Over S} [IsAffine T.left]
    {Z Z' : HilbertFamily (affineSpaceOver S n) T d} {W : Fin d → MvPolynomial n Γ(S, ⊤)}
    (hZ : IsChart Z W) (hZ' : IsChart Z' W) (v : (n →₀ ℕ) → Fin d → Γ(T.left, ⊤))
    (hv : ∀ m, Z.toAmbient.appTop (monomialFun S n m) = chartMap Z W (v m))
    (hv' : ∀ m, Z'.toAmbient.appTop (monomialFun S n m) = chartMap Z' W (v m)) : Z = Z' := by
  let := algebraOver T
  have : IsAffineHom (affineSpaceOver S n).hom := inferInstanceAs (IsAffineHom (𝔸(n; S) ↘ S))
  have : IsAffine ((Over.pullback T.hom).obj (affineSpaceOver S n)).left :=
    inferInstanceAs (IsAffine (pullback _ _))
  have key (s : Γ(((Over.pullback T.hom).obj (affineSpaceOver S n)).left, ⊤)) :
      ∃ c, Z.ideal.subschemeι.appTop s = chartMap Z W c ∧
        Z'.ideal.subschemeι.appTop s = chartMap Z' W c := by
    induction s using appTop_induction with
    | mul c P =>
      refine ⟨c • ChartAlgebra.coordMap v P, ?_, ?_⟩ <;>
        rw [subschemeι_appTop_mul, chartMap_smul, ← toAmbient_polyFun_eq_chartMap _ W ‹_›]
    | zero => exact ⟨0, by rw [map_zero, chartMap_zero], by rw [map_zero, chartMap_zero]⟩
    | add x y hx hy =>
      obtain ⟨cx, hx, hx'⟩ := hx
      obtain ⟨cy, hy, hy'⟩ := hy
      exact ⟨cx + cy, by rw [map_add, hx, hy, chartMap_add],
        by rw [map_add, hx', hy', chartMap_add]⟩
  refine HilbertFamily.ext ?_
  rw [← Z.ideal.ker_subschemeι, ← Z'.ideal.ker_subschemeι, Scheme.ker_of_isAffine,
    Scheme.ker_of_isAffine]
  congr 1
  ext s
  obtain ⟨c, hc, hc'⟩ := key s
  rw [RingHom.mem_ker, RingHom.mem_ker]
  change Z.ideal.subschemeι.appTop s = 0 ↔ Z'.ideal.subschemeι.appTop s = 0
  rw [hc, hc', ← chartMap_zero Z W, ← chartMap_zero Z' W, hZ.injective.eq_iff,
    hZ'.injective.eq_iff]

/-! ### The universal family -/

section Universal

variable (S) [IsAffine S] (n) (d) (W : Fin d → MvPolynomial n Γ(S, ⊤))

/-- The inverse image of `r ∈ Γ(S, 𝒪_S)` on `Spec Γ(S, 𝒪_S)` is the global function of `r`. -/
theorem isoSpec_inv_appTop_apply (r : Γ(S, ⊤)) :
    S.isoSpec.inv.appTop r = (Scheme.ΓSpecIso Γ(S, ⊤)).inv r := by
  have h' := congrArg (fun φ ↦ φ.appTop.hom r) S.isoSpec.hom_inv_id
  simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply,
    Scheme.Hom.id_appTop, CommRingCat.hom_id, RingHom.id_apply, Scheme.isoSpec_hom,
    Scheme.toSpecΓ_appTop] at h'
  calc S.isoSpec.inv.appTop r
      = (Scheme.ΓSpecIso Γ(S, ⊤)).inv ((Scheme.ΓSpecIso Γ(S, ⊤)).hom
          (S.isoSpec.inv.appTop r)) := (Iso.hom_inv_id_apply _ _).symm
    _ = (Scheme.ΓSpecIso Γ(S, ⊤)).inv r := congrArg _ h'

/-- The morphism `Spec φ` maps the global function of `x` to that of `φ(x)`. -/
private theorem appTop_specMap_ΓSpecIso_inv {A B : CommRingCat.{u}} (φ : A ⟶ B) (x : A) :
    (Spec.map φ).appTop ((Scheme.ΓSpecIso A).inv x) = (Scheme.ΓSpecIso B).inv (φ x) :=
  (congrArg (fun ψ ↦ ψ.hom x) (Scheme.ΓSpecIso_inv_naturality φ)).symm

/-- The universal algebra `R_univ` of the chart of `W` over `Γ(S, 𝒪_S)`; reducible, since it is
`ChartAlgebra.Univ`. -/
abbrev UnivRing : Type u := ChartAlgebra.Univ W

/-- The universal quotient algebra `C_univ` of `R_univ[x]`, free over `R_univ` on the `W_l`. -/
def UnivQuot : Type u := ChartAlgebra.Quot (B := ChartAlgebra.Univ W)
  (ChartAlgebra.isDatum_univVec W)

/-- The ring structure on `C_univ`. -/
instance instCommRingUnivQuot : CommRing (UnivQuot S n d W) :=
  inferInstanceAs (CommRing (ChartAlgebra.Quot (ChartAlgebra.isDatum_univVec W)))

/-- The `R_univ`-algebra structure on `C_univ`. -/
instance instAlgebraUnivQuot : Algebra (UnivRing S n d W) (UnivQuot S n d W) :=
  inferInstanceAs (Algebra (ChartAlgebra.Univ W)
    (ChartAlgebra.Quot (ChartAlgebra.isDatum_univVec W)))

/-- The universal elements `v(m)` of `R_univ^d`. -/
def univVec : (n →₀ ℕ) → Fin d → UnivRing S n d W := ChartAlgebra.univVec W

/-- The quotient map `R_univ[x] → C_univ`. -/
def univMk : MvPolynomial n (UnivRing S n d W) →+* UnivQuot S n d W :=
  Ideal.Quotient.mk (ChartAlgebra.kerIdeal (ChartAlgebra.isDatum_univVec W))

omit [IsAffine S] in
/-- The quotient map `R_univ[x] → C_univ` is surjective. -/
theorem univMk_surjective : Function.Surjective (univMk S n d W) :=
  Ideal.Quotient.mk_surjective

omit [IsAffine S] in
/-- The quotient map `R_univ[x] → C_univ` is a map of `R_univ`-algebras. -/
theorem univMk_C (u : UnivRing S n d W) :
    univMk S n d W (MvPolynomial.C u) = algebraMap (UnivRing S n d W) (UnivQuot S n d W) u :=
  rfl

/-- The basis of `C_univ` over `R_univ` given by the `W_l`. -/
def univBasis : Module.Basis (Fin d) (UnivRing S n d W) (UnivQuot S n d W) :=
  ChartAlgebra.basis (B := ChartAlgebra.Univ W) (ChartAlgebra.isDatum_univVec W)

omit [IsAffine S] in
/-- In `C_univ` one has `x^m = ∑_l v(m)_l W_l`. -/
theorem univMk_monomial (m : n →₀ ℕ) :
    univMk S n d W (MvPolynomial.monomial m 1) =
      ∑ l, algebraMap (UnivRing S n d W) (UnivQuot S n d W) (univVec S n d W m l) *
        univMk S n d W (MvPolynomial.map (algebraMap Γ(S, ⊤) (UnivRing S n d W)) (W l)) := by
  have := ChartAlgebra.mk_eq_sum (B := ChartAlgebra.Univ W) (ChartAlgebra.isDatum_univVec W)
    (MvPolynomial.monomial m 1)
  rw [ChartAlgebra.coordMap'_monomial, one_smul] at this
  simp only [Algebra.smul_def] at this
  exact this

/-- **The scheme that represents `F_W`**: the spectrum of `R_univ` over `S`; reducible, since it is
`Over.mk`. -/
abbrev chartScheme : Over S :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) (UnivRing S n d W))) ≫ S.isoSpec.inv)

/-- `chartScheme S n d W` is affine. -/
instance instIsAffineChartScheme : IsAffine (chartScheme S n d W).left :=
  inferInstanceAs (IsAffine (Spec _))

/-- The inverse image of `r ∈ Γ(S, 𝒪_S)` on `Spec R_univ` is the global function of `r`. -/
theorem chartScheme_hom_appTop (r : Γ(S, ⊤)) :
    (chartScheme S n d W).hom.appTop r =
      (Scheme.ΓSpecIso (.of (UnivRing S n d W))).inv (algebraMap Γ(S, ⊤) _ r) := by
  change (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) (UnivRing S n d W))) ≫
    S.isoSpec.inv).appTop r = _
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, isoSpec_inv_appTop_apply]
  exact appTop_specMap_ΓSpecIso_inv _ _

/-- The morphism `Spec C_univ ⟶ Spec R_univ`. -/
def univStructure : Spec (.of (UnivQuot S n d W)) ⟶ (chartScheme S n d W).left :=
  Spec.map (CommRingCat.ofHom (algebraMap (UnivRing S n d W) (UnivQuot S n d W)))

/-- The inverse image of the global function of `x ∈ R_univ` on `Spec C_univ` is that of `x`. -/
theorem univStructure_appTop (x : UnivRing S n d W) :
    (univStructure S n d W).appTop ((Scheme.ΓSpecIso (.of (UnivRing S n d W))).inv x) =
      (Scheme.ΓSpecIso (.of (UnivQuot S n d W))).inv
        (algebraMap (UnivRing S n d W) (UnivQuot S n d W) x) :=
  appTop_specMap_ΓSpecIso_inv (CommRingCat.ofHom (algebraMap (UnivRing S n d W) _)) x

/-- The variables as global functions on `Spec C_univ`. -/
def univCoords (i : n) : Γ(Spec (.of (UnivQuot S n d W)), ⊤) :=
  (Scheme.ΓSpecIso (.of (UnivQuot S n d W))).inv (univMk S n d W (MvPolynomial.X i))

/-- The morphism `Spec C_univ ⟶ 𝔸(n; S)`. -/
def univAmbient : Spec (.of (UnivQuot S n d W)) ⟶ 𝔸(n; S) :=
  AffineSpace.homOfVector (univStructure S n d W ≫ (chartScheme S n d W).hom) (univCoords S n d W)

/-- The inverse image of a polynomial on `Spec C_univ` is the global function of its class in
`C_univ`. -/
theorem univAmbient_appTop_polyFun (P : MvPolynomial n Γ(S, ⊤)) :
    (univAmbient S n d W).appTop (polyFun S n P) =
      (Scheme.ΓSpecIso (.of (UnivQuot S n d W))).inv
        (univMk S n d W (MvPolynomial.map (algebraMap Γ(S, ⊤) (UnivRing S n d W)) P)) := by
  have hC (r : Γ(S, ⊤)) : (univAmbient S n d W).appTop ((𝔸(n; S) ↘ S).appTop r) =
      (Scheme.ΓSpecIso (.of (UnivQuot S n d W))).inv (algebraMap (UnivRing S n d W)
        (UnivQuot S n d W) (algebraMap Γ(S, ⊤) (UnivRing S n d W) r)) := by
    rw [univAmbient, Scheme.appTop_apply_of_comp_eq (AffineSpace.homOfVector_over
      (univStructure S n d W ≫ (chartScheme S n d W).hom) (univCoords S n d W)),
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply, chartScheme_hom_appTop,
      univStructure_appTop]
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [polyFun, MvPolynomial.eval₂Hom_C, hC, MvPolynomial.map_C, univMk_C]
  | add P Q hP hQ =>
    rw [map_add, map_add, hP, hQ, map_add (MvPolynomial.map _), map_add, map_add]
  | mul_X P i hP =>
    rw [map_mul, map_mul, hP, map_mul, MvPolynomial.map_X, map_mul, map_mul]
    congr 1
    rw [polyFun, MvPolynomial.eval₂Hom_X', univAmbient, AffineSpace.homOfVector_appTop_coord,
      univCoords]

/-- The scheme `𝔸(n; S) ×_S Spec R_univ`; reducible, since it is a fibre product. -/
abbrev univAmbientSpace : Scheme.{u} :=
  ((Over.pullback (chartScheme S n d W).hom).obj (affineSpaceOver S n)).left

/-- The morphism `Spec C_univ ⟶ 𝔸(n; S) ×_S Spec R_univ`. -/
def univImmersion : Spec (.of (UnivQuot S n d W)) ⟶ univAmbientSpace S n d W :=
  pullback.lift (univAmbient S n d W) (univStructure S n d W) (AffineSpace.homOfVector_over _ _)

/-- `univImmersion` lies over `𝔸(n; S)`. -/
theorem univImmersion_fst :
    univImmersion S n d W ≫ familyProjection _ _ = univAmbient S n d W :=
  pullback.lift_fst _ _ _

/-- `univImmersion` lies over `Spec R_univ`. -/
theorem univImmersion_snd : univImmersion S n d W ≫
    ((Over.pullback (chartScheme S n d W).hom).obj (affineSpaceOver S n)).hom =
      univStructure S n d W :=
  pullback.lift_snd _ _ _

/-- `Spec C_univ` is a closed subscheme of `𝔸(n; S) ×_S Spec R_univ`. -/
instance isClosedImmersion_univImmersion : IsClosedImmersion (univImmersion S n d W) := by
  have : IsAffineHom (affineSpaceOver S n).hom := inferInstanceAs (IsAffineHom (𝔸(n; S) ↘ S))
  have : IsAffine (univAmbientSpace S n d W) := inferInstanceAs (IsAffine (pullback _ _))
  refine IsClosedImmersion.of_surjective_of_isAffine _ ?_
  have hmem (c : UnivQuot S n d W) : (Scheme.ΓSpecIso (.of (UnivQuot S n d W))).inv c ∈
      (univImmersion S n d W).appTop.hom.range := by
    obtain ⟨p, rfl⟩ := univMk_surjective S n d W c
    induction p using MvPolynomial.induction_on with
    | C u =>
      refine ⟨((Over.pullback (chartScheme S n d W).hom).obj (affineSpaceOver S n)).hom.appTop
        ((Scheme.ΓSpecIso (.of (UnivRing S n d W))).inv u), ?_⟩
      rw [univMk_C, ← univStructure_appTop]
      exact Scheme.appTop_apply_of_comp_eq (univImmersion_snd S n d W) _
    | add p q hp hq =>
      rw [map_add, map_add]
      exact (univImmersion S n d W).appTop.hom.range.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul]
      refine (univImmersion S n d W).appTop.hom.range.mul_mem hp
        ⟨(familyProjection _ _).appTop (AffineSpace.coord S i), ?_⟩
      refine (Scheme.appTop_apply_of_comp_eq (univImmersion_fst S n d W) _).trans ?_
      rw [univAmbient, AffineSpace.homOfVector_appTop_coord, univCoords]
  intro y
  obtain ⟨c, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso
    (.of (UnivQuot S n d W))).inv).2 y
  exact hmem c

/-- `Spec C_univ` is finite locally free of rank `d` over `Spec R_univ`. -/
theorem isFiniteLocallyFreeOfRank_univStructure :
    DCAG.Morphisms.IsFiniteLocallyFreeOfRank (univStructure S n d W) d :=
  (DCAG.Morphisms.isFiniteLocallyFreeOfRank_specMap_iff_module _ _ d).mpr
    (Module.isFiniteLocallyFreeOfRank_of_basis (univBasis S n d W))

/-- **The universal family** over `chartScheme S n d W`: the closed subscheme `Spec C_univ` of
`𝔸(n; S) ×_S Spec R_univ`. -/
def univFamily : HilbertFamily (affineSpaceOver S n) (chartScheme S n d W) d where
  ideal := (univImmersion S n d W).ker
  isFiniteLocallyFreeOfRank := by
    have hfac : (univImmersion S n d W).ker.subschemeι ≫
        ((Over.pullback (chartScheme S n d W).hom).obj (affineSpaceOver S n)).hom =
          (asIso (univImmersion S n d W).toImage).symm.hom ≫ univStructure S n d W := by
      rw [← univImmersion_snd, Iso.symm_hom, asIso_inv, IsIso.eq_inv_comp, ← Category.assoc]
      exact congrArg (· ≫ _) (Scheme.Hom.toImage_imageι _)
    rw [hfac]
    exact DCAG.Morphisms.isFiniteLocallyFreeOfRank_precomp _ _
      (isFiniteLocallyFreeOfRank_univStructure S n d W)

end Universal

/-! ### The chart condition for the universal family -/

section UniversalChart

variable (S) [IsAffine S] (n) (d) (W : Fin d → MvPolynomial n Γ(S, ⊤))

/-- The universal elements `v(m)`, with global functions on `Spec R_univ` as coordinates. -/
def univCoordFun (m : n →₀ ℕ) (l : Fin d) : Γ((chartScheme S n d W).left, ⊤) :=
  (Scheme.ΓSpecIso (.of (UnivRing S n d W))).inv (univVec S n d W m l)

/-- The morphism from `Spec C_univ` to the closed subscheme of the universal family; reducible,
since it is `Scheme.Hom.toImage`. -/
abbrev univIso : Spec (.of (UnivQuot S n d W)) ⟶ (univFamily S n d W).ideal.subscheme :=
  (univImmersion S n d W).toImage

/-- `univIso` is an isomorphism. -/
instance instIsIsoUnivIso : IsIso (univIso S n d W) :=
  inferInstanceAs (IsIso (univImmersion S n d W).toImage)

/-- `univIso` lies over `Spec R_univ`. -/
theorem univIso_structural :
    univIso S n d W ≫ (univFamily S n d W).structural = univStructure S n d W := by
  rw [HilbertFamily.structural, ← Category.assoc]
  exact (congrArg (· ≫ _) (Scheme.Hom.toImage_imageι _)).trans (univImmersion_snd S n d W)

/-- `univIso` lies over `𝔸(n; S)`. -/
theorem univIso_toAmbient :
    univIso S n d W ≫ (univFamily S n d W).toAmbient = univAmbient S n d W := by
  rw [HilbertFamily.toAmbient, ← Category.assoc]
  exact (congrArg (· ≫ _) (Scheme.Hom.toImage_imageι _)).trans (univImmersion_fst S n d W)

/-- `univIso` is compatible with the inverse images of functions on `𝔸(n; S)`. -/
private theorem univIso_appTop_toAmbient_appTop (x : Γ(𝔸(n; S), ⊤)) :
    (univIso S n d W).appTop ((univFamily S n d W).toAmbient.appTop x) =
      (univAmbient S n d W).appTop x :=
  Scheme.appTop_apply_of_comp_eq (univIso_toAmbient S n d W) x

/-- The chart map of the universal family sends `c` to the global function of `∑_l c_l W_l ∈
C_univ`. -/
theorem univIso_appTop_chartMap (c : Fin d → UnivRing S n d W) :
    (univIso S n d W).appTop (chartMap (univFamily S n d W) W
      (fun l ↦ (Scheme.ΓSpecIso (.of (UnivRing S n d W))).inv (c l))) =
      (Scheme.ΓSpecIso (.of (UnivQuot S n d W))).inv (∑ l, algebraMap _ (UnivQuot S n d W) (c l) *
        univMk S n d W (MvPolynomial.map (algebraMap Γ(S, ⊤) (UnivRing S n d W)) (W l))) := by
  simp only [chartMap, map_sum, map_mul, univIso_appTop_toAmbient_appTop,
    univAmbient_appTop_polyFun]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Scheme.appTop_apply_of_comp_eq (univIso_structural S n d W), univStructure_appTop]

/-- **The universal family satisfies the chart condition.** -/
theorem isChart_univFamily : IsChart (univFamily S n d W) W := by
  intro y
  obtain ⟨b, hb⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso
    (.of (UnivQuot S n d W))).inv).2 ((univIso S n d W).appTop y)
  refine ⟨fun l ↦ (Scheme.ΓSpecIso (.of (UnivRing S n d W))).inv
    ((univBasis S n d W).repr b l), (bijective_appTop_of_isIso (univIso S n d W)).1 ?_⟩
  rw [univIso_appTop_chartMap, ← hb]
  congr 1
  conv_rhs => rw [← (univBasis S n d W).sum_repr b]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Algebra.smul_def]
  congr 1
  exact (ChartAlgebra.basis_apply (B := ChartAlgebra.Univ W) _ l).symm

/-- The monomial `x^m` restricts to `∑_l v(m)_l W_l` on the universal family. -/
theorem univFamily_monomial (m : n →₀ ℕ) :
    (univFamily S n d W).toAmbient.appTop (monomialFun S n m) =
      chartMap (univFamily S n d W) W (univCoordFun S n d W m) := by
  refine (bijective_appTop_of_isIso (univIso S n d W)).1 ?_
  rw [univIso_appTop_toAmbient_appTop, show univCoordFun S n d W m = fun l ↦
    (Scheme.ΓSpecIso (.of (UnivRing S n d W))).inv (univVec S n d W m l) from rfl,
    univIso_appTop_chartMap, monomialFun,
    univAmbient_appTop_polyFun,
    MvPolynomial.map_monomial, map_one, univMk_monomial]

end UniversalChart

/-! ### Morphisms from affine schemes -/

section Classify

variable [IsAffine S] {W : Fin d → MvPolynomial n Γ(S, ⊤)}

/-- The universal family lies in `F_W`. -/
theorem univFamily_mem :
    univFamily S n d W ∈ (chartSubfunctor S n d W).obj (Opposite.op (chartScheme S n d W)) :=
  fun _ h _ _ ↦ (isChart_univFamily S n d W).baseChange h

/-- The monomial `x^m` restricts to `∑_l f^*(v(m)_l) W_l` on the base change of the universal family
along `f`. -/
theorem baseChange_univFamily_monomial {T : Over S} (f : T ⟶ chartScheme S n d W)
    (m : n →₀ ℕ) :
    (baseChange _ f (univFamily S n d W)).toAmbient.appTop (monomialFun S n m) =
      chartMap (baseChange _ f (univFamily S n d W)) W
        (fun l ↦ f.left.appTop (univCoordFun S n d W m l)) := by
  rw [← baseChangeMap_appTop_chartMap, ← univFamily_monomial, baseChangeMap_appTop_toAmbient]

/-- The homomorphism `R_univ → Γ(T, 𝒪_T)` of a morphism `T ⟶ Spec R_univ`. -/
def classify {T : Over S} (f : T ⟶ chartScheme S n d W) : UnivRing S n d W →+* Γ(T.left, ⊤) :=
  f.left.appTop.hom.comp (Scheme.ΓSpecIso (.of (UnivRing S n d W))).inv.hom

/-- The homomorphism of a morphism over `S` is a homomorphism of `Γ(S, 𝒪_S)`-algebras. -/
theorem classify_algebraMap {T : Over S} (f : T ⟶ chartScheme S n d W) (r : Γ(S, ⊤)) :
    classify f (algebraMap Γ(S, ⊤) _ r) = T.hom.appTop r := by
  exact (congrArg f.left.appTop.hom (chartScheme_hom_appTop S n d W r).symm).trans
    (Scheme.appTop_apply_of_comp_eq (Over.w f) r)

/-- `classify` as a homomorphism of `Γ(S, 𝒪_S)`-algebras. -/
def classifyₐ {T : Over S} (f : T ⟶ chartScheme S n d W) :
    letI := algebraOver T
    UnivRing S n d W →ₐ[Γ(S, ⊤)] Γ(T.left, ⊤) :=
  letI := algebraOver T
  { classify f with commutes' := classify_algebraMap f }

/-- Two morphisms `T ⟶ Spec R_univ` over `S` are equal if their homomorphisms agree on the `v(m)_l`.
-/
theorem eq_of_classify_eq {T : Over S} {f f' : T ⟶ chartScheme S n d W}
    (h : ∀ m l, classify f (univVec S n d W m l) = classify f' (univVec S n d W m l)) :
    f = f' := by
  let := algebraOver T
  have h' : classifyₐ f = classifyₐ f' := ChartAlgebra.algHom_ext W h
  refine Over.OverMorphism.ext (ext_of_isAffine ?_)
  ext x
  obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (.of (UnivRing S n d W))).inv).2 x
  exact congrArg (fun φ : UnivRing S n d W →ₐ[Γ(S, ⊤)] Γ(T.left, ⊤) ↦ φ y) h'

/-- The morphism `T ⟶ Spec R_univ` over `S` of a homomorphism `R_univ → Γ(T, 𝒪_T)` over
`Γ(S, 𝒪_S)`. -/
def ofClassify {T : Over S} (φ : UnivRing S n d W →+* Γ(T.left, ⊤))
    (hφ : ∀ r, φ (algebraMap Γ(S, ⊤) _ r) = T.hom.appTop r) : T ⟶ chartScheme S n d W :=
  Over.homMk (T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) (by
    refine ext_of_isAffine ?_
    ext r
    change (T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) ≫
      (chartScheme S n d W).hom).appTop r = T.hom.appTop r
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply, chartScheme_hom_appTop]
    have := congrArg (fun ψ ↦ ψ.hom (algebraMap Γ(S, ⊤) (UnivRing S n d W) r))
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at this
    rw [← this, Scheme.toSpecΓ_appTop]
    exact (Iso.inv_hom_id_apply (Scheme.ΓSpecIso Γ(T.left, ⊤)) _).trans (hφ r))

/-- The homomorphism of `ofClassify φ hφ` is `φ`. -/
theorem classify_ofClassify {T : Over S} (φ : UnivRing S n d W →+* Γ(T.left, ⊤))
    (hφ : ∀ r, φ (algebraMap Γ(S, ⊤) _ r) = T.hom.appTop r) (x : UnivRing S n d W) :
    classify (ofClassify φ hφ) x = φ x := by
  change (T.left.toSpecΓ ≫ Spec.map _).appTop
    ((Scheme.ΓSpecIso (.of (UnivRing S n d W))).inv x) = _
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, appTop_specMap_ΓSpecIso_inv,
    Scheme.toSpecΓ_appTop]
  exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso Γ(T.left, ⊤)) _

/-- Two morphisms from an affine scheme to `Spec R_univ` are equal if the base changes of the
universal family along them are. -/
theorem eq_of_baseChange_univFamily_eq {T : Over S} [IsAffine T.left]
    {f f' : T ⟶ chartScheme S n d W}
    (h : baseChange _ f (univFamily S n d W) = baseChange _ f' (univFamily S n d W)) : f = f' := by
  have hchart : IsChart (baseChange _ f (univFamily S n d W)) W :=
    isChart_of_mem_chartSubfunctor ((chartSubfunctor S n d W).map f.op univFamily_mem)
  refine eq_of_classify_eq fun m l ↦ ?_
  have e := baseChange_univFamily_monomial f' m
  rw [← h, baseChange_univFamily_monomial f m] at e
  exact congrFun (hchart.injective e) l

/-- Every family in `F_W(T)`, for `T` affine, is a base change of the universal family. -/
theorem exists_baseChange_univFamily_eq {T : Over S} [IsAffine T.left]
    {Z : HilbertFamily (affineSpaceOver S n) T d}
    (hZ : Z ∈ (chartSubfunctor S n d W).obj (Opposite.op T)) :
    ∃ f : T ⟶ chartScheme S n d W, baseChange _ f (univFamily S n d W) = Z := by
  let := algebraOver T
  have hchart := isChart_of_mem_chartSubfunctor hZ
  have hsurj : ∀ m, ∃ c : Fin d → Γ(T.left, ⊤),
      chartMap Z W c = Z.toAmbient.appTop (monomialFun S n m) :=
    fun m ↦ hchart _
  choose v hv using hsurj
  have hdat : ChartAlgebra.IsDatum W v := isDatum_of_isChart hchart fun m ↦ (hv m).symm
  let φ := ChartAlgebra.lift W v hdat
  let f := ofClassify (S := S) (n := n) (d := d) (W := W) φ.toRingHom φ.commutes
  refine ⟨f, ?_⟩
  have hchart' : IsChart (baseChange _ f (univFamily S n d W)) W :=
    isChart_of_mem_chartSubfunctor ((chartSubfunctor S n d W).map f.op univFamily_mem)
  refine eq_of_isChart_of_coords hchart' hchart v (fun m ↦ ?_) fun m ↦ (hv m).symm
  rw [baseChange_univFamily_monomial]
  congr 1
  funext l
  change classify f (univVec S n d W m l) = v m l
  rw [classify_ofClassify]
  exact ChartAlgebra.lift_univVec W v hdat m l

end Classify

/-! ### Representability -/

section Represent

variable [IsAffine S] {W : Fin d → MvPolynomial n Γ(S, ⊤)}

/-- The members of the affine open covering of `T`, as schemes over `S`; reducible, since it is
`Over.mk`. -/
abbrev coverOver (T : Over S) (j : T.left.affineCover.I₀) : Over S :=
  Over.mk (T.left.affineCover.f j ≫ T.hom)

/-- The inclusion of a member of the affine open covering, as a morphism over `S`; reducible, since
it is `Over.homMk`. -/
abbrev coverHom (T : Over S) (j : T.left.affineCover.I₀) : coverOver T j ⟶ T :=
  Over.homMk (T.left.affineCover.f j) rfl

/-- The members of the affine open covering are affine. -/
instance instIsAffineCoverOver (T : Over S) (j : T.left.affineCover.I₀) :
    IsAffine (coverOver T j).left :=
  inferInstanceAs (IsAffine (T.left.affineCover.X j))

/-- **Two morphisms to `Spec R_univ` are equal if the base changes of the universal family along
them are.** -/
theorem eq_of_baseChange_univFamily_eq' {T : Over S} {f f' : T ⟶ chartScheme S n d W}
    (h : baseChange _ f (univFamily S n d W) = baseChange _ f' (univFamily S n d W)) :
    f = f' := by
  refine Over.OverMorphism.ext (T.left.affineCover.hom_ext _ _ fun j ↦ ?_)
  exact congrArg CommaMorphism.left (eq_of_baseChange_univFamily_eq
    (f := coverHom T j ≫ f) (f' := coverHom T j ≫ f') (by rw [baseChange_comp, baseChange_comp, h]))

/-- Morphisms to `Spec R_univ` from the members of the affine open covering of `T` that give the
restrictions of a family over `T` agree on the overlaps. -/
private theorem fst_comp_left_eq_snd_comp_left {T : Over S}
    {Z : HilbertFamily (affineSpaceOver S n) T d}
    {f : ∀ j, coverOver T j ⟶ chartScheme S n d W}
    (hf : ∀ j, baseChange _ (f j) (univFamily S n d W) = baseChange _ (coverHom T j) Z)
    (j k : T.left.affineCover.I₀) :
    pullback.fst (T.left.affineCover.f j) (T.left.affineCover.f k) ≫ (f j).left =
      pullback.snd (T.left.affineCover.f j) (T.left.affineCover.f k) ≫ (f k).left := by
  let 𝒰 := T.left.affineCover
  let P : Over S := Over.mk (pullback.fst (𝒰.f j) (𝒰.f k) ≫ 𝒰.f j ≫ T.hom)
  let p₁ : P ⟶ coverOver T j := Over.homMk (pullback.fst _ _) rfl
  let p₂ : P ⟶ coverOver T k := Over.homMk (pullback.snd _ _) (by
    change pullback.snd (𝒰.f j) (𝒰.f k) ≫ 𝒰.f k ≫ T.hom =
      pullback.fst (𝒰.f j) (𝒰.f k) ≫ 𝒰.f j ≫ T.hom
    rw [pullback.condition_assoc])
  have hp : p₁ ≫ coverHom T j = p₂ ≫ coverHom T k :=
    Over.OverMorphism.ext pullback.condition
  exact congrArg CommaMorphism.left
    (eq_of_baseChange_univFamily_eq' (f := p₁ ≫ f j) (f' := p₂ ≫ f k) (by
      rw [baseChange_comp, baseChange_comp, hf, hf, ← baseChange_comp, ← baseChange_comp, hp]))

/-- **Every family in `F_W(T)` is a base change of the universal family.** -/
theorem exists_baseChange_univFamily_eq' {T : Over S}
    {Z : HilbertFamily (affineSpaceOver S n) T d}
    (hZ : Z ∈ (chartSubfunctor S n d W).obj (Opposite.op T)) :
    ∃ f : T ⟶ chartScheme S n d W, baseChange _ f (univFamily S n d W) = Z := by
  set 𝒰 := T.left.affineCover
  have hZj (j : 𝒰.I₀) : ∃ f : coverOver T j ⟶ chartScheme S n d W,
      baseChange _ f (univFamily S n d W) = baseChange _ (coverHom T j) Z :=
    exists_baseChange_univFamily_eq ((chartSubfunctor S n d W).map (coverHom T j).op hZ)
  choose fj hfj using hZj
  let g : T.left ⟶ (chartScheme S n d W).left := 𝒰.glueMorphisms (fun j ↦ (fj j).left)
    (fst_comp_left_eq_snd_comp_left hfj)
  have hg (j : 𝒰.I₀) : 𝒰.f j ≫ g = (fj j).left := 𝒰.ι_glueMorphisms _ _ j
  have hgS : g ≫ (chartScheme S n d W).hom = T.hom := 𝒰.hom_ext _ _ fun j ↦ by
    rw [reassoc_of% (hg j)]
    exact Over.w (fj j)
  let f : T ⟶ chartScheme S n d W := Over.homMk g hgS
  refine ⟨f, hilbertFamily_ext_of_baseChange_eq _ (coverHom T) (fun j ↦ inferInstanceAs
    (Flat (𝒰.f j))) (fun t ↦ ⟨𝒰.idx t, 𝒰.covers t⟩) fun j ↦ ?_⟩
  have hf : coverHom T j ≫ f = fj j := Over.OverMorphism.ext (hg j)
  rw [← baseChange_comp, hf, hfj]

/-- **The subfunctor `F_W` is representable**, if `S` is affine. -/
theorem chartSubfunctor_representableBy (W : Fin d → MvPolynomial n Γ(S, ⊤)) :
    ∃ H : Over S, Nonempty ((chartSubfunctor S n d W).toFunctor.RepresentableBy H) := by
  refine ⟨chartScheme S n d W, ⟨{
    homEquiv := Equiv.ofBijective
      (fun f ↦ ⟨baseChange _ f (univFamily S n d W),
        (chartSubfunctor S n d W).map f.op univFamily_mem⟩)
      ⟨fun f f' h ↦ eq_of_baseChange_univFamily_eq' (congrArg Subtype.val h),
        fun Z ↦ (exists_baseChange_univFamily_eq' Z.2).imp fun f hf ↦ Subtype.ext hf⟩
    homEquiv_comp := fun f g ↦ Subtype.ext (baseChange_comp _ f g _) }⟩⟩

end Represent

end DCAG.Hilbert

end
