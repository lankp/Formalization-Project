/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorAffineSpaceCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, names, texts,
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Preliminaries.CommutativeAlgebra.Module.SpanAtPoint
public import Preliminaries.Topology.Specialization.Lifting
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.Field
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.SupportedIn
public import SchemeTheory.Schemes.PicardScheme.Jacobian.OpenSubfunctor

/-!
# The charts of the Hilbert functor of an affine space

Let $S$ be a scheme and $W_1, \dots, W_d$ polynomials over $\Gamma(S, \mathcal{O}_S)$ in the
variables $x_i$, $i \in n$. The Hilbert families $Z$ in $\mathbb{A}^n_S$ over $T$ for which the
$W_l$ generate $\mathcal{O}_Z$ over $\mathcal{O}_T$ form a subfunctor $F_W$ of the Hilbert functor
$\mathrm{Hilb}^d_{\mathbb{A}^n_S/S}$.

## Main definitions

* `DCAG.Hilbert.IsChart`: the condition that the $W_l$ generate $\Gamma(Z, \mathcal{O}_Z)$ over
  $\Gamma(T, \mathcal{O}_T)$.
* `DCAG.Hilbert.chartSubfunctor`: the subfunctor $F_W$.

## Main results

* `DCAG.Hilbert.isOpenSubfunctor_chartSubfunctor`: $F_W$ is an open subfunctor.
* `DCAG.Hilbert.exists_mem_chartSubfunctor_of_specField`: if $S$ is affine, then every family over a
  field lies in one of the subfunctors $F_W$.
* `DCAG.Hilbert.isChart_of_mem_chartSubfunctor`: for affine $T$ the families in $F_W(T)$ satisfy
  `DCAG.Hilbert.IsChart`.

## Implementation notes

The subfunctor $F_W$ is defined by the base changes of a family to fields.

## References

* [Stacks Project, Tag 0B99](https://stacks.math.columbia.edu/tag/0B99)
* [Stacks Project, Tag 00O0](https://stacks.math.columbia.edu/tag/00O0)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/-- The inverse image of a global function under a composite of morphisms. -/
theorem AlgebraicGeometry.Scheme.appTop_apply_of_comp_eq {X Y Z : Scheme.{u}} {f : X ⟶ Y}
    {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h) (r : Γ(Z, ⊤)) :
    f.appTop (g.appTop r) = h.appTop r := by
  subst e
  rfl

namespace DCAG.Hilbert

/-! ### Polynomial functions and the chart condition -/

/-- The affine space `𝔸(n; S)` as a scheme over `S`; reducible, since it is `Over.mk`. -/
abbrev affineSpaceOver (S : Scheme.{u}) (n : Type u) : Over S :=
  Over.mk (𝔸(n; S) ↘ S)

/-- The homomorphism from the polynomials over `Γ(S, 𝒪_S)` to the global functions on `𝔸(n; S)`. -/
def polyFun (S : Scheme.{u}) (n : Type u) : MvPolynomial n Γ(S, ⊤) →+* Γ(𝔸(n; S), ⊤) :=
  MvPolynomial.eval₂Hom (𝔸(n; S) ↘ S).appTop.hom (AffineSpace.coord S)

variable {S : Scheme.{u}} {n : Type u} {d : ℕ}

/-- The map `Γ(T, 𝒪_T)^d ⟶ Γ(Z, 𝒪_Z)` with `c ↦ ∑ c_l W_l|_Z`, for a family `Z` over `T`. -/
def chartMap {T : Over S} (Z : HilbertFamily (affineSpaceOver S n) T d)
    (W : Fin d → MvPolynomial n Γ(S, ⊤)) (c : Fin d → Γ(T.left, ⊤)) :
    Γ(Z.ideal.subscheme, ⊤) :=
  ∑ l, Z.structural.appTop (c l) * Z.toAmbient.appTop (polyFun S n (W l))

/-- **The chart condition** on a family `Z` over `T`: the functions `W_l|_Z` generate `Γ(Z, 𝒪_Z)`
over `Γ(T, 𝒪_T)`. -/
def IsChart {T : Over S} (Z : HilbertFamily (affineSpaceOver S n) T d)
    (W : Fin d → MvPolynomial n Γ(S, ⊤)) : Prop :=
  Function.Surjective (chartMap Z W)

/-- The chart map is additive. -/
@[simp]
theorem chartMap_add {T : Over S} (Z : HilbertFamily (affineSpaceOver S n) T d)
    (W : Fin d → MvPolynomial n Γ(S, ⊤)) (c c' : Fin d → Γ(T.left, ⊤)) :
    chartMap Z W (c + c') = chartMap Z W c + chartMap Z W c' := by
  simp [chartMap, add_mul, Finset.sum_add_distrib]

/-- The chart map sends `0` to `0`. -/
@[simp]
theorem chartMap_zero {T : Over S} (Z : HilbertFamily (affineSpaceOver S n) T d)
    (W : Fin d → MvPolynomial n Γ(S, ⊤)) : chartMap Z W 0 = 0 := by
  simp [chartMap]

/-- A global function on `T` has the same image in the base change of a family by way of the family
and of `T'`. -/
theorem baseChangeMap_appTop_structural {T' T : Over S} (g : T' ⟶ T)
    (Z : HilbertFamily (affineSpaceOver S n) T d) (x : Γ(T.left, ⊤)) :
    (Z.baseChangeMap g).appTop (Z.structural.appTop x) =
      (baseChange _ g Z).structural.appTop (g.left.appTop x) := by
  exact (Scheme.appTop_apply_of_comp_eq (Z.isPullback_baseChangeMap g).w x).trans
    (Scheme.appTop_apply_of_comp_eq rfl x).symm

/-- The restriction of a function on `𝔸(n; S)` to a family and then to its base change is its
restriction to the base change. -/
theorem baseChangeMap_appTop_toAmbient {T' T : Over S} (g : T' ⟶ T)
    (Z : HilbertFamily (affineSpaceOver S n) T d) (x : Γ(𝔸(n; S), ⊤)) :
    (Z.baseChangeMap g).appTop (Z.toAmbient.appTop x) =
      (baseChange _ g Z).toAmbient.appTop x := by
  exact Scheme.appTop_apply_of_comp_eq (HilbertFamily.baseChange_toAmbient g Z).symm x

/-- The chart map commutes with base change. -/
theorem baseChangeMap_appTop_chartMap {T' T : Over S} (g : T' ⟶ T)
    (Z : HilbertFamily (affineSpaceOver S n) T d) (W : Fin d → MvPolynomial n Γ(S, ⊤))
    (c : Fin d → Γ(T.left, ⊤)) :
    (Z.baseChangeMap g).appTop (chartMap Z W c) =
      chartMap (baseChange _ g Z) W (fun l ↦ g.left.appTop (c l)) := by
  simp only [chartMap, map_sum, map_mul, baseChangeMap_appTop_structural,
    baseChangeMap_appTop_toAmbient]

/-- **The chart condition is stable under base change** between affine schemes. -/
theorem IsChart.baseChange {T' T : Over S} [IsAffine T.left] [IsAffine T'.left] (g : T' ⟶ T)
    {Z : HilbertFamily (affineSpaceOver S n) T d} {W : Fin d → MvPolynomial n Γ(S, ⊤)}
    (hZ : IsChart Z W) : IsChart (baseChange _ g Z) W := by
  have : IsAffine Z.ideal.subscheme := isAffine_of_isAffineHom Z.structural
  have hpo := isPushout_appTop_of_isPullback (Z.isPullback_baseChangeMap g)
  intro y
  induction CommRingCat.mem_closure_of_isPushout hpo y using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨⟨c, b⟩, rfl⟩ := hx
    obtain ⟨cb, rfl⟩ := hZ b
    refine ⟨fun l ↦ c * g.left.appTop (cb l), ?_⟩
    change _ = _ * _
    rw [baseChangeMap_appTop_chartMap]
    simp only [chartMap, Finset.mul_sum, map_mul, mul_assoc]
  | zero => exact ⟨0, chartMap_zero _ _⟩
  | add x y _ _ hx hy =>
    obtain ⟨cx, rfl⟩ := hx
    obtain ⟨cy, rfl⟩ := hy
    exact ⟨cx + cy, chartMap_add _ _ _ _⟩

/-! ### The chart condition at a field-valued point -/

/-- The support in `Spec Γ(T, 𝒪_T)` of the cokernel of the chart map of a family over `T`. -/
def cokernelSupport {T : Over S} (Z : HilbertFamily (affineSpaceOver S n) T d)
    (W : Fin d → MvPolynomial n Γ(S, ⊤)) : Set (PrimeSpectrum Γ(T.left, ⊤)) :=
  letI := Z.structural.appTop.hom.toAlgebra
  Module.support Γ(T.left, ⊤) (Γ(Z.ideal.subscheme, ⊤) ⧸ Submodule.span Γ(T.left, ⊤)
    (Set.range fun l ↦ Z.toAmbient.appTop (polyFun S n (W l))))

/-- The kernel of `Γ(T, 𝒪_T) ⟶ Γ(T'', 𝒪)`, as a point of `Spec Γ(T, 𝒪_T)`, for a morphism `T'' ⟶ T`
from a scheme with a field of global functions. -/
def fieldPointPrime {T T'' : Over S} (h : T'' ⟶ T) (hK : IsField Γ(T''.left, ⊤)) :
    PrimeSpectrum Γ(T.left, ⊤) :=
  letI := h.left.appTop.hom.toAlgebra
  PrimeSpectrum.kerOfIsField Γ(T.left, ⊤) Γ(T''.left, ⊤) hK

/-- **The chart condition at a point with values in a field**: for a family `Z` over an affine `T`
and a point `h : T'' ⟶ T` with values in a field the base change of `Z` along `h` satisfies the
chart condition if and only if the kernel of `Γ(T, 𝒪_T) ⟶ Γ(T'', 𝒪)` is not in the support of the
cokernel of the chart map of `Z`. -/
theorem isChart_baseChange_iff {T T'' : Over S} [IsAffine T.left] [IsAffine T''.left]
    (h : T'' ⟶ T) (hK : IsField Γ(T''.left, ⊤)) (Z : HilbertFamily (affineSpaceOver S n) T d)
    (W : Fin d → MvPolynomial n Γ(S, ⊤)) :
    IsChart (baseChange _ h Z) W ↔ fieldPointPrime h hK ∉ cokernelSupport Z W := by
  have : IsAffine Z.ideal.subscheme := isAffine_of_isAffineHom Z.structural
  have hpo := isPushout_appTop_of_isPullback (Z.isPullback_baseChangeMap h)
  set Z'' := baseChange _ h Z
  set w : Fin d → Γ(Z.ideal.subscheme, ⊤) := fun l ↦ Z.toAmbient.appTop (polyFun S n (W l))
  have hfin := Z.structural.finite_appTop
  algebraize [Z.structural.appTop.hom, h.left.appTop.hom, (Z.baseChangeMap h).appTop.hom,
    Z''.structural.appTop.hom, (Z.baseChangeMap h).appTop.hom.comp Z.structural.appTop.hom]
  have : IsScalarTower Γ(T.left, ⊤) Γ(T''.left, ⊤) Γ(Z''.ideal.subscheme, ⊤) :=
    .of_algebraMap_eq fun a ↦ by
      have e := congr($(hpo.w).hom a)
      exact e
  have hP : Algebra.IsPushout Γ(T.left, ⊤) Γ(T''.left, ⊤) Γ(Z.ideal.subscheme, ⊤)
      Γ(Z''.ideal.subscheme, ⊤) :=
    CommRingCat.isPushout_iff_isPushout.mp hpo.flip
  have hbc : IsBaseChange Γ(T''.left, ⊤)
      (IsScalarTower.toAlgHom Γ(T.left, ⊤) Γ(Z.ideal.subscheme, ⊤)
        Γ(Z''.ideal.subscheme, ⊤)).toLinearMap := hP.out
  have hchart : IsChart Z'' W ↔ Submodule.span Γ(T''.left, ⊤)
      (Set.range ((IsScalarTower.toAlgHom Γ(T.left, ⊤) Γ(Z.ideal.subscheme, ⊤)
        Γ(Z''.ideal.subscheme, ⊤)).toLinearMap ∘ w)) = ⊤ := by
    rw [← Algebra.surjective_sum_algebraMap_mul_iff]
    refine Iff.of_eq (congrArg Function.Surjective (funext fun c ↦ ?_))
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    exact congrArg (_ * ·) (baseChangeMap_appTop_toAmbient h Z _).symm
  rw [hchart, IsBaseChange.span_range_eq_top_iff hbc (TensorProduct.isBaseChange _ _ _),
    ← Submodule.subsingleton_tensorProduct_quotient_span_iff, cokernelSupport, fieldPointPrime,
    Module.notMem_support_iff_subsingleton_tensorProduct hK]

/-! ### Points with values in a field -/

/-- The points of a scheme `T''` with a field of global functions map to the zero ideal in
`Spec Γ(T'', 𝒪)`. -/
theorem toSpecΓ_apply_asIdeal_eq_bot {T'' : Scheme.{u}} (hK : IsField Γ(T'', ⊤)) (x : T'') :
    (T''.toSpecΓ x).asIdeal = ⊥ := by
  let := hK.toField
  have := (T''.toSpecΓ x : PrimeSpectrum Γ(T'', ⊤)).isPrime
  exact Ideal.eq_bot_of_prime _

/-- An affine scheme with a field of global functions is nonempty. -/
theorem nonempty_of_isField {T'' : Scheme.{u}} [IsAffine T''] (hK : IsField Γ(T'', ⊤)) :
    Nonempty T'' := by
  have : Nontrivial Γ(T'', ⊤) := ⟨hK.exists_pair_ne⟩
  exact ⟨T''.isoSpec.inv (Classical.arbitrary (PrimeSpectrum Γ(T'', ⊤)))⟩

/-- An affine scheme with a field of global functions has at most one point. -/
theorem subsingleton_of_isField {T'' : Scheme.{u}} [IsAffine T''] (hK : IsField Γ(T'', ⊤)) :
    Subsingleton T'' := by
  refine ⟨fun x y ↦ ?_⟩
  have hinj : Function.Injective T''.isoSpec.hom :=
    (ConcreteCategory.bijective_of_isIso T''.isoSpec.hom.base).1
  refine hinj (PrimeSpectrum.ext ?_)
  rw [Scheme.isoSpec_hom, toSpecΓ_apply_asIdeal_eq_bot hK, toSpecΓ_apply_asIdeal_eq_bot hK]

/-- The image in `Spec Γ(T, 𝒪_T)` of a point of `T''` is the kernel of `Γ(T, 𝒪_T) ⟶ Γ(T'', 𝒪)`. -/
theorem toSpecΓ_apply_eq_fieldPointPrime {T T'' : Over S} (h : T'' ⟶ T)
    (hK : IsField Γ(T''.left, ⊤)) (x : T''.left) :
    T.left.toSpecΓ (h.left x) = fieldPointPrime h hK := by
  rw [← Scheme.Hom.comp_apply, Scheme.toSpecΓ_naturality, Scheme.Hom.comp_apply, Spec.map_apply]
  refine PrimeSpectrum.ext ?_
  change Ideal.comap h.left.appTop.hom (T''.left.toSpecΓ x).asIdeal = RingHom.ker _
  rw [toSpecΓ_apply_asIdeal_eq_bot hK]
  exact (RingHom.ker_eq_comap_bot _).symm

/-- The spectrum of a residue field is affine. -/
instance (T : Over S) (t : T.left) : IsAffine (residueFieldOver T t).left :=
  inferInstanceAs (IsAffine (Spec _))

/-- The global functions on the spectrum of a field form a field. -/
private theorem isField_Γ_spec (K : Type u) [Field K] : IsField Γ(Spec (.of K), ⊤) :=
  MulEquiv.isField (Field.toIsField K)
    (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.toMulEquiv

/-- The global functions on the spectrum of a residue field form a field. -/
theorem isField_residueFieldOver (T : Over S) (t : T.left) :
    IsField Γ((residueFieldOver T t).left, ⊤) :=
  isField_Γ_spec (T.left.residueField t)

/-- The spectrum of the residue field of `t` has a point over `t`. -/
private theorem exists_residueFieldOver_point (T : Over S) (t : T.left) :
    ∃ x : (residueFieldOver T t).left, (residueFieldOverHom T t).left x = t :=
  ⟨(nonempty_of_isField (isField_residueFieldOver T t)).some,
    Scheme.fromSpecResidueField_apply _ _⟩

/-! ### The points over which a family satisfies the chart condition -/

/-- An affine open of `T`, as a scheme over `S`, is affine. -/
theorem isAffine_openOver {T : Over S} {V : T.left.Opens} (hV : IsAffineOpen V) :
    IsAffine (Over.restrict T V).left :=
  hV

/-- The support of the cokernel of the chart map is closed if `T` is affine. -/
theorem isClosed_cokernelSupport {T : Over S} [IsAffine T.left]
    (Z : HilbertFamily (affineSpaceOver S n) T d) (W : Fin d → MvPolynomial n Γ(S, ⊤)) :
    IsClosed (cokernelSupport Z W) := by
  let := Z.structural.appTop.hom.toAlgebra
  have : Module.Finite Γ(T.left, ⊤) Γ(Z.ideal.subscheme, ⊤) := Z.structural.finite_appTop
  rw [cokernelSupport, Module.support_eq_zeroLocus]
  exact PrimeSpectrum.isClosed_zeroLocus _

/-- For an affine open `V ⊆ T` and a point `h : T'' ⟶ T` with values in a field that lies over `y ∈
V` the base change of `Z` along `h` satisfies the chart condition if and only if `y` is not in the
support of the cokernel of the chart map of `Z|_V`. -/
theorem isChart_baseChange_iff_of_mem {T T'' : Over S} (V : T.left.Opens) (hV : IsAffineOpen V)
    (h : T'' ⟶ T) [IsAffine T''.left] (hK : IsField Γ(T''.left, ⊤))
    (Z : HilbertFamily (affineSpaceOver S n) T d) (W : Fin d → MvPolynomial n Γ(S, ⊤))
    (y : V) (x : T''.left) (hx : h.left x = V.ι y) :
    IsChart (baseChange _ h Z) W ↔
      (V : Scheme).toSpecΓ y ∉ cokernelSupport (baseChange _ (Over.restrictι T V) Z) W := by
  have : IsAffine V := hV
  have := isAffine_openOver (T := T) hV
  have := subsingleton_of_isField hK
  have hsub : Set.range h.left ⊆ Set.range V.ι := by
    rintro _ ⟨x', rfl⟩
    rw [Subsingleton.elim x' x, hx]
    exact ⟨y, rfl⟩
  set h' : T''.left ⟶ V := IsOpenImmersion.lift V.ι h.left hsub
  have hfac : h' ≫ V.ι = h.left := IsOpenImmersion.lift_fac _ _ _
  let h'' : T'' ⟶ Over.restrict T V := Over.homMk h' (by
    change h' ≫ (V.ι ≫ T.hom) = _
    rw [← Category.assoc, hfac, Over.w h])
  have hh : h = h'' ≫ Over.restrictι T V := by
    ext1
    exact hfac.symm
  have hy : h' x = y := V.ι.isOpenEmbedding.injective (by
    rw [← Scheme.Hom.comp_apply, hfac, hx])
  rw [hh, baseChange_comp, isChart_baseChange_iff h'' hK,
    ← toSpecΓ_apply_eq_fieldPointPrime h'' hK x]
  change (V : Scheme).toSpecΓ (h' x) ∉ _ ↔ _
  rw [hy]

/-- **The set of points `t` of `T` over which `Z` satisfies the chart condition**: the base change
of `Z` along each point of `T` with values in a field that lies over `t` satisfies it. -/
def chartLocus {T : Over S} (Z : HilbertFamily (affineSpaceOver S n) T d)
    (W : Fin d → MvPolynomial n Γ(S, ⊤)) : Set T.left :=
  {t | ∀ (T'' : Over S) (h : T'' ⟶ T), IsAffine T''.left → IsField Γ(T''.left, ⊤) →
    t ∈ Set.range h.left → IsChart (baseChange _ h Z) W}

/-- A point `y` of an affine open `V ⊆ T` lies in `chartLocus Z W` if and only if it is not in the
support of the cokernel of the chart map of `Z|_V`. -/
theorem mem_chartLocus_iff_of_mem {T : Over S} (V : T.left.Opens) (hV : IsAffineOpen V)
    (Z : HilbertFamily (affineSpaceOver S n) T d) (W : Fin d → MvPolynomial n Γ(S, ⊤))
    (y : V) :
    V.ι y ∈ chartLocus Z W ↔
      (V : Scheme).toSpecΓ y ∉ cokernelSupport (baseChange _ (Over.restrictι T V) Z) W := by
  rw [chartLocus, Set.mem_ofPred_eq]
  constructor
  · intro hy
    have hK := isField_residueFieldOver T (V.ι y)
    obtain ⟨x, hx⟩ := exists_residueFieldOver_point T (V.ι y)
    exact (isChart_baseChange_iff_of_mem V hV _ hK Z W y x hx).mp
      (hy _ _ inferInstance hK ⟨x, hx⟩)
  · rintro hy T'' h _ hK ⟨x, hx⟩
    exact (isChart_baseChange_iff_of_mem V hV h hK Z W y x hx).mpr hy

/-- **The set of points over which a family satisfies the chart condition is open.** -/
theorem isOpen_chartLocus {T : Over S} (Z : HilbertFamily (affineSpaceOver S n) T d)
    (W : Fin d → MvPolynomial n Γ(S, ⊤)) : IsOpen (chartLocus Z W) := by
  rw [isOpen_iff_forall_mem_open]
  intro t ht
  obtain ⟨V, hV, htV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show t ∈ (⊤ : T.left.Opens) from trivial)
  have : IsAffine V := hV
  have := isAffine_openOver (T := T) hV
  refine ⟨V.ι '' ((V : Scheme).toSpecΓ ⁻¹'
    (cokernelSupport (baseChange _ (Over.restrictι T V) Z) W)ᶜ), ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (mem_chartLocus_iff_of_mem V hV Z W y).mpr hy
  · exact V.ι.isOpenEmbedding.isOpenMap _
      (((isClosed_cokernelSupport _ W).isOpen_compl).preimage (V : Scheme).toSpecΓ.continuous)
  · obtain ⟨y, rfl⟩ : t ∈ Set.range V.ι := by rwa [Scheme.Opens.range_ι]
    exact ⟨y, (mem_chartLocus_iff_of_mem V hV Z W y).mp ht, rfl⟩

/-- For two points of `T` with values in fields that lie over the same point of `T` the base changes
of `Z` satisfy the chart condition together. -/
theorem isChart_baseChange_of_isChart_baseChange {T T₁ T₂ : Over S}
    (Z : HilbertFamily (affineSpaceOver S n) T d) (W : Fin d → MvPolynomial n Γ(S, ⊤))
    (h₁ : T₁ ⟶ T) (h₂ : T₂ ⟶ T) [IsAffine T₁.left] [IsAffine T₂.left]
    (hK₁ : IsField Γ(T₁.left, ⊤)) (hK₂ : IsField Γ(T₂.left, ⊤)) (x₁ : T₁.left) (x₂ : T₂.left)
    (hx : h₁.left x₁ = h₂.left x₂) (h : IsChart (baseChange _ h₁ Z) W) :
    IsChart (baseChange _ h₂ Z) W := by
  obtain ⟨V, hV, htV, -⟩ := exists_isAffineOpen_mem_and_subset
    (show h₁.left x₁ ∈ (⊤ : T.left.Opens) from trivial)
  obtain ⟨y, hy⟩ : h₁.left x₁ ∈ Set.range V.ι := by rwa [Scheme.Opens.range_ι]
  rw [isChart_baseChange_iff_of_mem V hV h₂ hK₂ Z W y x₂ (hx ▸ hy.symm)]
  exact (isChart_baseChange_iff_of_mem V hV h₁ hK₁ Z W y x₁ hy.symm).mp h

/-! ### The subfunctors `F_W` -/

variable (S n d) in
/-- **The subfunctor `F_W` of the Hilbert functor of `𝔸(n; S)`** for polynomials `W_1, …, W_d`
[Stacks, proof of Tag 0B99]: the families `Z` over `T` whose base change along each point of `T`
with values in a field satisfies the chart condition. By Nakayama's lemma these are the families for
which `𝒪_T^d ⟶ (Z ⟶ T)_* 𝒪_Z`, `e_l ↦ W_l|_Z`, is surjective. -/
def chartSubfunctor (W : Fin d → MvPolynomial n Γ(S, ⊤)) :
    Subfunctor (hilbertFunctorOfRank (affineSpaceOver S n) d) where
  obj T := {Z : HilbertFamily (affineSpaceOver S n) T.unop d | ∀ (T'' : Over S)
    (h : T'' ⟶ T.unop), IsAffine T''.left → IsField Γ(T''.left, ⊤) →
      IsChart (baseChange (affineSpaceOver S n) h Z) W}
  map {T T'} g Z hZ T'' h haff hK := by
    have key : baseChange (affineSpaceOver S n) (h ≫ g.unop)
        (Z : HilbertFamily (affineSpaceOver S n) T.unop d) =
          baseChange (affineSpaceOver S n) h (baseChange (affineSpaceOver S n) g.unop Z) :=
      baseChange_comp _ _ _ _
    change IsChart (baseChange (affineSpaceOver S n) h
      (baseChange (affineSpaceOver S n) g.unop (Z : HilbertFamily _ T.unop d))) W
    rw [← key]
    exact hZ T'' (h ≫ g.unop) haff hK

/-- A family lies in `F_W` if and only if its base changes to fields satisfy the chart condition. -/
theorem mem_chartSubfunctor_iff {W : Fin d → MvPolynomial n Γ(S, ⊤)} {T : Over S}
    {Z : HilbertFamily (affineSpaceOver S n) T d} :
    Z ∈ (chartSubfunctor S n d W).obj (Opposite.op T) ↔
      ∀ (T'' : Over S) (h : T'' ⟶ T), IsAffine T''.left →
        IsField Γ(T''.left, ⊤) → IsChart (baseChange _ h Z) W :=
  Iff.rfl

/-- **The subfunctor `F_W` is open.** -/
theorem isOpenSubfunctor_chartSubfunctor (W : Fin d → MvPolynomial n Γ(S, ⊤)) :
    IsOpenSubfunctor (chartSubfunctor S n d W) := by
  intro T (Z : HilbertFamily _ T d)
  refine ⟨⟨chartLocus Z W, isOpen_chartLocus Z W⟩, fun T' g ↦ ?_⟩
  change baseChange _ g Z ∈ (chartSubfunctor S n d W).obj _ ↔ _
  rw [mem_chartSubfunctor_iff]
  constructor
  · rintro hZ _ ⟨t', rfl⟩
    change ∀ (T'' : Over S) (h : T'' ⟶ T), IsAffine T''.left → ∀ hK : IsField Γ(T''.left, ⊤),
      g.left t' ∈ Set.range h.left → IsChart (baseChange _ h Z) W
    rintro T'' h _ hK ⟨x, hx⟩
    have hK₀ := isField_residueFieldOver T' t'
    obtain ⟨x₀, hx₀⟩ := exists_residueFieldOver_point T' t'
    have h₀ := hZ _ (residueFieldOverHom T' t') inferInstance hK₀
    rw [← baseChange_comp] at h₀
    refine isChart_baseChange_of_isChart_baseChange Z W _ h hK₀ hK x₀ x ?_ h₀
    rw [hx, Over.comp_left, Scheme.Hom.comp_apply, hx₀]
  · intro hsub T'' h _ hK
    obtain ⟨x⟩ := nonempty_of_isField hK
    rw [← baseChange_comp]
    exact hsub ⟨h.left x, rfl⟩ T'' (h ≫ g) inferInstance hK ⟨x, rfl⟩

/-! ### Monomials and families -/

/-- If `S` is affine, then every global function on `𝔸(n; S)` is a polynomial. -/
theorem polyFun_surjective (S : Scheme.{u}) [IsAffine S] (n : Type u) :
    Function.Surjective (polyFun S n) := by
  intro y
  have hy := congrArg (fun φ ↦ φ.appTop.hom y) (AffineSpace.isoOfIsAffine n S).hom_inv_id
  simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply,
    Scheme.Hom.id_appTop, CommRingCat.hom_id, RingHom.id_apply] at hy
  refine ⟨(Scheme.ΓSpecIso _).hom ((AffineSpace.isoOfIsAffine n S).inv.appTop y), ?_⟩
  conv_rhs => rw [← hy]
  exact congr($(AffineSpace.isoOfIsAffine_hom_appTop (n := n) S)
    ((AffineSpace.isoOfIsAffine n S).inv.appTop y)).symm

/-- The monomial `x^m` as a global function on `𝔸(n; S)`. -/
def monomialFun (S : Scheme.{u}) (n : Type u) (m : n →₀ ℕ) : Γ(𝔸(n; S), ⊤) :=
  polyFun S n (MvPolynomial.monomial m 1)

/-- A global function on `S` has the same image in a family over `T` by way of `𝔸(n; S)` and of `T`.
-/
theorem toAmbient_appTop_over {T : Over S} (Z : HilbertFamily (affineSpaceOver S n) T d)
    (r : Γ(S, ⊤)) :
    Z.toAmbient.appTop ((𝔸(n; S) ↘ S).appTop r) = Z.structural.appTop (T.hom.appTop r) := by
  have e : Z.toAmbient ≫ (𝔸(n; S) ↘ S) = Z.structural ≫ T.hom := by
    simp only [HilbertFamily.toAmbient, HilbertFamily.structural, Category.assoc]
    exact congrArg (Z.ideal.subschemeι ≫ ·) (familyProjection_comp _ T)
  exact (Scheme.appTop_apply_of_comp_eq e r).trans (Scheme.appTop_apply_of_comp_eq rfl r).symm

/-- The value of a polynomial with one term. -/
theorem polyFun_monomial (m : n →₀ ℕ) (r : Γ(S, ⊤)) :
    polyFun S n (MvPolynomial.monomial m r) =
      (𝔸(n; S) ↘ S).appTop r * monomialFun S n m := by
  simp only [monomialFun, polyFun, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
    map_one, one_mul]

/-- **Every global function on `𝔸(n; S) ×_S T` is a sum of products `c P`** of functions `c` on `T`
and polynomials `P`, if `S` and `T` are affine. -/
@[elab_as_elim]
theorem appTop_induction [IsAffine S] {T : Over S} [IsAffine T.left]
    {p : Γ(((Over.pullback T.hom).obj (affineSpaceOver S n)).left, ⊤) → Prop}
    (mul : ∀ c P, p (((Over.pullback T.hom).obj (affineSpaceOver S n)).hom.appTop c *
      (familyProjection (affineSpaceOver S n) T).appTop (polyFun S n P)))
    (zero : p 0) (add : ∀ x y, p x → p y → p (x + y)) (s) : p s := by
  have : IsAffineHom (affineSpaceOver S n).hom := inferInstanceAs (IsAffineHom (𝔸(n; S) ↘ S))
  have hpo := isPushout_appTop_of_isPullback
    (IsPullback.of_hasPullback (𝔸(n; S) ↘ S) T.hom)
  induction CommRingCat.mem_closure_of_isPushout hpo s using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨⟨c, b⟩, rfl⟩ := hx
    obtain ⟨P, rfl⟩ := polyFun_surjective S n b
    exact mul c P
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy

/-- The restriction of `c b` to a family, for functions `c` on `T` and `b` on `𝔸(n; S)`. -/
theorem subschemeι_appTop_mul {T : Over S} (Z : HilbertFamily (affineSpaceOver S n) T d)
    (c : Γ(T.left, ⊤)) (b : Γ(𝔸(n; S), ⊤)) :
    Z.ideal.subschemeι.appTop (((Over.pullback T.hom).obj (affineSpaceOver S n)).hom.appTop c *
      (familyProjection (affineSpaceOver S n) T).appTop b) =
        Z.structural.appTop c * Z.toAmbient.appTop b :=
  map_mul Z.ideal.subschemeι.appTop.hom _ _

/-- The span of the monomials in a family contains the products of functions on `T` and
polynomials. -/
private theorem structural_mul_toAmbient_mem_span {T : Over S}
    (Z : HilbertFamily (affineSpaceOver S n) T d) (c : Γ(T.left, ⊤)) (P : MvPolynomial n Γ(S, ⊤)) :
    letI := Z.structural.appTop.hom.toAlgebra
    Z.structural.appTop c * Z.toAmbient.appTop (polyFun S n P) ∈ Submodule.span Γ(T.left, ⊤)
      (Set.range fun m ↦ Z.toAmbient.appTop (monomialFun S n m)) := by
  let := Z.structural.appTop.hom.toAlgebra
  induction P using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [polyFun_monomial, map_mul, toAmbient_appTop_over, ← mul_assoc, ← map_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  | add P Q hP hQ =>
    rw [map_add, map_add, mul_add]
    exact Submodule.add_mem _ hP hQ

/-- **The monomials span `Γ(Z, 𝒪_Z)` over `Γ(T, 𝒪_T)`** for a family `Z` over `T`, if `S` and `T`
are affine. -/
theorem span_monomialFun_eq_top [IsAffine S] {T : Over S} [IsAffine T.left]
    (Z : HilbertFamily (affineSpaceOver S n) T d) :
    letI := Z.structural.appTop.hom.toAlgebra
    Submodule.span Γ(T.left, ⊤)
      (Set.range fun m ↦ Z.toAmbient.appTop (monomialFun S n m)) = ⊤ := by
  let := Z.structural.appTop.hom.toAlgebra
  rw [eq_top_iff]
  rintro y -
  have : IsAffineHom (affineSpaceOver S n).hom := inferInstanceAs (IsAffineHom (𝔸(n; S) ↘ S))
  have : IsAffine ((Over.pullback T.hom).obj (affineSpaceOver S n)).left :=
    inferInstanceAs (IsAffine (pullback _ _))
  obtain ⟨a, rfl⟩ := Z.ideal.subschemeι_app_surjective
    ⟨⊤, isAffineOpen_top ((Over.pullback T.hom).obj (affineSpaceOver S n)).left⟩ y
  change Z.ideal.subschemeι.appTop a ∈ _
  induction a using appTop_induction with
  | mul c P =>
    rw [subschemeι_appTop_mul]
    exact structural_mul_toAmbient_mem_span Z c P
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

/-- **If `S` is affine, then every family over a field lies in one of the subfunctors `F_W`.** -/
theorem exists_mem_chartSubfunctor_of_specField [IsAffine S] (k : Type u) [Field k]
    (g : Spec (.of k) ⟶ S) (Z : HilbertFamily (affineSpaceOver S n) (Over.mk g) d) :
    ∃ W : Fin d → MvPolynomial n Γ(S, ⊤),
      Z ∈ (chartSubfunctor S n d W).obj (Opposite.op (Over.mk g)) := by
  have : IsAffine (Over.mk g).left := inferInstanceAs (IsAffine (Spec _))
  have hK : IsField Γ((Over.mk g).left, ⊤) := isField_Γ_spec k
  let := hK.toField
  let := Z.structural.appTop.hom.toAlgebra
  have hlf : Module.IsFiniteLocallyFreeOfRank Γ((Over.mk g).left, ⊤) Γ(Z.ideal.subscheme, ⊤) d :=
    (DCAG.Morphisms.isFiniteLocallyFreeOfRank_iff_module_of_isAffine Z.structural d
      rfl).mp inferInstance
  have := hlf.finite
  obtain ⟨f, hf⟩ := Module.exists_fin_span_eq_top hlf.finrank_eq _ (span_monomialFun_eq_top Z)
  refine ⟨fun l ↦ MvPolynomial.monomial (f l) 1, fun T'' h _ _ ↦ IsChart.baseChange h ?_⟩
  rw [← Algebra.surjective_sum_algebraMap_mul_iff] at hf
  intro y
  obtain ⟨c, hc⟩ := hf y
  exact ⟨c, hc⟩

/-- **A family over an affine scheme that lies in `F_W` satisfies the chart condition.** -/
theorem isChart_of_mem_chartSubfunctor {W : Fin d → MvPolynomial n Γ(S, ⊤)} {T : Over S}
    [IsAffine T.left] {Z : HilbertFamily (affineSpaceOver S n) T d}
    (hZ : Z ∈ (chartSubfunctor S n d W).obj (Opposite.op T)) : IsChart Z W := by
  have hempty : cokernelSupport Z W = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
    set t := T.left.isoSpec.inv p
    have hK := isField_residueFieldOver T t
    obtain ⟨x, hx⟩ := exists_residueFieldOver_point T t
    have h := (isChart_baseChange_iff (residueFieldOverHom T t) hK Z W).mp
      (hZ _ (residueFieldOverHom T t) inferInstance hK)
    rw [← toSpecΓ_apply_eq_fieldPointPrime _ hK x] at h
    refine h ?_
    rw [hx, ← Scheme.isoSpec_hom]
    change (T.left.isoSpec.inv ≫ T.left.isoSpec.hom) p ∈ _
    rwa [Iso.inv_hom_id]
  let := Z.structural.appTop.hom.toAlgebra
  rw [cokernelSupport, Module.support_eq_empty_iff,
    Submodule.Quotient.subsingleton_iff] at hempty
  exact (Algebra.surjective_sum_algebraMap_mul_iff (K := Γ(T.left, ⊤))
    (fun l ↦ Z.toAmbient.appTop (polyFun S n (W l)))).mpr hempty

end DCAG.Hilbert

end
