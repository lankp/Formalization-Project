/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentSubmoduleColimitNoetherian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissage
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSubmoduleColimit
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ChartBasicOpenLocalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Unramified
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartSurjectivityFromCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartPushBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleHomDescentSingleChart
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# A quasi-coherent module on a Noetherian algebraic space is the colimit of its coherent submodules

Let `X` be a Noetherian algebraic space and `F` a quasi-coherent module on `X`. Let `V₀` be an
affine étale chart that covers `X`, and `M'` a finitely generated submodule of `F(V₀)`. The sections
`f` of `F` whose restrictions to charts over `V₀` lie locally in the span of the restrictions of
`M'` form a coherent submodule of `F`. Every section of `F` lies locally in such a submodule.

## Main definitions

* `AlgebraicGeometry.Space.chartSpan`: the span over `𝒪(Y)` of the restrictions of `M'` along `Y ⟶
  V`.
* `AlgebraicGeometry.Space.chartSpanSubmodule`: the submodule of `F` given by `M'`.

## Main results

* `AlgebraicGeometry.Space.isCartesianOnAffineCharts_chartSpanSubmodule`: this submodule is
  cartesian on affine charts.
* `AlgebraicGeometry.Space.isCoherent_chartSpanSubmodule`: this submodule is coherent.
* `AlgebraicGeometry.Space.isFiltered_and_nonempty_isColimit_coherentSubobjectCocone`: a
  quasi-coherent module on a Noetherian algebraic space is the filtered colimit of its coherent
  submodules.

## References

* [Stacks Project, Tag 07UV](https://stacks.math.columbia.edu/tag/07UV)
* [Stacks Project, Tag 07TU](https://stacks.math.columbia.edu/tag/07TU)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 07UB](https://stacks.math.columbia.edu/tag/07UB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)

variable {B S hS X hX}

/-! ### Base change of modules -/

section BaseChange

open TensorProduct

/-- Let `B` be the pushout of `S` and `A` over `R`, `τ : N ⟶ Q` an `A`-linear map into a `B`-module
with injective `B`-linear extension, and `L` a submodule of `N`. An element of `S ⊗_R N` whose image
in `Q` lies in the `B`-span of `τ(L)` comes from `S ⊗_R L`. -/
theorem Algebra.IsPushout.mem_range_lTensor_of_liftBaseChange_mem_span
    {R S A B : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R S] [Algebra R A] [Algebra A B] [Algebra S B] [Algebra R B]
    [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R S A B]
    {N : Type*} [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    {Q : Type*} [AddCommGroup Q] [Module B Q] [Module A Q] [IsScalarTower A B Q]
    (τ : N →ₗ[A] Q) (hτ : Function.Injective (τ.liftBaseChange B)) (L : Submodule A N)
    (w : S ⊗[R] N)
    (hw : τ.liftBaseChange B ((Algebra.IsPushout.cancelBaseChange R S A B N).symm w) ∈
      Submodule.span B (τ '' L)) :
    w ∈ LinearMap.range (AlgebraTensorModule.lTensor S S (L.subtype.restrictScalars R)) := by
  set ΦN := (Algebra.IsPushout.cancelBaseChange R S A B N).symm with hΦN
  set ΦL := (Algebra.IsPushout.cancelBaseChange R S A B L).symm with hΦL
  have hnat : ∀ v : S ⊗[R] L,
      ΦN (AlgebraTensorModule.lTensor S S (L.subtype.restrictScalars R) v) =
        AlgebraTensorModule.lTensor B B L.subtype (ΦL v) := by
    intro v
    induction v using TensorProduct.inductionOn with
    | tmul s l =>
      simp only [hΦN, hΦL, AlgebraTensorModule.lTensor_tmul,
        Algebra.IsPushout.cancelBaseChange_symm_tmul]
      rfl
    | add v v' hv hv' => rw [map_add, map_add, hv, hv', map_add, map_add]
  have hle : Submodule.span B (τ '' L) ≤
      LinearMap.range ((τ.liftBaseChange B).comp (AlgebraTensorModule.lTensor B B L.subtype)) := by
    rw [Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨1 ⊗ₜ ⟨l, hl⟩, by simp⟩
  obtain ⟨u, hu⟩ := hle hw
  refine ⟨ΦL.symm u, ?_⟩
  apply ΦN.injective
  rw [hnat, LinearEquiv.apply_symm_apply]
  exact hτ hu

/-- Let `S` be flat over `R`. An element of `S ⊗_R M` that maps to zero in `S ⊗_R P` comes from `S
⊗_R ker ψ`, for `ψ : M ⟶ P`. -/
theorem Module.Flat.mem_range_lTensor_ker {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] {M P : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] (ψ : M →ₗ[R] P) {z : S ⊗[R] M}
    (hz : AlgebraTensorModule.lTensor S S ψ z = 0) :
    z ∈ LinearMap.range (AlgebraTensorModule.lTensor S S (LinearMap.ker ψ).subtype) := by
  rwa [← Module.Flat.ker_lTensor_eq]

/-- An element of `S ⊗_R M` maps to zero in the base change of a finite product if it maps to zero
in the base change of every factor. -/
theorem lTensor_pi_eq_zero {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {ι : Type*} [Finite ι] {M : Type*} [AddCommGroup M] [Module R M]
    {P : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    (ψ : ∀ i, M →ₗ[R] P i) {z : S ⊗[R] M}
    (hz : ∀ i, AlgebraTensorModule.lTensor S S (ψ i) z = 0) :
    AlgebraTensorModule.lTensor S S (LinearMap.pi ψ) z = 0 := by
  classical
  cases nonempty_fintype ι
  have hcomp : ∀ i (v : S ⊗[R] M), TensorProduct.piRight R S S P
      (AlgebraTensorModule.lTensor S S (LinearMap.pi ψ) v) i =
        AlgebraTensorModule.lTensor S S (ψ i) v := by
    intro i v
    induction v using TensorProduct.inductionOn with
    | tmul s m => simp
    | add v v' hv hv' => simp only [map_add, Pi.add_apply, hv, hv']
  apply (TensorProduct.piRight R S S P).injective
  funext i
  rw [hcomp, hz, map_zero, Pi.zero_apply]

/-- Let `ρ : M ⟶ N` and `j : L' ⟶ N` be linear, and `L` a submodule of `N` that contains the image
of `j`. An element of `S ⊗_R M` whose image in `S ⊗_R N` comes from `S ⊗_R L'` maps to zero in `S
⊗_R (N / L)`. -/
theorem lTensor_mkQ_comp_eq_zero {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {M N L' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup L'] [Module R L'] (ρ : M →ₗ[R] N) (L : Submodule R N) (j : L' →ₗ[R] N)
    (hj : L.mkQ.comp j = 0) {z : S ⊗[R] M}
    (hz : AlgebraTensorModule.lTensor S S ρ z ∈
      LinearMap.range (AlgebraTensorModule.lTensor S S j)) :
    AlgebraTensorModule.lTensor S S (L.mkQ.comp ρ) z = 0 := by
  obtain ⟨v, hv⟩ := hz
  rw [AlgebraTensorModule.lTensor_comp, LinearMap.comp_apply, ← hv, ← LinearMap.comp_apply,
    ← AlgebraTensorModule.lTensor_comp, hj, map_zero, LinearMap.zero_apply]

/-- Let `B` be the pushout of `S` and `A` over `R`. Let `ρ : M ⟶ N` be `R`-linear into an
`A`-module, `τ : N ⟶ Q` `A`-linear into a `B`-module with injective `B`-linear extension, `σ : M ⟶
K` `R`-linear into an `S`-module and `π : K ⟶ Q` semilinear, with `τ ∘ ρ = π ∘ σ`. If the image in
`Q` of an element `z` of `S ⊗_R M` lies in the `B`-span of `τ(L)` for a submodule `L` of `N`, then
`z` maps to zero in `S ⊗_R (N / L)`. -/
theorem Algebra.IsPushout.lTensor_mkQ_comp_eq_zero
    {R S A B : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R S] [Algebra R A] [Algebra A B] [Algebra S B] [Algebra R B]
    [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R S A B]
    {M N Q K : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    [AddCommGroup Q] [Module B Q] [Module A Q] [IsScalarTower A B Q]
    [AddCommGroup K] [Module R K] [Module S K] [IsScalarTower R S K]
    (ρ : M →ₗ[R] N) (τ : N →ₗ[A] Q) (hτ : Function.Injective (τ.liftBaseChange B))
    (σ : M →ₗ[R] K) (π : K →ₛₗ[algebraMap S B] Q) (h : ∀ m, τ (ρ m) = π (σ m))
    (L : Submodule A N) (z : S ⊗[R] M)
    (hz : π (σ.liftBaseChange S z) ∈ Submodule.span B (τ '' L)) :
    AlgebraTensorModule.lTensor S S ((L.restrictScalars R).mkQ.comp ρ) z = 0 := by
  have hv : ∀ v : S ⊗[R] M, τ.liftBaseChange B ((Algebra.IsPushout.cancelBaseChange R S A B N).symm
      (AlgebraTensorModule.lTensor S S ρ v)) = π (σ.liftBaseChange S v) := by
    intro v
    induction v using TensorProduct.inductionOn with
    | tmul s m =>
      rw [AlgebraTensorModule.lTensor_tmul, Algebra.IsPushout.cancelBaseChange_symm_tmul,
        LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul, map_smulₛₗ, h]
    | add v v' hv hv' => rw [map_add, map_add, map_add, hv, hv', map_add, map_add]
  refine _root_.AlgebraicGeometry.Space.lTensor_mkQ_comp_eq_zero ρ _ (L.subtype.restrictScalars R)
    ?_ (Algebra.IsPushout.mem_range_lTensor_of_liftBaseChange_mem_span τ hτ L _ (hv z ▸ hz))
  ext l
  exact (Submodule.Quotient.mk_eq_zero _).2 l.2

/-- Let `e : A ⊗_R S ⟶ B` be an `R`-linear isomorphism with `e(a ⊗ s) = a s`. Then `B` is the
pushout of `S` and `A` over `R`. -/
theorem Algebra.isPushout_of_linearEquiv {R S A B : Type*} [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra R S] [Algebra R A] [Algebra A B] [Algebra S B]
    [Algebra R B] [IsScalarTower R A B] [IsScalarTower R S B] (e : A ⊗[R] S ≃ₗ[R] B)
    (he : ∀ a s, e (a ⊗ₜ s) = algebraMap A B a * algebraMap S B s) :
    Algebra.IsPushout R S A B := by
  let e₀ : S ⊗[R] A ≃ₗ[R] B := (TensorProduct.comm R S A).trans e
  have he₀ : ∀ s a, e₀ (s ⊗ₜ a) = algebraMap A B a * algebraMap S B s := fun s a ↦ he a s
  let e' : S ⊗[R] A ≃ₗ[S] B :=
    { e₀ with
      map_smul' := fun c x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul s a =>
          change e₀ (c • (s ⊗ₜ a)) = c • e₀ (s ⊗ₜ a)
          rw [TensorProduct.smul_tmul', he₀, he₀, smul_eq_mul, Algebra.smul_def, map_mul]
          ring
        | add x y hx hy =>
          change e₀ (c • (x + y)) = c • e₀ (x + y)
          rw [smul_add, map_add, map_add, smul_add]
          exact congrArg₂ (· + ·) hx hy }
  refine ⟨IsBaseChange.of_equiv e' fun a ↦ ?_⟩
  change e₀ (1 ⊗ₜ a) = algebraMap A B a
  rw [he₀, map_one, mul_one]

end BaseChange

/-! ### Restriction of sections, and membership along an equation -/

/-- If `x = y` and `y ∈ p`, then `x ∈ p`. -/
theorem mem_of_eq_of_mem {A M : Type*} [SetLike A M] {p : A} {x y : M} (h : x = y)
    (hy : y ∈ p) : x ∈ p :=
  h ▸ hy

/-- The restriction of the sections of a module along a morphism of étale charts, as a semilinear
map. -/
def chartRes (F : Modules.{u, u} B S hS X hX) {V Y : SmallEtale B S hS X} (b : Y ⟶ V) :
    F.val.obj (op V) →ₛₗ[chartRestrict (hF := hX) b] F.val.obj (op Y) :=
  F.val.restrictₛₗ b.op

/-- The map `chartRes F b` is the restriction of `F` along `b`. -/
theorem chartRes_apply (F : Modules.{u, u} B S hS X hX) {V Y : SmallEtale B S hS X} (b : Y ⟶ V)
    (x : F.val.obj (op V)) : chartRes F b x = F.val.map b.op x :=
  rfl

/-- The restriction along `g` and then along `h` is the restriction along `h ≫ g`. -/
theorem modules_map_map (F : Modules.{u, u} B S hS X hX) {Y Y' Y'' : SmallEtale B S hS X}
    (g : Y' ⟶ Y) (h : Y'' ⟶ Y') (x : F.val.obj (op Y)) :
    chartRes F h (chartRes F g x) = chartRes F (h ≫ g) x :=
  (F.val.map_comp_apply g.op h.op x).symm

/-- The restrictions along equal morphisms are equal. -/
theorem modules_map_congr (F : Modules.{u, u} B S hS X hX) {Y Y' : SmallEtale B S hS X}
    {g g' : Y' ⟶ Y} (h : g = g') (x : F.val.obj (op Y)) :
    chartRes F g x = chartRes F g' x := by
  subst h
  rfl

/-! ### The span of the restrictions of a submodule -/

/-- The submodule of `F(Y)` spanned by the restrictions along `b : Y ⟶ V` of the elements of a
submodule `M'` of `F(V)`. -/
def chartSpan (F : Modules.{u, u} B S hS X hX) {V Y : SmallEtale B S hS X} (b : Y ⟶ V)
    (M' : Submodule (chartRing B S hS X hX V) (F.val.obj (op V))) :
    Submodule (chartRing B S hS X hX Y) (F.val.obj (op Y)) :=
  Submodule.span _ ((fun m ↦ chartRes F b m) '' (M' : Set (F.val.obj (op V))))

/-- The spans of the restrictions along equal morphisms are equal. -/
theorem chartSpan_congr (F : Modules.{u, u} B S hS X hX) {V Y : SmallEtale B S hS X}
    {b b' : Y ⟶ V} (h : b = b')
    (M' : Submodule (chartRing B S hS X hX V) (F.val.obj (op V))) :
    chartSpan F b M' = chartSpan F b' M' := by
  subst h
  rfl

/-- The restriction of an element of `M'` lies in the span of the restrictions. -/
theorem map_mem_chartSpan_of_mem (F : Modules.{u, u} B S hS X hX) {V Y : SmallEtale B S hS X}
    (b : Y ⟶ V) (M' : Submodule (chartRing B S hS X hX V) (F.val.obj (op V)))
    {m : F.val.obj (op V)} (hm : m ∈ M') :
    chartRes F b m ∈ chartSpan F b M' :=
  Submodule.subset_span ⟨m, hm, rfl⟩

/-- The restriction along `g` and then along `h` is the restriction along `k` if `h ≫ g = k`. -/
private theorem chartRes_chartRes_of_comp_eq (F : Modules.{u, u} B S hS X hX)
    {Y Y' Y'' : SmallEtale B S hS X} {g : Y' ⟶ Y} {h : Y'' ⟶ Y'} {k : Y'' ⟶ Y} (hk : h ≫ g = k)
    (x : F.val.obj (op Y)) : chartRes F h (chartRes F g x) = chartRes F k x := by
  subst hk
  exact modules_map_map F g h x

/-- Restriction maps the span of a set into the span of its image. -/
private theorem chartRes_mem_span_image (F : Modules.{u, u} B S hS X hX)
    {V Y : SmallEtale B S hS X} (b : Y ⟶ V) {s : Set (F.val.obj (op V))} {x : F.val.obj (op V)}
    (hx : x ∈ Submodule.span (chartRing B S hS X hX V) s) :
    chartRes F b x ∈ Submodule.span (chartRing B S hS X hX Y) ((fun m ↦ chartRes F b m) '' s) :=
  Submodule.span_le (p := (Submodule.span _ ((fun m ↦ chartRes F b m) '' s)).comap (chartRes F b))
    |>.2 (fun y hy ↦ Submodule.subset_span ⟨y, hy, rfl⟩) hx

/-- The restriction along `d` maps the span of the restrictions along `b` into that of the
restrictions along `d ≫ b`. -/
theorem map_mem_chartSpan (F : Modules.{u, u} B S hS X hX) {V Y Y' : SmallEtale B S hS X}
    (b : Y ⟶ V) (d : Y' ⟶ Y) (M' : Submodule (chartRing B S hS X hX V) (F.val.obj (op V)))
    {x : F.val.obj (op Y)} (hx : x ∈ chartSpan F b M') :
    chartRes F d x ∈ chartSpan F (d ≫ b) M' := by
  refine Submodule.span_le.2 ?_ (chartRes_mem_span_image F d hx)
  rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
  exact mem_of_eq_of_mem (modules_map_map F b d m) (map_mem_chartSpan_of_mem F _ M' hm)

/-- If `M₁ ≤ M₂`, then the span of the restrictions of `M₁` lies in that of `M₂`. -/
theorem chartSpan_mono (F : Modules.{u, u} B S hS X hX) {V Y : SmallEtale B S hS X} (b : Y ⟶ V)
    {M₁ M₂ : Submodule (chartRing B S hS X hX V) (F.val.obj (op V))} (h : M₁ ≤ M₂) :
    chartSpan F b M₁ ≤ chartSpan F b M₂ :=
  Submodule.span_mono (Set.image_mono h)

/-! ### The sieve of local membership and the submodule it defines -/

/-- For `a : Q ⟶ W` and `b : Q ⟶ V₀`, the sieve of the morphisms `c : Y ⟶ Q` for which the
restriction of `f` along `c ≫ a` lies in the span of the restrictions of `M'` along `c ≫ b`. -/
def chartSpanSieve (F : Modules.{u, u} B S hS X hX) {V₀ : SmallEtale B S hS X}
    (M' : Submodule (chartRing B S hS X hX V₀) (F.val.obj (op V₀)))
    {W Q : SmallEtale B S hS X} (f : F.val.obj (op W)) (a : Q ⟶ W) (b : Q ⟶ V₀) : Sieve Q where
  arrows Y c := chartRes F (c ≫ a) f ∈ chartSpan F (c ≫ b) M'
  downward_closed {Y Y'} c hc d := by
    have h := map_mem_chartSpan F (c ≫ b) d M' hc
    refine (chartSpan_congr F (Category.assoc d c b).symm M').le ?_
    refine mem_of_eq_of_mem ?_ h
    exact (modules_map_congr F (Category.assoc d c a) f).trans (modules_map_map F _ d f).symm

/-- The sections `f` over `W` whose restriction along every `a : Q ⟶ W` lies, locally on `Q`, in the
span of the restrictions of `M'` along every `b : Q ⟶ V₀`. -/
def chartSpanSections (F : Modules.{u, u} B S hS X hX) {V₀ : SmallEtale B S hS X}
    (M' : Submodule (chartRing B S hS X hX V₀) (F.val.obj (op V₀))) (W : SmallEtale B S hS X) :
    Submodule (chartRing B S hS X hX W) (F.val.obj (op W)) where
  carrier := {f | ∀ (Q : SmallEtale B S hS X) (a : Q ⟶ W) (b : Q ⟶ V₀),
    chartSpanSieve F M' f a b ∈ SmallEtale.topology B S hS X Q}
  add_mem' {f g} hf hg Q a b := by
    refine (SmallEtale.topology B S hS X).superset_covering ?_
      ((SmallEtale.topology B S hS X).intersection_covering (hf Q a b) (hg Q a b))
    rintro Y c ⟨h₁, h₂⟩
    exact mem_of_eq_of_mem (map_add _ f g) (add_mem h₁ h₂)
  zero_mem' Q a b := by
    refine (SmallEtale.topology B S hS X).superset_covering ?_
      ((SmallEtale.topology B S hS X).top_mem Q)
    intro Y c _
    exact mem_of_eq_of_mem (map_zero _) (zero_mem _)
  smul_mem' r f hf Q a b := by
    refine (SmallEtale.topology B S hS X).superset_covering ?_ (hf Q a b)
    intro Y c hc
    exact mem_of_eq_of_mem ((chartRes F (c ≫ a)).map_smulₛₗ r f) (Submodule.smul_mem _ _ hc)

/-- A section `f` over `W` lies in `chartSpanSections F M' W` if and only if the sieve
`chartSpanSieve F M' f a b` covers `Q` for all `a : Q ⟶ W` and `b : Q ⟶ V₀`. -/
theorem mem_chartSpanSections (F : Modules.{u, u} B S hS X hX) {V₀ : SmallEtale B S hS X}
    (M' : Submodule (chartRing B S hS X hX V₀) (F.val.obj (op V₀))) {W : SmallEtale B S hS X}
    (f : F.val.obj (op W)) :
    f ∈ chartSpanSections F M' W ↔ ∀ (Q : SmallEtale B S hS X) (a : Q ⟶ W) (b : Q ⟶ V₀),
      chartSpanSieve F M' f a b ∈ SmallEtale.topology B S hS X Q :=
  Iff.rfl

/-- The sieve of the restriction of `f` along `g` at `a` is the sieve of `f` at `a ≫ g`. -/
theorem chartSpanSieve_map (F : Modules.{u, u} B S hS X hX) {V₀ : SmallEtale B S hS X}
    (M' : Submodule (chartRing B S hS X hX V₀) (F.val.obj (op V₀)))
    {W W' Q : SmallEtale B S hS X} (f : F.val.obj (op W)) (g : W' ⟶ W) (a : Q ⟶ W')
    (b : Q ⟶ V₀) :
    chartSpanSieve F M' (chartRes F g f) a b = chartSpanSieve F M' f (a ≫ g) b := by
  ext Y c
  change chartRes F (c ≫ a) (chartRes F g f) ∈ chartSpan F (c ≫ b) M' ↔
    chartRes F (c ≫ a ≫ g) f ∈ chartSpan F (c ≫ b) M'
  have h : chartRes F (c ≫ a) (chartRes F g f) = chartRes F (c ≫ a ≫ g) f :=
    chartRes_chartRes_of_comp_eq F (Category.assoc c a g) f
  exact ⟨fun hx ↦ mem_of_eq_of_mem h.symm hx, fun hx ↦ mem_of_eq_of_mem h hx⟩

/-- The submodule of `F` with sections `chartSpanSections F M' W` over `W`. -/
def chartSpanSubmodule (F : Modules.{u, u} B S hS X hX) {V₀ : SmallEtale B S hS X}
    (M' : Submodule (chartRing B S hS X hX V₀) (F.val.obj (op V₀))) : F.Submodule where
  obj W := chartSpanSections F M' W.unop
  map {W W'} g f hf Q a b := by
    change chartSpanSieve F M' (chartRes F g.unop f) a b ∈ _
    exact (chartSpanSieve_map F M' f g.unop a b).symm ▸ hf Q (a ≫ g.unop) b
  isSheaf W s hs Q a b := by
    have hpb := (SmallEtale.topology B S hS X).pullback_stable a hs
    refine (SmallEtale.topology B S hS X).transitive hpb _ ?_
    intro Y d hd
    have hmem : chartRes F (d ≫ a) s ∈ chartSpanSections F M' Y := hd
    refine (SmallEtale.topology B S hS X).superset_covering ?_ (hmem Y (𝟙 Y) (d ≫ b))
    intro Y' c hc
    have hc' : chartRes F (c ≫ 𝟙 Y) (chartRes F (d ≫ a) s) ∈
        chartSpan F (c ≫ d ≫ b) M' := hc
    change chartRes F ((c ≫ d) ≫ a) s ∈ chartSpan F ((c ≫ d) ≫ b) M'
    refine (chartSpan_congr F (Category.assoc c d b).symm M').le ?_
    refine mem_of_eq_of_mem ?_ hc'
    refine (modules_map_congr F (Category.assoc c d a) s).trans ?_
    refine (modules_map_map F (d ≫ a) c s).symm.trans ?_
    exact modules_map_congr F (Category.comp_id c).symm _

/-- The sections of `chartSpanSubmodule F M'` over `W` are `chartSpanSections F M' W`. -/
theorem mem_chartSpanSubmodule_obj (F : Modules.{u, u} B S hS X hX) {V₀ : SmallEtale B S hS X}
    (M' : Submodule (chartRing B S hS X hX V₀) (F.val.obj (op V₀))) {W : SmallEtale B S hS X}
    (f : F.val.obj (op W)) :
    f ∈ (chartSpanSubmodule F M').obj (op W) ↔ f ∈ chartSpanSections F M' W :=
  ⟨id, id⟩

/-! ### The tests over a finite affine cover of a product -/

/-- The product of two affine étale charts of a quasi-separated algebraic space has a finite
covering by affine charts. -/
theorem exists_finite_affine_cover_prod
    (hqs : IsAbsolutelyQuasiSeparated B S hS X) {W V : SmallEtale B S hS X}
    (hW : IsAffine (chartScheme W)) (hV : IsAffine (chartScheme V)) :
    ∃ (ι : Type u) (_ : Finite ι) (P : ι → SmallEtale B S hS X) (q : ∀ i, P i ⟶ W ⨯ V),
      (∀ i, IsAffine (chartScheme (P i))) ∧
        Sieve.ofArrows P q ∈ SmallEtale.topology B S hS X (W ⨯ V) := by
  have hc : CompactSpace (chartScheme (W ⨯ V)) :=
    SmallEtale.compactSpace_prod B S hS X hqs W V inferInstance inferInstance
  have hcomp : IsCompact ((⊤ : (chartScheme (W ⨯ V)).Opens) : Set (chartScheme (W ⨯ V))) := by
    rw [TopologicalSpace.Opens.coe_top]
    exact isCompact_univ
  obtain ⟨s, hs, hsU⟩ := (isCompact_iff_finite_and_eq_biUnion_affineOpens
    (X := chartScheme (W ⨯ V)) (U := ⊤)).1 hcomp
  refine ⟨s, hs.to_subtype, fun i ↦ openChart B S hS X (W ⨯ V) i.1.1,
    fun i ↦ openChartInclusion B S hS X (W ⨯ V) i.1.1, fun i ↦ i.1.2, ?_⟩
  apply ofArrows_openChartInclusion_mem_topology
  rw [hsU, iSup_subtype']

/-- The span of the restrictions of a span is the span of the restrictions of its generators. -/
theorem chartSpan_span (F : Modules.{u, u} B S hS X hX) {V Y : SmallEtale B S hS X} (b : Y ⟶ V)
    (t : Set (F.val.obj (op V))) :
    chartSpan F b (Submodule.span _ t) =
      Submodule.span _ ((fun m ↦ chartRes F b m) '' t) := by
  refine le_antisymm ?_ (Submodule.span_mono (Set.image_mono Submodule.subset_span))
  rw [chartSpan, Submodule.span_le]
  rintro _ ⟨m, hm, rfl⟩
  exact chartRes_mem_span_image F b hm

/-- Let `F` be cartesian on affine charts and `M'` finitely generated. For an affine chart `P` with
morphisms `a : P ⟶ W` and `b : P ⟶ V₀`, the restriction along `a` of an element of
`chartSpanSections F M' W` lies in the span of the restrictions of `M'` along `b`. -/
theorem restrict_mem_chartSpan_of_mem (F : Modules.{u, u} B S hS X hX)
    (hF : IsCartesianOnAffineCharts F) {V₀ : SmallEtale B S hS X}
    {M' : Submodule (chartRing B S hS X hX V₀) (F.val.obj (op V₀))} (hM' : M'.FG)
    {W P : SmallEtale B S hS X} (hP : IsAffine (chartScheme P)) (a : P ⟶ W) (b : P ⟶ V₀)
    {x : F.val.obj (op W)} (hx : x ∈ chartSpanSections F M' W) :
    chartRes F a x ∈ chartSpan F b M' := by
  obtain ⟨t, rfl⟩ := hM'
  obtain ⟨n, z, φ, hzaff, hzT, hff⟩ :=
    exists_finite_affine_faithfullyFlat_pi_le B S hS X hX hP (hx P a b)
  have hτ : Submodule.span (chartRing B S hS X hX P)
      (Set.range fun m : t ↦ chartRes F b (m : F.val.obj (op V₀))) ≤
        chartSpan F b (Submodule.span _ (t : Set (F.val.obj (op V₀)))) := by
    refine (chartSpan_span F b _).ge.trans' (Submodule.span_mono ?_)
    rintro _ ⟨m, rfl⟩
    exact ⟨m, m.2, rfl⟩
  refine hτ (mem_span_of_forall_restrict_mem_span F hF hP φ hzaff hff
    (fun m : t ↦ chartRes F b (m : F.val.obj (op V₀))) fun i ↦ ?_)
  have hi : chartRes F (φ i ≫ a) x ∈
      chartSpan F (φ i ≫ b) (Submodule.span _ (t : Set (F.val.obj (op V₀)))) := hzT i
  refine mem_of_eq_of_mem (modules_map_map F a (φ i) x) ?_
  refine Submodule.span_le.2 ?_ ((chartSpan_span F (φ i ≫ b) _).le hi)
  rintro _ ⟨m, hm, rfl⟩
  exact Submodule.subset_span ⟨⟨m, hm⟩, (modules_map_map F b (φ i) m)⟩

/-- Let the charts `P i` cover `W ⨯ V₀`. If the restriction of `x` to every `P i` lies in the span
of the restrictions of `M'`, then `x` lies in `chartSpanSections F M' W`. -/
theorem mem_chartSpanSections_of_cover (F : Modules.{u, u} B S hS X hX)
    {V₀ : SmallEtale B S hS X} (M' : Submodule (chartRing B S hS X hX V₀) (F.val.obj (op V₀)))
    {W : SmallEtale B S hS X} {ι : Type*} (P : ι → SmallEtale B S hS X) (q : ∀ i, P i ⟶ W ⨯ V₀)
    (hq : Sieve.ofArrows P q ∈ SmallEtale.topology B S hS X (W ⨯ V₀)) {x : F.val.obj (op W)}
    (hx : ∀ i, chartRes F (q i ≫ prod.fst) x ∈ chartSpan F (q i ≫ prod.snd) M') :
    x ∈ chartSpanSections F M' W := by
  intro Q a b
  have hpb := (SmallEtale.topology B S hS X).pullback_stable (prod.lift a b) hq
  refine (SmallEtale.topology B S hS X).superset_covering ?_ hpb
  intro Y d hd
  obtain ⟨i, e, he⟩ := (Sieve.mem_ofArrows_iff P q (d ≫ prod.lift a b)).1 hd
  have ha : e ≫ q i ≫ prod.fst = d ≫ a := by
    rw [← Category.assoc, ← he, Category.assoc, prod.lift_fst]
  have hb : e ≫ q i ≫ prod.snd = d ≫ b := by
    rw [← Category.assoc, ← he, Category.assoc, prod.lift_snd]
  change chartRes F (d ≫ a) x ∈ chartSpan F (d ≫ b) M'
  refine (chartSpan_congr F hb M').le ?_
  refine mem_of_eq_of_mem (chartRes_chartRes_of_comp_eq F ha x).symm ?_
  exact map_mem_chartSpan F _ e M' (hx i)

/-- A finitely generated submodule of the span of the image of a set `s` lies in the span of the
image of a finite subset of `s`. -/
private theorem exists_finset_subset_le_span_image {R N M : Type*} [Semiring R]
    [AddCommMonoid N] [Module R N] (f : M → N) {s : Set M} {L : Submodule R N} (hL : L.FG)
    (h : L ≤ Submodule.span R (f '' s)) :
    ∃ t : Finset M, ↑t ⊆ s ∧ L ≤ Submodule.span R (f '' (t : Set M)) := by
  classical
  obtain ⟨G, rfl⟩ := hL
  obtain ⟨T, hT, hGT⟩ := Submodule.subset_span_finite_of_subset_span (Submodule.span_le.1 h)
  obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hT
  exact ⟨t, ht, Submodule.span_le.2 (by rwa [Finset.coe_image] at hGT)⟩

/-- Let `F` be cartesian on affine charts, `V₀` affine and `W ⨯ V₀` covered by finitely many affine
charts. Every section of `F` over `W` lies in `chartSpanSections F M' W` for a finitely generated
`M'`. -/
theorem exists_fg_mem_chartSpanSections (F : Modules.{u, u} B S hS X hX)
    (hF : IsCartesianOnAffineCharts F) {V₀ : SmallEtale B S hS X}
    (hV₀ : IsAffine (chartScheme V₀)) {W : SmallEtale B S hS X} {ι : Type*} [Finite ι]
    (P : ι → SmallEtale B S hS X) (q : ∀ i, P i ⟶ W ⨯ V₀)
    (hP : ∀ i, IsAffine (chartScheme (P i)))
    (hq : Sieve.ofArrows P q ∈ SmallEtale.topology B S hS X (W ⨯ V₀)) (x : F.val.obj (op W)) :
    ∃ M' : Submodule (chartRing B S hS X hX V₀) (F.val.obj (op V₀)), M'.FG ∧
      x ∈ chartSpanSections F M' W := by
  classical
  have hgen : ∀ i, ∃ t : Finset (F.val.obj (op V₀)),
      chartRes F (q i ≫ prod.fst) x ∈
        Submodule.span (chartRing B S hS X hX (P i))
          ((fun m ↦ chartRes F (q i ≫ prod.snd) m) '' (t : Set _)) := by
    intro i
    have htop := (surjective_sectionsBaseChange_iff F (q i ≫ prod.snd)).1
      (hF V₀ (P i) hV₀ (hP i) (q i ≫ prod.snd)).2
    have hmem : chartRes F (q i ≫ prod.fst) x ∈ Submodule.span
        (chartRing B S hS X hX (P i))
        ((fun m ↦ chartRes F (q i ≫ prod.snd) m) '' (Set.univ : Set (F.val.obj (op V₀)))) := by
      rw [Set.image_univ]
      change _ ∈ Submodule.span _ (Set.range fun m ↦ chartRestrictLinear F (q i ≫ prod.snd) m)
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨t, -, ht⟩ := exists_finset_subset_le_span_image _ (Submodule.fg_span_singleton _)
      ((Submodule.span_singleton_le_iff_mem _ _).2 hmem)
    exact ⟨t, (Submodule.span_singleton_le_iff_mem _ _).1 ht⟩
  choose t ht using hgen
  have := Fintype.ofFinite ι
  refine ⟨Submodule.span _ (⋃ i, (t i : Set (F.val.obj (op V₀)))), ?_, ?_⟩
  · refine ⟨Finset.univ.biUnion t, ?_⟩
    simp
  · refine mem_chartSpanSections_of_cover F _ P q hq fun i ↦ ?_
    refine (chartSpan_span F _ _).ge (Submodule.span_mono (Set.image_mono ?_) (ht i))
    exact Set.subset_iUnion (fun i ↦ (t i : Set (F.val.obj (op V₀)))) i

/-! ### The submodule is cartesian on affine charts -/

/-- The inclusion of `chartSpanSubmodule F M'` in `F` is compatible with the base change of sections
along `W' ⟶ W`. -/
theorem subtype_sectionsBaseChange_chartSpanSubmodule (F : Modules.{u, u} B S hS X hX)
    {V₀ : SmallEtale B S hS X} (M' : Submodule (chartRing B S hS X hX V₀) (F.val.obj (op V₀)))
    {W W' : SmallEtale B S hS X} (f : W' ⟶ W)
    (u : letI := chartAlgebra (hF := hX) f
      TensorProduct (chartRing B S hS X hX W) (chartRing B S hS X hX W')
        ((chartSpanSubmodule F M').toSheafOfModules.val.obj (op W))) :
    letI := chartAlgebra (hF := hX) f
    (chartSpanSections F M' W').subtype
        (sectionsBaseChange (chartSpanSubmodule F M').toSheafOfModules f u) =
      sectionsBaseChange F f (AlgebraTensorModule.lTensor (chartRing B S hS X hX W')
        (chartRing B S hS X hX W') (chartSpanSections F M' W).subtype u) := by
  let := chartAlgebra (hF := hX) f
  induction u using TensorProduct.inductionOn with
  | tmul r k => rfl
  | add u v hu hv =>
    exact ((congrArg (chartSpanSections F M' W').subtype (map_add _ u v)).trans
      (map_add _ _ _)).trans ((congrArg₂ (· + ·) hu hv).trans
        (((congrArg (sectionsBaseChange F f) (map_add _ u v)).trans (map_add _ _ _)).symm))

/-- For a cartesian square of affine charts, the ring of functions on the fibre product is the
pushout of the rings of functions. -/
theorem isPushout_chartRing_of_isPullback {W P W' T : SmallEtale B S hS X} {pr₁ : T ⟶ P}
    {pr₂ : T ⟶ W'} {a : P ⟶ W} {f : W' ⟶ W} (h : IsPullback pr₁ pr₂ a f)
    (hW : IsAffine (chartScheme W)) (hP : IsAffine (chartScheme P))
    (hW' : IsAffine (chartScheme W')) :
    letI := chartAlgebra (hF := hX) f
    letI := chartAlgebra (hF := hX) a
    letI := chartAlgebra (hF := hX) pr₁
    letI := chartAlgebra (hF := hX) pr₂
    letI := chartAlgebra (hF := hX) (pr₁ ≫ a)
    ∃ (_ : IsScalarTower (chartRing B S hS X hX W) (chartRing B S hS X hX P)
        (chartRing B S hS X hX T))
      (_ : IsScalarTower (chartRing B S hS X hX W) (chartRing B S hS X hX W')
        (chartRing B S hS X hX T)),
      Algebra.IsPushout (chartRing B S hS X hX W) (chartRing B S hS X hX W')
        (chartRing B S hS X hX P) (chartRing B S hS X hX T) := by
  let := chartAlgebra (hF := hX) f
  let := chartAlgebra (hF := hX) a
  let := chartAlgebra (hF := hX) pr₁
  let := chartAlgebra (hF := hX) pr₂
  let := chartAlgebra (hF := hX) (pr₁ ≫ a)
  have h₁ : IsScalarTower (chartRing B S hS X hX W) (chartRing B S hS X hX P)
      (chartRing B S hS X hX T) :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      RingHom.congr_fun (chartRestrict_comp (hF := hX) a pr₁) x
  have h₂ : IsScalarTower (chartRing B S hS X hX W) (chartRing B S hS X hX W')
      (chartRing B S hS X hX T) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      change chartRestrict (hF := hX) (pr₁ ≫ a) x =
        chartRestrict (hF := hX) pr₂ (chartRestrict (hF := hX) f x)
      rw [h.w]
      exact RingHom.congr_fun (chartRestrict_comp (hF := hX) f pr₂) x
  obtain ⟨e, he⟩ := SmallEtale.exists_tensorEquiv_chartRing_of_isPullback (hF := hX) h hW hP hW'
  exact ⟨h₁, h₂, Algebra.isPushout_of_linearEquiv e he⟩

/-- Let `F` be cartesian on affine charts, `M'` finitely generated, `f : W' ⟶ W` a morphism of
affine charts and `z` an element of `𝒪(W') ⊗ F(W)` whose image in `F(W')` lies in `chartSpanSections
F M' W'`. For an affine chart `P` with morphisms `a : P ⟶ W` and `b : P ⟶ V₀`, the restriction `F(W)
⟶ F(P)` modulo the span of the restrictions of `M'` maps `z` to zero. -/
theorem lTensor_mkQ_chartRestrictLinear_eq_zero (F : Modules.{u, u} B S hS X hX)
    (hF : IsCartesianOnAffineCharts F) {V₀ : SmallEtale B S hS X}
    {M' : Submodule (chartRing B S hS X hX V₀) (F.val.obj (op V₀))} (hM' : M'.FG)
    {W W' P : SmallEtale B S hS X} (hW : IsAffine (chartScheme W))
    (hW' : IsAffine (chartScheme W')) (hP : IsAffine (chartScheme P)) (f : W' ⟶ W) (a : P ⟶ W)
    (b : P ⟶ V₀) :
    letI := chartAlgebra (hF := hX) f
    letI := chartAlgebra (hF := hX) a
    letI := chartSectionsModule F a
    haveI := chartSections_isScalarTower F a
    ∀ z : TensorProduct (chartRing B S hS X hX W) (chartRing B S hS X hX W') (F.val.obj (op W)),
      sectionsBaseChange F f z ∈ chartSpanSections F M' W' →
        AlgebraTensorModule.lTensor (chartRing B S hS X hX W') (chartRing B S hS X hX W')
          (((chartSpan F b M').restrictScalars (chartRing B S hS X hX W)).mkQ.comp
            (chartRestrictLinear F a)) z = 0 := by
  let := chartAlgebra (hF := hX) f
  let := chartAlgebra (hF := hX) a
  let := chartSectionsModule F a
  have := chartSections_isScalarTower F a
  intro z hz
  have hpb := IsPullback.of_hasPullback a f
  let pr₁ := pullback.fst a f
  let pr₂ := pullback.snd a f
  have hT : IsAffine (chartScheme (pullback a f)) :=
    SmallEtale.isAffine_of_isPullback_charts hpb hW hP hW'
  let := chartAlgebra (hF := hX) pr₁
  let := chartAlgebra (hF := hX) pr₂
  let := chartAlgebra (hF := hX) (pr₁ ≫ a)
  obtain ⟨_, _, _⟩ := isPushout_chartRing_of_isPullback (hX := hX) hpb hW hP hW'
  let := chartSectionsModule F pr₁
  have := chartSections_isScalarTower F pr₁
  let := chartSectionsModule F f
  have := chartSections_isScalarTower F f
  refine Algebra.IsPushout.lTensor_mkQ_comp_eq_zero (chartRestrictLinear F a)
    (chartRestrictLinear F pr₁) (hF P _ hP hT pr₁).1 (chartRestrictLinear F f) (chartRes F pr₂)
    (fun m ↦ (modules_map_map F a pr₁ m).trans
      ((modules_map_congr F hpb.w m).trans (modules_map_map F f pr₂ m).symm)) _ z ?_
  refine Submodule.span_le.2 ?_ (restrict_mem_chartSpan_of_mem F hF hM' hT pr₂ (pr₁ ≫ b) hz)
  rintro _ ⟨m, hm, rfl⟩
  exact Submodule.subset_span ⟨chartRes F b m, map_mem_chartSpan_of_mem F _ M' hm,
    modules_map_map F b pr₁ m⟩

/-- Let `X` be quasi-separated, `V₀` affine, `F` cartesian on affine charts, `M'` finitely generated
and `f : W' ⟶ W` a morphism of affine charts. An element of `𝒪(W') ⊗ F(W)` whose image in `F(W')`
lies in `chartSpanSections F M' W'` comes from `𝒪(W') ⊗ chartSpanSections F M' W`. -/
theorem mem_range_lTensor_chartSpanSections
    (hqs : IsAbsolutelyQuasiSeparated B S hS X) (F : Modules.{u, u} B S hS X hX)
    (hF : IsCartesianOnAffineCharts F) {V₀ : SmallEtale B S hS X}
    (hV₀ : IsAffine (chartScheme V₀))
    {M' : Submodule (chartRing B S hS X hX V₀) (F.val.obj (op V₀))} (hM' : M'.FG)
    {W W' : SmallEtale B S hS X} (hW : IsAffine (chartScheme W))
    (hW' : IsAffine (chartScheme W')) (f : W' ⟶ W) :
    letI := chartAlgebra (hF := hX) f
    ∀ z : TensorProduct (chartRing B S hS X hX W) (chartRing B S hS X hX W') (F.val.obj (op W)),
      sectionsBaseChange F f z ∈ chartSpanSections F M' W' →
        z ∈ LinearMap.range (AlgebraTensorModule.lTensor (chartRing B S hS X hX W')
          (chartRing B S hS X hX W') (chartSpanSections F M' W).subtype) := by
  let := chartAlgebra (hF := hX) f
  intro z hz
  have : Module.Flat (chartRing B S hS X hX W) (chartRing B S hS X hX W') :=
    flat_chartRestrict_of_isAffine f hW hW'
  obtain ⟨ι, hι, P, q, hP, hq⟩ := exists_finite_affine_cover_prod hqs hW hV₀
  let algP (i) : Algebra (chartRing B S hS X hX W) (chartRing B S hS X hX (P i)) :=
    chartAlgebra (hF := hX) (q i ≫ prod.fst)
  let modN (i) : Module (chartRing B S hS X hX W) (F.val.obj (op (P i))) :=
    chartSectionsModule F (q i ≫ prod.fst)
  have towN (i) := chartSections_isScalarTower F (q i ≫ prod.fst)
  let ψ (i) := ((chartSpan F (q i ≫ prod.snd) M').restrictScalars
    (chartRing B S hS X hX W)).mkQ.comp (chartRestrictLinear F (q i ≫ prod.fst))
  have hker : LinearMap.ker (LinearMap.pi ψ) ≤ chartSpanSections F M' W := fun x hx ↦
    mem_chartSpanSections_of_cover F M' P q hq fun i ↦
      (Submodule.Quotient.mk_eq_zero _).1 (congrFun (LinearMap.mem_ker.1 hx) i : ψ i x = 0)
  obtain ⟨v, hv⟩ := Module.Flat.mem_range_lTensor_ker (LinearMap.pi ψ) (lTensor_pi_eq_zero ψ fun i ↦
    lTensor_mkQ_chartRestrictLinear_eq_zero F hF hM' hW hW' (hP i) f (q i ≫ prod.fst)
      (q i ≫ prod.snd) z hz)
  exact ⟨AlgebraTensorModule.lTensor (chartRing B S hS X hX W') (chartRing B S hS X hX W')
      (Submodule.inclusion hker) v,
    (LinearMap.congr_fun (AlgebraTensorModule.lTensor_comp (A := chartRing B S hS X hX W')
      (M := chartRing B S hS X hX W') (chartSpanSections F M' W).subtype
        (Submodule.inclusion hker)) v).symm.trans hv⟩

/-- Let `X` be quasi-separated, `F` cartesian on affine charts, `V₀` affine and `M'` finitely
generated. Then `chartSpanSubmodule F M'` is cartesian on affine charts. -/
theorem isCartesianOnAffineCharts_chartSpanSubmodule
    (hqs : IsAbsolutelyQuasiSeparated B S hS X) (F : Modules.{u, u} B S hS X hX)
    (hF : IsCartesianOnAffineCharts F) {V₀ : SmallEtale B S hS X}
    (hV₀ : IsAffine (chartScheme V₀))
    {M' : Submodule (chartRing B S hS X hX V₀) (F.val.obj (op V₀))} (hM' : M'.FG) :
    IsCartesianOnAffineCharts (chartSpanSubmodule F M').toSheafOfModules := by
  intro W W' hW hW' f
  let := chartAlgebra (hF := hX) f
  have : Module.Flat (chartRing B S hS X hX W) (chartRing B S hS X hX W') :=
    flat_chartRestrict_of_isAffine f hW hW'
  have hcomm := subtype_sectionsBaseChange_chartSpanSubmodule F M' f
  refine ⟨fun u v huv ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · have h := congrArg (fun t ↦ (chartSpanSections F M' W').subtype t) huv
    simp only [hcomm] at h
    have hinj : Function.Injective (AlgebraTensorModule.lTensor (chartRing B S hS X hX W')
        (chartRing B S hS X hX W') (chartSpanSections F M' W).subtype) := by
      rw [AlgebraTensorModule.coe_lTensor]
      exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
    exact hinj ((hF W W' hW hW' f).1 h)
  · obtain ⟨z, hz⟩ := (hF W W' hW hW' f).2 y
    obtain ⟨u, rfl⟩ := mem_range_lTensor_chartSpanSections hqs F hF hV₀ hM' hW hW' f z (hz ▸ hy)
    exact ⟨u, Subtype.ext ((hcomm u).trans hz)⟩

/-! ### Finiteness of the submodule -/

/-- Let `chartSpanSubmodule F M'` be cartesian on affine charts. Its sections over an affine chart
`Y` are spanned by the restrictions of its sections over an affine chart `W`, for `Y ⟶ W`. -/
theorem chartSpanSections_le_span (F : Modules.{u, u} B S hS X hX) {V₀ : SmallEtale B S hS X}
    {M' : Submodule (chartRing B S hS X hX V₀) (F.val.obj (op V₀))}
    (hcart : IsCartesianOnAffineCharts (chartSpanSubmodule F M').toSheafOfModules)
    {W Y : SmallEtale B S hS X} (hW : IsAffine (chartScheme W)) (hY : IsAffine (chartScheme Y))
    (φ : Y ⟶ W) :
    chartSpanSections F M' Y ≤ Submodule.span (chartRing B S hS X hX Y)
      ((fun x ↦ chartRes F φ x) '' (chartSpanSections F M' W : Set (F.val.obj (op W)))) := by
  let := chartAlgebra (hF := hX) φ
  intro g hg
  obtain ⟨u, hu0⟩ := (hcart W Y hW hY φ).2 ⟨g, hg⟩
  have hgu : g = (chartSpanSections F M' Y).subtype
      (sectionsBaseChange (chartSpanSubmodule F M').toSheafOfModules φ u) :=
    (congrArg (chartSpanSections F M' Y).subtype hu0).symm
  rw [hgu, subtype_sectionsBaseChange_chartSpanSubmodule]
  clear hgu hu0
  induction u using TensorProduct.inductionOn with
  | tmul r k =>
    refine mem_of_eq_of_mem (sectionsBaseChange_tmul F φ r _) ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, by exact k.2, rfl⟩)
  | add u v hu hv =>
    exact mem_of_eq_of_mem ((congrArg _ (map_add _ u v)).trans (map_add _ _ _)) (add_mem hu hv)

/-- The ring of functions on an affine étale chart of a locally Noetherian algebraic space is
Noetherian. -/
theorem isNoetherianRing_chartRing_of_isAffine
    (hLN : HasEtaleLocalProperty B S hS X (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    {A : SmallEtale B S hS X} (hA : IsAffine (chartScheme A)) :
    IsNoetherianRing (chartRing B S hS X hX A) := by
  have _ := isLocallyNoetherian_chartScheme B S hS ⟨X, hX⟩ hLN A
  exact IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top (chartScheme A)⟩

/-- Let `X` be locally Noetherian, `F` cartesian on affine charts and `M'` finitely generated. The
sections of `chartSpanSubmodule F M'` over an affine chart with a morphism to `V₀` form a finitely
generated module. -/
theorem fg_chartSpanSections (F : Modules.{u, u} B S hS X hX) (hF : IsCartesianOnAffineCharts F)
    (hLN : HasEtaleLocalProperty B S hS X (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    {V₀ : SmallEtale B S hS X}
    {M' : Submodule (chartRing B S hS X hX V₀) (F.val.obj (op V₀))} (hM' : M'.FG)
    {Y : SmallEtale B S hS X} (hY : IsAffine (chartScheme Y)) (b : Y ⟶ V₀) :
    (chartSpanSections F M' Y).FG := by
  have _ := isNoetherianRing_chartRing_of_isAffine (hX := hX) hLN hY
  obtain ⟨t, ht⟩ := id hM'
  refine Submodule.FG.of_le (T := chartSpan F b M') ?_ fun x hx ↦ ?_
  · rw [← ht, chartSpan_span]
    exact Submodule.fg_span ((t.finite_toSet).image _)
  · exact mem_of_eq_of_mem (chartRestrictLinear_id F Y x).symm
      (restrict_mem_chartSpan_of_mem F hF hM' hY (𝟙 _) b hx)

/-- Let `X` be locally Noetherian and covered by `V₀`, let `F` and `chartSpanSubmodule F M'` be
cartesian on affine charts, and `M'` finitely generated. The sections of `chartSpanSubmodule F M'`
over an affine chart are spanned by finitely many of them. -/
theorem exists_span_eq_chartSpanSections (F : Modules.{u, u} B S hS X hX)
    (hF : IsCartesianOnAffineCharts F)
    (hLN : HasEtaleLocalProperty B S hS X (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    {V₀ : SmallEtale B S hS X}
    (hcov : (SmallEtale.topology B S hS X).CoversTop (fun _ : PUnit.{u + 2} ↦ V₀))
    {M' : Submodule (chartRing B S hS X hX V₀) (F.val.obj (op V₀))} (hM' : M'.FG)
    (hcart : IsCartesianOnAffineCharts (chartSpanSubmodule F M').toSheafOfModules)
    {W : SmallEtale B S hS X} (hW : IsAffine (chartScheme W)) :
    ∃ (n : ℕ) (s : Fin n → F.val.obj (op W)), (∀ j, s j ∈ chartSpanSections F M' W) ∧
      chartSpanSections F M' W ≤ Submodule.span (chartRing B S hS X hX W) (Set.range s) := by
  classical
  obtain ⟨n, z, φ, hzaff, hzT, hff⟩ :=
    exists_finite_affine_faithfullyFlat_pi_le B S hS X hX hW (hcov W)
  choose t ht hle using fun k ↦ exists_finset_subset_le_span_image (chartRes F (φ k))
    (fg_chartSpanSections F hF hLN hM' (hzaff k)
      ((Sieve.mem_ofObjects_iff _ (φ k)).1 (hzT k)).choose_spec.some)
    (chartSpanSections_le_span F hcart hW (hzaff k) (φ k))
  let T : Finset (F.val.obj (op W)) := Finset.univ.biUnion t
  have hT : (↑T : Set (F.val.obj (op W))) ⊆ chartSpanSections F M' W := by
    rw [Finset.coe_biUnion]
    exact Set.iUnion₂_subset fun k _ ↦ ht k
  refine ⟨T.card, fun j ↦ (T.equivFin.symm j : F.val.obj (op W)), fun j ↦ hT (by simp), ?_⟩
  refine fun x hx ↦ mem_span_of_forall_restrict_mem_span F hF hW φ hzaff hff _ fun k ↦ ?_
  refine Submodule.span_mono ?_ (hle k ((chartSpanSubmodule F M').map (φ k).op hx))
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨T.equivFin ⟨y, Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k, hy⟩⟩,
    congrArg (chartRes F (φ k)) (by simp)⟩

/-- Let the sections of `chartSpanSubmodule F M'` over the affine chart `A` be spanned by `s j`, and
let the submodule be cartesian on affine charts. Then its sections over an affine chart `A'` with a
morphism `h : A' ⟶ A` are spanned by the restrictions of the `s j`. -/
theorem chartSpanSections_le_span_range (F : Modules.{u, u} B S hS X hX)
    {V₀ : SmallEtale B S hS X} {M' : Submodule (chartRing B S hS X hX V₀) (F.val.obj (op V₀))}
    (hcart : IsCartesianOnAffineCharts (chartSpanSubmodule F M').toSheafOfModules)
    {A A' : SmallEtale B S hS X} (hA : IsAffine (chartScheme A)) (hA' : IsAffine (chartScheme A'))
    (h : A' ⟶ A) {n : ℕ} (s : Fin n → F.val.obj (op A))
    (hle : chartSpanSections F M' A ≤ Submodule.span (chartRing B S hS X hX A) (Set.range s)) :
    chartSpanSections F M' A' ≤
      Submodule.span (chartRing B S hS X hX A') (Set.range fun j ↦ chartRes F h (s j)) := by
  refine (chartSpanSections_le_span F hcart hA hA' h).trans (Submodule.span_le.2 ?_)
  rintro _ ⟨x, hx, rfl⟩
  have hx' := map_mem_chartSpan_of_mem F h _ (hle hx)
  rwa [chartSpan_span, ← Set.range_comp] at hx'

/-- Let `X` be locally Noetherian and covered by `V₀`, let `F` and `chartSpanSubmodule F M'` be
cartesian on affine charts, and `M'` finitely generated. Then `chartSpanSubmodule F M'` is of finite
type. -/
theorem isFiniteType_chartSpanSubmodule (F : Modules.{u, u} B S hS X hX)
    (hF : IsCartesianOnAffineCharts F)
    (hLN : HasEtaleLocalProperty B S hS X (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    {V₀ : SmallEtale B S hS X}
    (hcov : (SmallEtale.topology B S hS X).CoversTop (fun _ : PUnit.{u + 2} ↦ V₀))
    {M' : Submodule (chartRing B S hS X hX V₀) (F.val.obj (op V₀))} (hM' : M'.FG)
    (hcart : IsCartesianOnAffineCharts (chartSpanSubmodule F M').toSheafOfModules) :
    PresheafOfModules.IsFiniteType (smallEtaleRingedSite B S hS X hX).J
      (chartSpanSubmodule F M').toSheafOfModules.val := by
  classical
  refine ⟨⟨{A : SmallEtale B S hS X // IsAffine (chartScheme A)}, Subtype.val, ?_, ?_⟩⟩
  · intro Y
    obtain ⟨Sv, hSv, hfac⟩ := exists_covering_through_noetherianAffine B S hS X hX hLN Y
    refine (SmallEtale.topology B S hS X).superset_covering ?_ hSv
    intro Z h hh
    obtain ⟨A, l, -, ⟨hA, -⟩, -⟩ := hfac h hh
    exact ⟨⟨A, hA⟩, ⟨l⟩⟩
  · rintro ⟨A, hA⟩
    obtain ⟨n, s, hs, hle⟩ := exists_span_eq_chartSpanSections F hF hLN hcov hM' hcart hA
    refine ⟨n, fun j ↦ (⟨s j, hs j⟩ : chartSpanSections F M' A), ?_⟩
    intro V f t
    obtain ⟨Sv, hSv, hfac⟩ := exists_covering_through_noetherianAffine B S hS X hX hLN V
    refine ⟨Sv, hSv, fun W g hg ↦ ?_⟩
    obtain ⟨A', l, m, ⟨hA', -⟩, rfl⟩ := hfac g hg
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
      (chartSpanSections_le_span_range F hcart hA hA' (m ≫ f) s hle
        ((chartSpanSubmodule F M').map m.op t.2))
    refine ⟨fun j ↦ chartRestrict (hF := hX) l (c j), ?_⟩
    refine (chartSpanSections F M' W).injective_subtype ?_
    refine ((map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _)).trans ?_
    change ∑ j, chartRestrict (hF := hX) l (c j) • chartRes F ((l ≫ m) ≫ f) (s j) =
      chartRes F (l ≫ m) ((chartSpanSections F M' V).subtype t)
    refine Eq.trans ?_ ((modules_map_map F m l _).symm.trans (congrArg (chartRes F l) hc.symm)).symm
    refine Eq.trans ?_ (map_sum (chartRes F l) _ _).symm
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Eq.trans ?_ (map_smulₛₗ (chartRes F l) _ _).symm
    refine congrArg₂ (· • ·) rfl ?_
    exact (chartRes_chartRes_of_comp_eq F (Category.assoc l m f).symm (s j)).symm

/-- Let `X` be Noetherian and covered by the affine chart `V₀`, `F` cartesian on affine charts and
`M'` finitely generated. Then `chartSpanSubmodule F M'` is coherent. -/
theorem isCoherent_chartSpanSubmodule
    (hqs : IsAbsolutelyQuasiSeparated B S hS X) (F : Modules.{u, u} B S hS X hX)
    (hF : IsCartesianOnAffineCharts F)
    (hLN : HasEtaleLocalProperty B S hS X (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    {V₀ : SmallEtale B S hS X} (hV₀ : IsAffine (chartScheme V₀))
    (hcov : (SmallEtale.topology B S hS X).CoversTop (fun _ : PUnit.{u + 2} ↦ V₀))
    {M' : Submodule (chartRing B S hS X hX V₀) (F.val.obj (op V₀))} (hM' : M'.FG) :
    IsCoherent B S hS X hX (chartSpanSubmodule F M').toSheafOfModules := by
  have : Fact (HasEtaleLocalProperty B S hS X (fun T : Scheme.{u} ↦ IsLocallyNoetherian T)) :=
    ⟨hLN⟩
  have hcart := isCartesianOnAffineCharts_chartSpanSubmodule hqs F hF hV₀ hM'
  exact (isCoherent_iff_isQuasicoherent_and_isFiniteType_of_isCartesian_of_isLocallyNoetherian
    B S hS X hX _ hcart).2
      ⟨(isQuasicoherentOnSite_iff_isCartesianOnAffineCharts B S hS X hX _).2 hcart,
        isFiniteType_chartSpanSubmodule F hF hLN hcov hM' hcart⟩

/-! ### The colimit of the coherent submodules -/

section Colimit

/-- Let `X` be Noetherian and `F` quasi-coherent. The inclusion of a subobject of `F` that contains
all coherent subobjects is an epimorphism. -/
theorem epi_arrow_of_forall_coherentSubobject_le (hX' : IsNoetherian B S hS X)
    (F : Modules.{u, u} B S hS X hX) [hFq : F.IsQuasicoherentOnSite] (T : Subobject F)
    (hT : ∀ G : CoherentSubobject B S hS X hX F, G.obj ≤ T) : Epi T.arrow := by
  obtain ⟨V₀, ⟨hV₀, -⟩, hsurjP, -⟩ :=
    exists_surjective_isNoetherianAffineChart B S hS ⟨X, hX⟩ hX'
  have hcov := SmallEtale.coversTop_of_isSurjective B S hS X hX V₀
    ((presheafSurjective_iff_isSurjective_yoneda B S hS X hX _ _).1 hsurjP)
  have hF := isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS X hX F hFq
  refine DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective _ ⟨fun {Z} x ↦ ?_⟩
  obtain ⟨Sv, hSv, hfac⟩ := exists_covering_through_noetherianAffine B S hS X hX hX'.2.2 Z
  refine (SmallEtale.topology B S hS X).superset_covering (fun Y g hg ↦ ?_) hSv
  obtain ⟨A, l, m, ⟨hA, -⟩, rfl⟩ := hfac g hg
  refine Sieve.downward_closed _ ?_ l
  obtain ⟨ι, hι, P, q, hP, hq⟩ := exists_finite_affine_cover_prod hX'.2.1 hA hV₀
  obtain ⟨M', hM', hmem⟩ := exists_fg_mem_chartSpanSections F hF hV₀ P q hP hq (chartRes F m x)
  let N := chartSpanSubmodule F M'
  have hle : Subobject.mk N.ι ≤ T := hT ⟨Subobject.mk N.ι,
    isCoherent_of_iso B S hS hX (Subobject.underlyingIso N.ι).symm
      (isCoherent_chartSpanSubmodule hX'.2.1 F hF hX'.2.2 hV₀ hcov hM')⟩
  have hN : ((Subobject.underlyingIso N.ι).inv ≫ Subobject.ofLE _ T hle) ≫ T.arrow = N.ι := by
    rw [Category.assoc, Subobject.ofLE_arrow, Subobject.underlyingIso_arrow]
  let k : N.toSheafOfModules.val.obj (op A) :=
    (⟨chartRes F m x, hmem⟩ : chartSpanSections F M' A)
  exact ⟨(((Subobject.underlyingIso N.ι).inv ≫ Subobject.ofLE _ T hle).val.app (op A)) k,
    congrArg (fun φ ↦ φ.val.app (op A) k) hN⟩

/-- Let `P` be a property of subobjects of an object `F` of a Grothendieck abelian category such
that the inclusion of a subobject of `F` that contains all subobjects with `P` is an epimorphism.
Then the supremum of the subobjects with `P` is `F`. -/
theorem _root_.CategoryTheory.Subobject.iSup_obj_eq_top_of_forall_epi_arrow.{w, v, t} {D : Type t}
    [Category.{v} D] [Abelian D] [IsGrothendieckAbelian.{w} D] {F : D}
    (P : ObjectProperty (Subobject F))
    (h : ∀ T : Subobject F, (∀ G : P.FullSubcategory, G.obj ≤ T) → Epi T.arrow) :
    ⨆ G : P.FullSubcategory, G.obj = ⊤ := by
  have := h _ fun G ↦ le_iSup (fun G : P.FullSubcategory ↦ G.obj) G
  have := isIso_of_mono_of_epi (⨆ G : P.FullSubcategory, G.obj).arrow
  exact Subobject.eq_top_of_isIso_arrow _

/-- Let `X` be a Noetherian algebraic space and `F` a quasi-coherent module on `X`. The coherent
submodules of `F` form a filtered category, and `F` is their colimit. -/
@[stacks 07UV]
theorem isFiltered_and_nonempty_isColimit_coherentSubobjectCocone
    (noetherian : IsNoetherian B S hS X)
    (F : Modules.{u, u} B S hS X hX) [hFq : F.IsQuasicoherentOnSite] :
    IsFiltered (CoherentSubobject B S hS X hX F) ∧
      Nonempty (IsColimit (coherentSubobjectCocone B S hS X hX F)) := by
  have _ : Fact (HasEtaleLocalProperty B S hS X
    (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)) := ⟨noetherian.2.2⟩
  have hes : EssentiallySmall.{u} (smallEtaleRingedSite B S hS X hX).C := by
    change EssentiallySmall.{u} (SmallEtale B S hS X)
    infer_instance
  have _ : IsGrothendieckAbelian.{u} (Modules.{u, u} B S hS X hX) :=
    SheafOfModules.isGrothendieckAbelian_of_essentiallySmall _
  have hfil : IsFiltered (CoherentSubobject B S hS X hX F) :=
    isFiltered_coherentSubobject B S hS X hX F
  exact ⟨hfil, ⟨isColimitSubobjectCoconeOfISupEqTop (coherentSubobjectProperty B S hS X hX F)
    (Subobject.iSup_obj_eq_top_of_forall_epi_arrow _
      (epi_arrow_of_forall_coherentSubobject_le noetherian F))⟩⟩

end Colimit

end AlgebraicGeometry.Space

end
