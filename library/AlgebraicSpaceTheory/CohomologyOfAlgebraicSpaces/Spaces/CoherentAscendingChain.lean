/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentAscendingChain.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSubquotientNoetherian
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineRefinement
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.ModulesOnSites.LocallyBijective

/-!
# Ascending chains of quasi-coherent submodules

On a Noetherian algebraic space the quasi-coherent submodules of a coherent module satisfy the
ascending chain condition. A submodule is determined over a chart by the tuples of coefficients for
which a combination of generators lies in it; these form a submodule of a free module over a
Noetherian ring.

## References

* [Stacks Project, Tag 07UJ](https://stacks.math.columbia.edu/tag/07UJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-! ### Sections of a subobject -/

variable {B S hS F hF}

/-- For subobjects `P ≤ Q`, the inclusion of `P` factors through that of `Q`, on sections. -/
private theorem arrow_apply_ofLE {M : Modules.{u, u} B S hS F hF} {P Q : Subobject M} (h : P ≤ Q)
    (X : (SmallEtale B S hS F)ᵒᵖ) (t : (P : Modules.{u, u} B S hS F hF).val.obj X) :
    Q.arrow.val.app X ((Subobject.ofLE P Q h).val.app X t) = P.arrow.val.app X t :=
  congrArg (fun k : (P : Modules.{u, u} B S hS F hF) ⟶ M ↦
    PresheafOfModules.Hom.app k.val X t) (Subobject.ofLE_arrow h)

/-- For subobjects `P ≤ Q`, the sections of `P` are sections of `Q`. -/
private theorem range_arrow_mono {M : Modules.{u, u} B S hS F hF} {P Q : Subobject M} (h : P ≤ Q)
    (X : (SmallEtale B S hS F)ᵒᵖ) :
    LinearMap.range (P.arrow.val.app X).hom ≤ LinearMap.range (Q.arrow.val.app X).hom := by
  rintro _ ⟨t, rfl⟩
  exact ⟨(Subobject.ofLE P Q h).val.app X t, arrow_apply_ofLE h X t⟩

/-- The inclusion of a subobject commutes with restriction. -/
private theorem arrow_app_chartRestrictLinear {M : Modules.{u, u} B S hS F hF} (P : Subobject M)
    {U V : SmallEtale B S hS F} (f : V ⟶ U) (t : (P : Modules.{u, u} B S hS F hF).val.obj (op U)) :
    P.arrow.val.app (op V) (chartRestrictLinear (P : Modules.{u, u} B S hS F hF) f t) =
      chartRestrictLinear M f (P.arrow.val.app (op U) t) :=
  PresheafOfModules.naturality_apply P.arrow.val f.op t

/-- The restriction of a section of a subobject lies in the subobject. -/
private theorem chartRestrictLinear_mem_range {M : Modules.{u, u} B S hS F hF} (P : Subobject M)
    {U V : SmallEtale B S hS F} (f : V ⟶ U) {y : M.val.obj (op U)}
    (hy : y ∈ LinearMap.range (P.arrow.val.app (op U)).hom) :
    chartRestrictLinear M f y ∈ LinearMap.range (P.arrow.val.app (op V)).hom := by
  obtain ⟨t, rfl⟩ := hy
  exact ⟨_, arrow_app_chartRestrictLinear P f t⟩

variable (B S hS F hF)

/-! ### Local surjectivity on the small étale site -/

/-- The sieve of the morphisms along which `x` restricts to the image of `ψ`. -/
private noncomputable def liftSieve {M N : Modules.{u, u} B S hS F hF} (ψ : M ⟶ N)
    {X : SmallEtale B S hS F} (x : N.val.obj (op X)) : Sieve X where
  arrows Y g := ∃ t : M.val.obj (op Y), ψ.val.app (op Y) t = chartRestrictLinear N g x
  downward_closed := by
    rintro Y Y' g ⟨t, ht⟩ q
    refine ⟨chartRestrictLinear M q t, ?_⟩
    rw [chartRestrictLinear_comp N g q x, ← ht]
    exact PresheafOfModules.naturality_apply ψ.val q.op t

/-- A morphism `ψ` is locally surjective if `liftSieve` is a covering for every section. -/
private theorem isLocallySurjective_of_liftSieve_mem {M N : Modules.{u, u} B S hS F hF}
    (ψ : M ⟶ N) (h : ∀ (X : SmallEtale B S hS F) (x : N.val.obj (op X)),
      liftSieve B S hS F hF ψ x ∈ (smallEtaleRingedSite B S hS F hF).J X) :
    PresheafOfModules.IsLocallySurjective (smallEtaleRingedSite B S hS F hF).J ψ.val :=
  ⟨fun {X} x ↦ (smallEtaleRingedSite B S hS F hF).J.superset_covering
    (fun _ _ hg ↦ hg) (h X x)⟩

/-! ### The coefficient tuples of a subobject over a chart -/

/-- The tuples `x` of functions on `V` such that `∑ xᵢ sᵢ` is a section of `P`. -/
private noncomputable def chartCoeffSubmodule {M : Modules.{u, u} B S hS F hF}
    {V : SmallEtale B S hS F} {n : ℕ} (s : Fin n → M.val.obj (op V)) (P : Subobject M) :
    Submodule (chartRing B S hS F hF V) (Fin n → chartRing B S hS F hF V) :=
  Submodule.comap (Fintype.linearCombination (chartRing B S hS F hF V) s)
    (LinearMap.range (P.arrow.val.app (op V)).hom)

private theorem mem_chartCoeffSubmodule_iff {M : Modules.{u, u} B S hS F hF}
    {V : SmallEtale B S hS F} {n : ℕ} (s : Fin n → M.val.obj (op V)) (P : Subobject M)
    (x : Fin n → chartRing B S hS F hF V) :
    x ∈ chartCoeffSubmodule B S hS F hF s P ↔
      (∑ i, x i • s i) ∈ LinearMap.range (P.arrow.val.app (op V)).hom := by
  rw [chartCoeffSubmodule, Submodule.mem_comap, Fintype.linearCombination_apply]

private theorem chartCoeffSubmodule_mono {M : Modules.{u, u} B S hS F hF}
    {V : SmallEtale B S hS F} {n : ℕ} (s : Fin n → M.val.obj (op V)) {P Q : Subobject M}
    (h : P ≤ Q) :
    chartCoeffSubmodule B S hS F hF s P ≤ chartCoeffSubmodule B S hS F hF s Q := fun x hx ↦
  (mem_chartCoeffSubmodule_iff B S hS F hF s Q x).2
    (range_arrow_mono h (op V) ((mem_chartCoeffSubmodule_iff B S hS F hF s P x).1 hx))

/-! ### The local step -/

/-- A covering of a chart is refined by the covering of the morphisms that factor through a member
with affine source. -/
private theorem exists_sieve_forall_factors_isAffine {W : SmallEtale B S hS F} {R : Sieve W}
    (hR : R ∈ (smallEtaleRingedSite B S hS F hF).J W) :
    ∃ T ∈ (smallEtaleRingedSite B S hS F hF).J W,
      ∀ ⦃Y : SmallEtale B S hS F⦄ (h : Y ⟶ W), T.arrows h →
      ∃ (A : SmallEtale B S hS F) (l : Y ⟶ A) (m : A ⟶ W),
        IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj A) ∧
          R.arrows m ∧ h = l ≫ m := by
  let T : Sieve W :=
    { arrows := fun Y h ↦ ∃ (A : SmallEtale B S hS F) (l : Y ⟶ A) (m : A ⟶ W),
        IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj A) ∧
          R.arrows m ∧ h = l ≫ m
      downward_closed := by
        rintro Y Y' h ⟨A, l, m, hA, hm, rfl⟩ q
        exact ⟨A, q ≫ l, m, hA, hm, (Category.assoc q l m).symm⟩ }
  refine ⟨T, (smallEtaleRingedSite B S hS F hF).J.transitive hR _ fun Y m hm ↦ ?_, fun _ _ h ↦ h⟩
  obtain ⟨I, z, ψ, hzaff, hzcov, -⟩ := SmallEtale.exists_affine_etale_ofArrows B S hS F Y
  refine (smallEtaleRingedSite B S hS F hF).J.superset_covering ?_ hzcov
  rintro Y' q ⟨T, l, k, hk, rfl⟩
  cases hk with
  | mk j =>
    exact ⟨z j, l, ψ j ≫ m, hzaff j, R.downward_closed hm (ψ j), (Category.assoc l (ψ j) m).symm⟩

/-- For `aᵢ = ∑ⱼ cⱼ gⱼᵢ`, the combination `∑ᵢ aᵢ sᵢ` of restrictions is the combination of the
restrictions of the `∑ᵢ gⱼᵢ sᵢ` with the coefficients `cⱼ`. -/
private theorem sum_smul_chartRestrictLinear_eq {M : Modules.{u, u} B S hS F hF}
    {V A : SmallEtale B S hS F} (e : A ⟶ V) {n k : ℕ} (s : Fin n → M.val.obj (op V))
    (g : Fin k → Fin n → chartRing B S hS F hF V) (a : Fin n → chartRing B S hS F hF A)
    (c : Fin k → chartRing B S hS F hF A)
    (hc : ∀ i, a i = ∑ j, c j * chartRestrict (hF := hF) e (g j i)) :
    (∑ i, a i • chartRestrictLinear M e (s i)) =
      ∑ j, c j • chartRestrictLinear M e (∑ i, g j i • s i) :=
  calc (∑ i, a i • chartRestrictLinear M e (s i))
      = ∑ i, (∑ j, c j * chartRestrict (hF := hF) e (g j i)) • chartRestrictLinear M e (s i) :=
        Finset.sum_congr rfl fun i _ ↦
          congrArg (fun r ↦ r • chartRestrictLinear M e (s i)) (hc i)
    _ = ∑ i, ∑ j, (c j * chartRestrict (hF := hF) e (g j i)) • chartRestrictLinear M e (s i) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_smul
    _ = ∑ j, ∑ i, (c j * chartRestrict (hF := hF) e (g j i)) • chartRestrictLinear M e (s i) :=
        Finset.sum_comm
    _ = ∑ j, c j • chartRestrictLinear M e (∑ i, g j i • s i) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦
          (smul_smul _ _ _).symm.trans (congrArg (fun z ↦ c j • z)
            (chartRestrictLinear_smul M e (g j i) (s i)).symm)

/-- Let `V` be a Noetherian affine chart with generators `s` of `M`, and let `P` and `Q` be
subobjects with `Q` quasi-coherent. If `P` contains every combination of the `sᵢ` over `V` that lies
in `Q`, then every section of `Q` over a chart over `V` lies locally in `P`. -/
private theorem exists_covering_mem_range_of_chartCoeffSubmodule_le
    [Fact (HasEtaleLocalProperty B S hS F (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))]
    {M : Modules.{u, u} B S hS F hF} (hMcart : IsCartesianOnAffineCharts M)
    {V : SmallEtale B S hS F} (hV : IsNoetherianAffineChart B S hS F V)
    {n : ℕ} (s : Fin n → M.val.obj (op V))
    (hs : PresheafOfModules.Generates (smallEtaleRingedSite B S hS F hF).J M.val s)
    {P Q : Subobject M}
    (hQcart : IsCartesianOnAffineCharts (Q : Modules.{u, u} B S hS F hF))
    (hPQ : chartCoeffSubmodule B S hS F hF s Q ≤ chartCoeffSubmodule B S hS F hF s P)
    {W : SmallEtale B S hS F} (f : W ⟶ V) (y : M.val.obj (op W))
    (hy : y ∈ LinearMap.range (Q.arrow.val.app (op W)).hom) :
    ∃ Sv : Sieve W, Sv ∈ (smallEtaleRingedSite B S hS F hF).J W ∧
      ∀ ⦃Y : SmallEtale B S hS F⦄ (h : Y ⟶ W), Sv.arrows h →
        chartRestrictLinear M h y ∈ LinearMap.range (P.arrow.val.app (op Y)).hom := by
  classical
  have hVaff : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj V) := hV.1
  have hVn : IsNoetherianRing (chartRing B S hS F hF V) := hV.2
  obtain ⟨k, g, hgmem, hgspan⟩ := IsNoetherianRing.exists_fin_generating_coeffs_mem
    (A := chartRing B S hS F hF V) (M := M.val.obj (op V))
    (LinearMap.range (Q.arrow.val.app (op V)).hom) s
  have hgP : ∀ j, (∑ i, g j i • s i) ∈ LinearMap.range (P.arrow.val.app (op V)).hom := fun j ↦
    (mem_chartCoeffSubmodule_iff B S hS F hF s P (g j)).1
      (hPQ ((mem_chartCoeffSubmodule_iff B S hS F hF s Q (g j)).2 (hgmem j)))
  obtain ⟨Sv₁, hSv₁, hgen⟩ := hs W f y
  obtain ⟨Sv₂, hSv₂, haff⟩ := exists_sieve_forall_factors_isAffine B S hS F hF hSv₁
  refine ⟨Sv₂, hSv₂, fun Y h hh ↦ ?_⟩
  obtain ⟨A, l, mm, hAaff, hmm, rfl⟩ := haff h hh
  let _ := chartAlgebra (hF := hF) (mm ≫ f)
  obtain ⟨a, ha⟩ := hgen A mm hmm
  have ha' : (∑ i, a i • chartRestrictLinear M (mm ≫ f) (s i)) = chartRestrictLinear M mm y := ha
  have hyA : chartRestrictLinear M mm y ∈ LinearMap.range (Q.arrow.val.app (op A)).hom :=
    chartRestrictLinear_mem_range Q mm hy
  have hflat : Module.Flat (chartRing B S hS F hF V) (chartRing B S hS F hF A) :=
    flat_chartRestrict_of_isAffine (hF := hF) (mm ≫ f) hVaff hAaff
  obtain ⟨c, hc⟩ := exists_coeffs_of_mem_range_of_bijective_sectionsBaseChange
    B S hS F hF Q.arrow (mm ≫ f) (hMcart V A hVaff hAaff (mm ≫ f))
    (hQcart V A hVaff hAaff (mm ≫ f)).2 s g hflat hgspan a (by rw [ha']; exact hyA)
  have hPA : chartRestrictLinear M mm y ∈ LinearMap.range (P.arrow.val.app (op A)).hom := by
    rw [← ha', sum_smul_chartRestrictLinear_eq B S hS F hF (mm ≫ f) s g a c hc]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      (chartRestrictLinear_mem_range P (mm ≫ f) (hgP j))
  rw [chartRestrictLinear_comp M mm l y]
  exact chartRestrictLinear_mem_range P l hPA

/-! ### A finite covering family of Noetherian affine charts carrying generators -/

include hF in
/-- A quasi-compact algebraic space has a surjective affine chart. -/
private theorem exists_isAffine_isSurjective_chart (hqc : IsQuasiCompactSpace B S hS F) :
    ∃ U : SmallEtale B S hS F, IsAffine ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS F).obj U)) ∧ IsSurjective B S hS U.obj.hom := by
  obtain ⟨U, a, hUaff, hasurj, haet⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS F hF).mp hqc
  have hid : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map (𝟙 U)) :=
    (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
      (@Etale.{u} : MorphismProperty Scheme.{u}) (𝟙 U)).2
      (by rw [CategoryTheory.Functor.map_id]; infer_instance)
  have haet' : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a := by
    have h := haet U (yoneda.map (𝟙 U)) hid
    rwa [CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact ⟨⟨CostructuredArrow.mk a, haet'⟩, hUaff,
    (presheafSurjective_iff_isSurjective_yoneda B S hS F hF U a).1 hasurj⟩

/-- A module of finite type on a Noetherian algebraic space has finitely many generators over each
chart of some finite covering by Noetherian affine charts. -/
private theorem exists_finite_coversTop_isNoetherianAffineChart_generates
    [Fact (HasEtaleLocalProperty B S hS F (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))]
    (hqc : IsQuasiCompactSpace B S hS F) (M : Modules.{u, u} B S hS F hF)
    (hM : PresheafOfModules.IsFiniteType (smallEtaleRingedSite B S hS F hF).J M.val) :
    ∃ (r : ℕ) (V : Fin r → SmallEtale B S hS F),
      (smallEtaleRingedSite B S hS F hF).J.CoversTop V ∧
        ∀ i, IsNoetherianAffineChart B S hS F (V i) ∧
          ∃ (n : ℕ) (s : Fin n → M.val.obj (op (V i))),
            PresheafOfModules.Generates (smallEtaleRingedSite B S hS F hF).J M.val s := by
  classical
  obtain ⟨Uc, hUcaff, hUcsurj⟩ := exists_isAffine_isSurjective_chart B S hS F hF hqc
  have hcovU : (smallEtaleRingedSite B S hS F hF).J.CoversTop (fun _ : PUnit.{u + 2} ↦ Uc) :=
    SmallEtale.coversTop_of_isSurjective B S hS F hF Uc hUcsurj
  obtain ⟨r, zz, φ, -, hzmem, hzcov, -⟩ :=
    SmallEtale.exists_finite_affine_etale_ofArrows_le B S hS F hUcaff
      (coversTop_isNoetherianAffineChart_generates B S hS F hF M hM Uc)
  choose jj qq using fun i ↦ (Sieve.mem_ofObjects_iff _ (φ i)).1 (hzmem i)
  refine ⟨r, fun i ↦ (jj i).1, ?_, fun i ↦ (jj i).2⟩
  intro X
  refine (smallEtaleRingedSite B S hS F hF).J.transitive (hcovU X) _ ?_
  intro Z h hh
  obtain ⟨-, ⟨p⟩⟩ := (Sieve.mem_ofObjects_iff _ h).1 hh
  refine (smallEtaleRingedSite B S hS F hF).J.superset_covering ?_
    ((smallEtaleRingedSite B S hS F hF).J.pullback_stable p hzcov)
  rintro Y q ⟨T, l, kk, hk, -⟩
  cases hk with
  | mk i => exact ⟨i, ⟨l ≫ (qq i).some⟩⟩

/-! ### The ascending chain condition -/

/-- On finitely many Noetherian charts the submodules of coefficients of an ascending chain of
subobjects are eventually constant. -/
private theorem chartCoeffSubmodule_eventually_constant {B : BigFppfSite}
    {S : Scheme} (hS : B.Contains S) {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) {M : Modules.{u, u} B S hS F hF} {G : ℕ → Subobject M}
    (hmono : Monotone G) {r : ℕ} {V : Fin r → SmallEtale B S hS F}
    (hVN : ∀ (i : Fin r), IsNoetherianAffineChart B S hS F (V i)) {nn : Fin r → ℕ}
    {ss : (i : Fin r) → Fin (nn i) → ↑(M.val.obj (op (V i)))} :
    ∀ i : Fin r, ∃ N : ℕ, ∀ m, N ≤ m →
      chartCoeffSubmodule B S hS F hF (ss i) (G N) =
      chartCoeffSubmodule B S hS F hF (ss i) (G m) := by
  classical
  intro i
  have : IsNoetherianRing (chartRing B S hS F hF (V i)) := (hVN i).2
  exact monotone_stabilizes_iff_noetherian.2 inferInstance
    ⟨fun m ↦ chartCoeffSubmodule B S hS F hF (ss i) (G m),
      fun _ _ hm ↦ chartCoeffSubmodule_mono B S hS F hF (ss i) (hmono hm)⟩

/-- An inclusion of two subobjects with the same coefficients on a covering by Noetherian charts is
locally surjective. -/
private theorem isLocallySurjective_ofLE_of_chartCoeffSubmodule_eq {B : BigFppfSite}
    {S : Scheme} (hS : B.Contains S) {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) {M : Modules.{u, u} B S hS F hF} {G : ℕ → Subobject M}
    [Fact (HasEtaleLocalProperty B S hS F fun (V : Scheme) ↦ IsLocallyNoetherian V)]
    (hMcart : IsCartesianOnAffineCharts M)
    (hGcart : ∀ m, IsCartesianOnAffineCharts (G m : Modules.{u, u} B S hS F hF)) {r : ℕ}
    {V : Fin r → SmallEtale B S hS F} (hcov : (smallEtaleRingedSite B S hS F hF).J.CoversTop V)
    (hVN : ∀ (i : Fin r), IsNoetherianAffineChart B S hS F (V i)) {nn : Fin r → ℕ}
    {ss : (i : Fin r) → Fin (nn i) → ↑(M.val.obj (op (V i)))}
    (hss : ∀ (i : Fin r),
      PresheafOfModules.Generates (smallEtaleRingedSite B S hS F hF).J M.val (ss i))
    {k n₀ : ℕ} (heq : ∀ i, chartCoeffSubmodule B S hS F hF (ss i) (G k) =
      chartCoeffSubmodule B S hS F hF (ss i) (G n₀)) (hle : G n₀ ≤ G k) :
    let φ := Subobject.ofLE (G n₀) (G k) hle
    PresheafOfModules.IsLocallySurjective
      (smallEtaleRingedSite B S hS F hF).J φ.val := by
  intro φ
  classical
  refine isLocallySurjective_of_liftSieve_mem B S hS F hF φ fun X x ↦ ?_
  refine (smallEtaleRingedSite B S hS F hF).J.transitive (hcov X) _ ?_
  intro Z h hh
  obtain ⟨i, ⟨qZ⟩⟩ := (Sieve.mem_ofObjects_iff _ h).1 hh
  have hyZ : chartRestrictLinear M h ((G k).arrow.val.app (op X) x) ∈
      LinearMap.range ((G k).arrow.val.app (op Z)).hom :=
    chartRestrictLinear_mem_range (G k) h ⟨x, rfl⟩
  obtain ⟨Sv, hSv, hmem⟩ := exists_covering_mem_range_of_chartCoeffSubmodule_le
    B S hS F hF hMcart (hVN i) (ss i) (hss i) (hGcart k) (le_of_eq (heq i)) qZ _ hyZ
  refine (smallEtaleRingedSite B S hS F hF).J.superset_covering ?_ hSv
  intro Y g hg
  obtain ⟨t, ht⟩ := hmem g hg
  refine ⟨t, DCAG.SheafOfModules.injective_app_of_mono (G k).arrow (op Y) ?_⟩
  calc (G k).arrow.val.app (op Y) (φ.val.app (op Y) t)
      = (G n₀).arrow.val.app (op Y) t := arrow_apply_ofLE hle (op Y) t
    _ = chartRestrictLinear M g (chartRestrictLinear M h ((G k).arrow.val.app (op X) x)) := ht
    _ = chartRestrictLinear M (g ≫ h) ((G k).arrow.val.app (op X) x) :=
        (chartRestrictLinear_comp M h g _).symm
    _ = (G k).arrow.val.app (op Y)
          (chartRestrictLinear (G k : Modules.{u, u} B S hS F hF) (g ≫ h) x) :=
        (arrow_app_chartRestrictLinear (G k) (g ≫ h) x).symm

/-- Two subobjects, one in the other, with the same coefficients on a covering by Noetherian charts
are equal. -/
private theorem eq_of_chartCoeffSubmodule_eq {B : BigFppfSite}
    {S : Scheme} (hS : B.Contains S) {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) {M : Modules.{u, u} B S hS F hF} {G : ℕ → Subobject M}
    [Fact (HasEtaleLocalProperty B S hS F fun (V : Scheme) ↦ IsLocallyNoetherian V)]
    (hMcart : IsCartesianOnAffineCharts M)
    (hGcart : ∀ m, IsCartesianOnAffineCharts (G m : Modules.{u, u} B S hS F hF)) {r : ℕ}
    {V : Fin r → SmallEtale B S hS F} (hcov : (smallEtaleRingedSite B S hS F hF).J.CoversTop V)
    (hVN : ∀ (i : Fin r), IsNoetherianAffineChart B S hS F (V i)) {nn : Fin r → ℕ}
    {ss : (i : Fin r) → Fin (nn i) → ↑(M.val.obj (op (V i)))}
    (hss : ∀ (i : Fin r),
      PresheafOfModules.Generates (smallEtaleRingedSite B S hS F hF).J M.val (ss i))
    {k n₀ : ℕ} (heq : ∀ i, chartCoeffSubmodule B S hS F hF (ss i) (G k) =
      chartCoeffSubmodule B S hS F hF (ss i) (G n₀)) (hle : G n₀ ≤ G k) :
    let φ := Subobject.ofLE (G n₀) (G k) hle
    φ ≫ (G k).arrow = (G n₀).arrow →
    ∀ [Mono φ], G k = G n₀ := by
  intro φ hφ _
  classical
  have hinj : PresheafOfModules.IsLocallyInjective
      (smallEtaleRingedSite B S hS F hF).J φ.val :=
    Presheaf.isLocallyInjective_of_injective _ _
      fun X ↦ DCAG.SheafOfModules.injective_app_of_mono φ X
  have hsurj : PresheafOfModules.IsLocallySurjective
      (smallEtaleRingedSite B S hS F hF).J φ.val :=
    isLocallySurjective_ofLE_of_chartCoeffSubmodule_eq hS hF hMcart hGcart hcov hVN
      hss heq hle
  have : IsIso φ := DCAG.SheafOfModules.isIso_of_isLocallyBijective φ
  symm
  rw [← Subobject.mk_arrow (G n₀), ← Subobject.mk_arrow (G k)]
  exact Subobject.mk_eq_mk_of_comm _ _ (asIso φ) hφ

/-- On a Noetherian algebraic space every ascending sequence of quasi-coherent submodules of a
coherent module is eventually constant. -/
@[stacks 07UJ]
theorem exists_eventually_constant_quasicoherentSubobjects (hN : IsNoetherian B S hS F)
    (M : Modules.{u, u} B S hS F hF) (hM : IsCoherent B S hS F hF M)
    (G : ℕ → Subobject M)
    (hG : ∀ n, SheafOfModules.IsQuasicoherentOnSite (G n : Modules.{u, u} B S hS F hF))
    (hmono : Monotone G) :
    ∃ n, ∀ k, n ≤ k → G k = G n := by
  classical
  have : Fact (HasEtaleLocalProperty B S hS F (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)) :=
    ⟨hN.2.2⟩
  have hMcart : IsCartesianOnAffineCharts M :=
    isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF M hM.toIsQuasicoherentOnSite
  have hGcart : ∀ m, IsCartesianOnAffineCharts (G m : Modules.{u, u} B S hS F hF) := fun m ↦
    isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF _ (hG m)
  obtain ⟨r, V, hcov, hVprop⟩ := exists_finite_coversTop_isNoetherianAffineChart_generates
    B S hS F hF hN.1 M hM.isFiniteType
  choose hVN hVgen using hVprop
  choose nn ss hss using hVgen
  have hstab : ∀ i : Fin r, ∃ N : ℕ, ∀ m, N ≤ m →
      chartCoeffSubmodule B S hS F hF (ss i) (G N) =
        chartCoeffSubmodule B S hS F hF (ss i) (G m) :=
    chartCoeffSubmodule_eventually_constant hS hF hmono hVN
  choose start hstart using hstab
  refine ⟨Finset.sup Finset.univ start, fun k hk ↦ ?_⟩
  set n₀ := Finset.sup Finset.univ start with hn₀def
  have hleN : ∀ i, start i ≤ n₀ := fun i ↦ Finset.le_sup (Finset.mem_univ i)
  have heq : ∀ i, chartCoeffSubmodule B S hS F hF (ss i) (G k) =
      chartCoeffSubmodule B S hS F hF (ss i) (G n₀) :=
    fun i ↦ (hstart i k (le_trans (hleN i) hk)).symm.trans (hstart i n₀ (hleN i))
  have hle : G n₀ ≤ G k := hmono hk
  set φ := Subobject.ofLE (G n₀) (G k) hle with hφdef
  have hφ : φ ≫ (G k).arrow = (G n₀).arrow := Subobject.ofLE_arrow hle
  have : Mono φ := mono_of_mono_fac hφ
  exact eq_of_chartCoeffSubmodule_eq hS hF hMcart hGcart hcov hVN
      hss heq hle hφ

end AlgebraicGeometry.Space
