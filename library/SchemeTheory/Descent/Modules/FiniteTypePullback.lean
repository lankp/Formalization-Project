/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceCokernels
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StalkIndependenceOfGeometricPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSupportInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportClosedFiniteType
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedVanishingConverse
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentStalkLocalProperties
public import Preliminaries.ModulesOnSites.Sheaf.PullbackUnitGenerators
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExactness
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeFromGlobalGenerators

/-!
# Finite type sheaves of modules and pullback along a morphism of sites

Let `i : C ⥤ D` be a continuous functor of ringed sites such that every object of `D` has a
universal morphism to an object `i U`, and at most one morphism to each `i U`. The pullback to `D`
of a sheaf of modules of finite type on `C` is of finite type. If sections of the sheaf over `U`
generate it, then their images over `i U` generate its pullback.

## Main definitions

* `DCAG.SheafOfModules.restrictedSectionFamily`: the restrictions of finitely many sections over an
  object.
* `DCAG.SheafOfModules.unitSectionFamily`: the images in the pullback of the sections of a sheaf of
  modules.
* `PresheafOfModules.combSieve`: the sieve on which a section is a linear combination of given
  sections.

## Main results

* `DCAG.SheafOfModules.epi_localSpan_unitSectionFamily`: the pullback is locally spanned by the
  images of the sections of the sheaf.
* `DCAG.SheafOfModules.generates_unit_app`: the images of generating sections generate the pullback.
* `DCAG.SheafOfModules.isFiniteTypeOnSite_pullback`: the pullback of a sheaf of modules of finite
  type is of finite type.
* `PresheafOfModules.generates_of_generates_map`: sections over `U` generate if their restrictions
  to a covering `Z ⟶ U` do.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DO](https://stacks.math.columbia.edu/tag/03DO)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v₁ v₂ u₁ u₂

namespace DCAG.SheafOfModules

/-! ### Generation by sections over an object -/

section Restricted

variable {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D}
  {R : Sheaf K RingCat.{u}}

/-- The restrictions of the sections `s j` of a sheaf of modules over an object `U`, over all
objects. -/
def restrictedSectionFamily (N : _root_.SheafOfModules.{u} R) {U : D} {n : ℕ}
    (s : Fin n → N.val.obj (op U)) (Z : Dᵒᵖ) : Set (N.val.obj Z) :=
  {x | ∃ (f : Z.unop ⟶ U) (j : Fin n), N.val.map f.op (s j) = x}

/-- The sections `s j` belong to `restrictedSectionFamily`. -/
private theorem mem_restrictedSectionFamily_self (N : _root_.SheafOfModules.{u} R) {U : D}
    {n : ℕ} (s : Fin n → N.val.obj (op U)) (j : Fin n) :
    s j ∈ restrictedSectionFamily N s (op U) :=
  ⟨𝟙 U, j, N.val.map_id_apply _ _⟩

/-- Let `U` receive at most one morphism from every object. Over an object `W ⟶ U` the span of
`restrictedSectionFamily` is the span of the restrictions of the `s j` to `W`. -/
theorem spanSubmodule_restrictedSectionFamily (N : _root_.SheafOfModules.{u} R) {U : D}
    (hsub : ∀ W : D, Subsingleton (W ⟶ U)) {n : ℕ}
    (s : Fin n → N.val.obj (op U)) {W : D} (p : W ⟶ U) :
    (spanSubmodule N (restrictedSectionFamily N s)).obj (op W) =
      Submodule.span (R.obj.obj (op W)) (Set.range fun j ↦ N.val.map p.op (s j)) := by
  refine congrArg (Submodule.span (R.obj.obj (op W))) (Set.ext fun y ↦ ⟨?_, ?_⟩)
  · rintro ⟨Z, g, z, ⟨f, j, rfl⟩, rfl⟩
    refine ⟨j, ?_⟩
    have hfg : f.op ≫ g = p.op := by
      rw [← Quiver.Hom.op_unop g, ← op_comp, (hsub W).allEq (g.unop ≫ f) p]
    rw [← N.val.map_comp_apply, hfg]
  · rintro ⟨j, rfl⟩
    exact ⟨op U, p.op, s j, mem_restrictedSectionFamily_self N s j, rfl⟩

/-- Let `U` receive at most one morphism from every object. Sections `s j` over `U` generate a
sheaf of modules if all its sections over objects above `U` lie locally in their span. -/
theorem generates_of_forall_mem_localSpan (N : _root_.SheafOfModules.{u} R) {U : D}
    (hsub : ∀ W : D, Subsingleton (W ⟶ U)) {n : ℕ} (s : Fin n → N.val.obj (op U))
    (h : ∀ (V : D) (_ : V ⟶ U) (x : N.val.obj (op V)),
      x ∈ (localSpan N (restrictedSectionFamily N s)).obj (op V)) :
    PresheafOfModules.Generates K N.val s := by
  intro V f x
  refine ⟨spanSieve N (restrictedSectionFamily N s) x, (mem_localSpan_iff x).1 (h V f x), ?_⟩
  intro W g hg
  rw [spanSieve_arrows, spanSubmodule_restrictedSectionFamily N hsub s (g ≫ f)] at hg
  exact (Submodule.mem_span_range_iff_exists_fun _).mp hg

end Restricted

/-! ### Pullback -/

section Pullback

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {i : C ⥤ D} [i.IsContinuous J K]
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  (φ : S ⟶ (i.sheafPushforwardContinuous RingCat.{u} J K).obj R)
  {L : _root_.SheafOfModules.{u} S ⥤ _root_.SheafOfModules.{u} R}
  (adj : L ⊣ _root_.SheafOfModules.pushforward φ) (M : _root_.SheafOfModules.{u} S)

/-- The restrictions of the images in the pullback of `M`, under the unit of the adjunction, of
the sections of `M`. -/
def unitSectionFamily (Z : Dᵒᵖ) : Set ((L.obj M).val.obj Z) :=
  {x | ∃ (U : C) (f : Z.unop ⟶ i.obj U) (t : M.val.obj (op U)),
    (L.obj M).val.map f.op ((adj.unit.app M).val.app (op U) t) = x}

/-- The image of a section of `M` belongs to `unitSectionFamily`. -/
theorem mem_unitSectionFamily (U : Cᵒᵖ) (t : M.val.obj U) :
    (adj.unit.app M).val.app U t ∈ unitSectionFamily φ adj M (op (i.obj U.unop)) :=
  ⟨U.unop, 𝟙 _, t, (L.obj M).val.map_id_apply _ _⟩

/-- The unit of a pullback adjunction of sheaves of modules commutes with restriction. -/
theorem unit_app_map {U V : C} (a : U ⟶ V) (x : M.val.obj (op V)) :
    (L.obj M).val.map (i.map a).op ((adj.unit.app M).val.app (op V) x) =
      (adj.unit.app M).val.app (op U) (M.val.map a.op x) :=
  (PresheafOfModules.naturality_apply (adj.unit.app M).val a.op x).symm

/-- Let `p : W ⟶ i U` be a morphism through which every morphism from `W` to an object `i T`
factors. The span of `unitSectionFamily` over `W` is the span of the restrictions along `p` of
the images of the sections of `M` over `U`. -/
theorem spanSubmodule_unitSectionFamily {W : D} {U : C} (p : W ⟶ i.obj U)
    (hp : ∀ (T : C) (f : W ⟶ i.obj T), ∃ g : U ⟶ T, p ≫ i.map g = f) :
    (spanSubmodule (L.obj M) (unitSectionFamily φ adj M)).obj (op W) =
      Submodule.span (R.obj.obj (op W)) (Set.range fun x : M.val.obj (op U) ↦
        (L.obj M).val.map p.op ((adj.unit.app M).val.app (op U) x)) := by
  refine congrArg (Submodule.span (R.obj.obj (op W))) (Set.ext fun y ↦ ⟨?_, ?_⟩)
  · rintro ⟨Z, g, z, ⟨T, f, t, rfl⟩, rfl⟩
    obtain ⟨a, ha⟩ := hp T (g.unop ≫ f)
    refine ⟨M.val.map a.op t, ?_⟩
    change (L.obj M).val.map p.op ((adj.unit.app M).val.app (op U) (M.val.map a.op t)) = _
    have hcomp : (i.map a).op ≫ p.op = f.op ≫ g := by
      rw [← op_comp, ha, op_comp, Quiver.Hom.op_unop]
    rw [← unit_app_map φ adj M a t]
    exact ((L.obj M).val.map_comp_apply (i.map a).op p.op _).symm.trans
      (((L.obj M).val.congr_map_apply hcomp _).trans
        ((L.obj M).val.map_comp_apply f.op g _))
  · rintro ⟨x, rfl⟩
    exact ⟨op (i.obj U), p.op, (adj.unit.app M).val.app (op U) x,
      mem_unitSectionFamily φ adj M (op U) x, rfl⟩

/-- The pullback of a sheaf of modules is locally spanned by the images of its sections: the
inclusion of their local span is an epimorphism. -/
theorem epi_localSpan_unitSectionFamily :
    Epi (localSpan (L.obj M) (unitSectionFamily φ adj M)).ι := by
  refine DCAG.Adjunction.epi_of_unit_comp_map_eq_zero adj _ (fun Z g hg ↦ ?_)
  ext U t
  exact apply_eq_zero_of_mem_localSpan g hg (mem_localSpan (mem_unitSectionFamily φ adj M U t))

/-- The unit of a pullback adjunction of sheaves of modules is natural on sections. -/
theorem map_val_app_unit_app {M M' : _root_.SheafOfModules.{u} S} (ψ : M ⟶ M') {U : C}
    (x : M.val.obj (op U)) :
    (L.map ψ).val.app (op (i.obj U)) ((adj.unit.app M).val.app (op U) x) =
      (adj.unit.app M').val.app (op U) (ψ.val.app (op U) x) :=
  (congrArg (fun χ ↦ χ.val.app (op U) x) (adj.unit.naturality ψ)).symm

/-- If sections `s j` of `M` over `U` generate `M`, then the image of every section of `M` over an
object `T ⟶ U` lies locally in the span of the images of the `s j`. -/
private theorem unit_app_mem_localSpan {U : C} {n : ℕ} (s : Fin n → M.val.obj (op U))
    (hs : PresheafOfModules.Generates J M.val s) {T : C} (a : T ⟶ U) (x : M.val.obj (op T)) :
    (adj.unit.app M).val.app (op T) x ∈
      (localSpan (L.obj M) (restrictedSectionFamily (L.obj M) fun j ↦
        (adj.unit.app M).val.app (op U) (s j))).obj (op (i.obj T)) := by
  obtain ⟨A, hA, ha⟩ := hs T a x
  refine (localSpan (L.obj M) _).isSheaf _ (K.superset_covering ?_
    ((CoverPreserving.of_isContinuous i J K).cover_preserve hA))
  rintro W _ ⟨Z, g, k, hg, rfl⟩
  obtain ⟨c, hc⟩ := ha Z g hg
  have hc' : M.val.map g.op x = ∑ j, c j • M.val.map (g ≫ a).op (s j) := hc.symm
  have hmem : (adj.unit.app M).val.app (op Z) (M.val.map g.op x) ∈
      (localSpan (L.obj M) (restrictedSectionFamily (L.obj M) fun j ↦
        (adj.unit.app M).val.app (op U) (s j))).obj (op (i.obj Z)) := by
    have hsum := (congrArg _ hc').trans (map_sum ((adj.unit.app M).val.app (op Z)).hom
      (fun j ↦ c j • M.val.map (g ≫ a).op (s j)) Finset.univ)
    refine hsum ▸ Submodule.sum_mem _ fun j _ ↦ ?_
    refine (map_smul ((adj.unit.app M).val.app (op Z)).hom (c j) _).symm ▸ ?_
    refine Submodule.smul_mem _ _ (mem_localSpan ⟨i.map (g ≫ a), j, ?_⟩)
    exact unit_app_map φ adj M (g ≫ a) (s j)
  have heq : (L.obj M).val.map (k ≫ i.map g).op ((adj.unit.app M).val.app (op T) x)
      = (L.obj M).val.map k.op ((adj.unit.app M).val.app (op Z) (M.val.map g.op x)) := by
    rw [← unit_app_map φ adj M g x]
    exact ((L.obj M).val.congr_map_apply (op_comp (f := k) (g := i.map g)) _).trans
      ((L.obj M).val.map_comp_apply (i.map g).op k.op _)
  change (L.obj M).val.map (k ≫ i.map g).op ((adj.unit.app M).val.app (op T) x) ∈ _
  rw [heq]
  exact (localSpan (L.obj M) _).map_mem k.op hmem

/-- Suppose that every object of `D` has a universal morphism to an object `i U` and at most one
morphism to each `i U`. If sections of `M` over `U` generate `M`, then their images over `i U`
generate the pullback of `M`. -/
theorem generates_unit_app [HasSheafify K AddCommGrpCat.{u}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (himage : ∀ W : D, ∃ (U : C) (p : W ⟶ i.obj U),
      ∀ (T : C) (f : W ⟶ i.obj T), ∃ g : U ⟶ T, p ≫ i.map g = f)
    (hsub : ∀ (U : C) (W : D), Subsingleton (W ⟶ i.obj U))
    {U : C} {n : ℕ} (s : Fin n → M.val.obj (op U))
    (hs : PresheafOfModules.Generates J M.val s) :
    PresheafOfModules.Generates K (L.obj M).val
      (fun j ↦ (adj.unit.app M).val.app (op U) (s j)) := by
  refine generates_of_forall_mem_localSpan (L.obj M) (hsub U) _ (fun V f x ↦ ?_)
  have hepi : Epi (localSpan (L.obj M) (unitSectionFamily φ adj M)).ι :=
    epi_localSpan_unitSectionFamily φ adj M
  let P := localSpan (L.obj M) (restrictedSectionFamily (L.obj M) fun j ↦
    (adj.unit.app M).val.app (op U) (s j))
  refine P.isSheaf _ (K.superset_covering ?_
    (spanSieve_mem_of_epi_ι (T := unitSectionFamily φ adj M) x))
  intro W g hg
  obtain ⟨T, p, hp⟩ := himage W
  obtain ⟨a, ha⟩ := hp U (g ≫ f)
  have hle : (spanSubmodule (L.obj M) (unitSectionFamily φ adj M)).obj (op W) ≤ P.obj (op W) := by
    rw [spanSubmodule_unitSectionFamily φ adj M p hp]
    refine Submodule.span_le.mpr ?_
    rintro y ⟨t, rfl⟩
    exact P.map_mem p.op (unit_app_mem_localSpan φ adj M s hs a t)
  exact hle hg

include adj in
/-- Suppose that every object of `D` has a universal morphism to an object `i U` and at most one
morphism to each `i U`. The pullback of a sheaf of modules of finite type on `C` is of finite
type on `D`. -/
theorem isFiniteTypeOnSite_pullback [HasSheafify K AddCommGrpCat.{u}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (himage : ∀ W : D, ∃ (U : C) (p : W ⟶ i.obj U),
      ∀ (T : C) (f : W ⟶ i.obj T), ∃ g : U ⟶ T, p ≫ i.map g = f)
    (hsub : ∀ (U : C) (W : D), Subsingleton (W ⟶ i.obj U))
    (hM : M.IsFiniteTypeOnSite) : (L.obj M).IsFiniteTypeOnSite := by
  obtain ⟨I, V, hV, hgen⟩ :=
    (presheaf_isFiniteType_of_isFiniteTypeOnSite M hM).exists_generators
  refine isFiniteTypeOnSite_of_presheaf_isFiniteType _ ⟨?_⟩
  refine ⟨{W : D // ∃ j : I, i.obj (V j) = W}, Subtype.val, ?_, ?_⟩
  · intro W
    obtain ⟨U, p, hp⟩ := himage W
    refine K.superset_covering ?_ (K.pullback_stable p
      ((CoverPreserving.of_isContinuous i J K).cover_preserve (hV U)))
    rintro Z g ⟨T, f, k, ⟨j, ⟨a⟩⟩, -⟩
    rw [Sieve.mem_ofObjects_iff]
    exact ⟨⟨i.obj (V j), j, rfl⟩, ⟨k ≫ i.map a⟩⟩
  · rintro ⟨-, j, rfl⟩
    obtain ⟨n, t, ht⟩ := hgen j
    exact ⟨n, _, generates_unit_app φ adj M himage hsub t ht⟩

end Pullback

end DCAG.SheafOfModules

namespace PresheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {R : Cᵒᵖ ⥤ RingCat.{u}}
  {J : GrothendieckTopology C} (M : PresheafOfModules.{u} R)

/-- Restriction along a composite is the composite of the restrictions. -/
private theorem restrictₛₗ_op_comp_apply {U V W : C} (g : V ⟶ U) (k : W ⟶ V) (x : M.obj (op U)) :
    M.restrictₛₗ (k ≫ g).op x = M.restrictₛₗ k.op (M.restrictₛₗ g.op x) :=
  M.map_comp_apply g.op k.op x

/-- The sieve of the morphisms along which a section `x` becomes a linear combination of the
restrictions of the sections `s i`. -/
def combSieve {U : C} {n : ℕ} (s : Fin n → M.obj (op U)) {V : C} (f : V ⟶ U)
    (x : M.obj (op V)) : Sieve V where
  arrows W g := ∃ a : Fin n → R.obj (op W),
    ∑ i, a i • M.restrictₛₗ (g ≫ f).op (s i) = M.restrictₛₗ g.op x
  downward_closed := by
    rintro W W' g ⟨a, ha⟩ k
    refine ⟨fun i ↦ R.map k.op (a i), ?_⟩
    have hs : ∀ i, M.restrictₛₗ ((k ≫ g) ≫ f).op (s i)
        = M.restrictₛₗ k.op (M.restrictₛₗ (g ≫ f).op (s i)) := by
      intro i
      have h := M.map_comp_apply (g ≫ f).op k.op (s i)
      rw [← op_comp, ← Category.assoc] at h
      exact h
    have hx : M.restrictₛₗ (k ≫ g).op x = M.restrictₛₗ k.op (M.restrictₛₗ g.op x) := by
      have h := M.map_comp_apply g.op k.op x
      rw [← op_comp] at h
      exact h
    rw [hx, ← ha, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hs i, map_smulₛₗ]

/-- The sections `s i` generate a presheaf of modules if and only if `combSieve` is a covering
sieve for every section `x`. -/
theorem generates_iff_combSieve {U : C} {n : ℕ} (s : Fin n → M.obj (op U)) :
    Generates J M s ↔ ∀ (V : C) (f : V ⟶ U) (x : M.obj (op V)), combSieve M s f x ∈ J V := by
  refine ⟨fun hs V f x ↦ ?_, fun hs V f x ↦ ⟨combSieve M s f x, hs V f x, fun W g hg ↦ hg⟩⟩
  obtain ⟨S, hS, hc⟩ := hs V f x
  refine J.superset_covering ?_ hS
  intro W g hg
  exact hc W g hg

/-- If a morphism `Z ⟶ U` generates a covering sieve and the restrictions to `Z` of sections over
`U` generate a presheaf of modules, then so do these sections. -/
theorem generates_of_generates_map {U Z : C} (c : Z ⟶ U)
    (hc : Sieve.ofArrows (fun _ : Unit ↦ Z) (fun _ ↦ c) ∈ J U) {n : ℕ}
    (s : Fin n → M.obj (op U))
    (h : Generates J M (fun i ↦ M.restrictₛₗ c.op (s i))) : Generates J M s := by
  rw [generates_iff_combSieve] at h ⊢
  intro V f x
  refine J.transitive (J.pullback_stable f hc) _ ?_
  intro V' g hg
  have hg' : (Sieve.ofArrows (fun _ : Unit ↦ Z) (fun _ ↦ c)).arrows (g ≫ f) := hg
  rw [Sieve.mem_ofArrows_iff] at hg'
  obtain ⟨-, k, hk⟩ := hg'
  refine J.superset_covering ?_ (h V' k (M.restrictₛₗ g.op x))
  intro W g₂ hg₂
  obtain ⟨a, ha⟩ := hg₂
  refine ⟨a, ?_⟩
  have hfac : (g₂ ≫ k) ≫ c = (g₂ ≫ g) ≫ f := by
    rw [Category.assoc, ← hk, Category.assoc]
  have hs : ∀ i, M.restrictₛₗ (g₂ ≫ k).op (M.restrictₛₗ c.op (s i))
      = M.restrictₛₗ ((g₂ ≫ g) ≫ f).op (s i) := fun i ↦ by
    rw [← restrictₛₗ_op_comp_apply, hfac]
  simp only [hs, ← restrictₛₗ_op_comp_apply] at ha
  exact ha

/-- If generating sections over `U` lie in the span of sections `r j` over `U`, then the `r j`
generate. -/
theorem generates_of_mem_span {U : C} {n m : ℕ} (s : Fin n → M.obj (op U))
    (r : Fin m → M.obj (op U)) (hs : Generates J M s)
    (hmem : ∀ k, s k ∈ Submodule.span (R.obj (op U)) (Set.range r)) : Generates J M r := by
  choose b hb using fun k ↦ (Submodule.mem_span_range_iff_exists_fun _).1 (hmem k)
  intro V f x
  obtain ⟨S, hS, hc⟩ := hs V f x
  refine ⟨S, hS, fun W g hg ↦ ?_⟩
  obtain ⟨a, ha⟩ := hc W g hg
  refine ⟨fun j ↦ ∑ k, a k * R.map (g ≫ f).op (b k j), ?_⟩
  calc ∑ j, (∑ k, a k * R.map (g ≫ f).op (b k j)) • M.restrictₛₗ (g ≫ f).op (r j)
      = ∑ j, ∑ k, (a k * R.map (g ≫ f).op (b k j)) • M.restrictₛₗ (g ≫ f).op (r j) :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_smul
    _ = ∑ k, ∑ j, (a k * R.map (g ≫ f).op (b k j)) • M.restrictₛₗ (g ≫ f).op (r j) :=
        Finset.sum_comm
    _ = ∑ k, a k • M.restrictₛₗ (g ≫ f).op (s k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← hb k, map_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smulₛₗ, mul_smul]
    _ = M.restrictₛₗ g.op x := ha

/-- Finitely many sections in the span of a family lie in the span of a finite subfamily. -/
theorem exists_fin_subfamily_span {U : C} {ι : Type*} {n : ℕ} (v : ι → M.obj (op U))
    (s : Fin n → M.obj (op U))
    (hs : ∀ k, s k ∈ Submodule.span (R.obj (op U)) (Set.range v)) :
    ∃ (m : ℕ) (e : Fin m → ι),
      ∀ k, s k ∈ Submodule.span (R.obj (op U)) (Set.range fun i ↦ v (e i)) := by
  classical
  choose cf hcf using fun k ↦ Finsupp.mem_span_range_iff_exists_finsupp.1 (hs k)
  obtain ⟨T, hT⟩ : ∃ T : Finset ι, ∀ k : Fin n, (cf k).support ⊆ T :=
    ⟨Finset.univ.biUnion fun k : Fin n ↦ (cf k).support,
      fun k _ hz ↦ Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k, hz⟩⟩
  refine ⟨T.card, fun i ↦ (T.equivFin.symm i : ι), fun k ↦ ?_⟩
  rw [← hcf k]
  refine Submodule.sum_mem _ fun z hz ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨T.equivFin ⟨z, hT k hz⟩, by simp only [Equiv.symm_apply_apply]⟩

end PresheafOfModules

end
