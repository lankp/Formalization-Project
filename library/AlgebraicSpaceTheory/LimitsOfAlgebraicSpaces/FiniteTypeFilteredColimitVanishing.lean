/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/FiniteTypeFilteredColimitVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, documentation, imports and
proofs revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModelCoveringSet
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineSectionsOfColimitInjective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteTypeFilteredColimit
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import Preliminaries.SitesAndSheaves.QuasiCompact.ModuleFilteredColimitSections

/-!
# Morphisms from a finite type module which vanish in a filtered colimit

Let `X` be a quasi-compact algebraic space, `D` a filtered diagram of `𝒪_X`-modules and
`g : 𝒢 ⟶ D_k` a morphism from an `𝒪_X`-module of finite type whose composite with `D_k ⟶ colim D` is
zero. Then the composite of `g` with `D_k ⟶ D_l` is zero for some `k ⟶ l`. If the transition maps
are epimorphisms, some `D_k` is of finite type and the colimit is zero, then some `D_l` is zero.

## Main results

* `AlgebraicGeometry.Space.exists_comp_map_eq_zero_of_isColimit_of_isFiniteType`: let `X` be a
  quasi-compact algebraic space, `D` a filtered diagram of `𝒪_X`-modules with colimit cocone `c`,
  and `g : 𝒢 ⟶ D_k` a morphism from a module of finite type with `g ≫ c_k = 0`. Then `g ≫ D(f) = 0`
  for some `f : k ⟶ l`.
* `AlgebraicGeometry.Space.exists_isZero_of_isColimit_of_epi_of_isZero`: on a quasi-compact space,
  let a filtered colimit of modules with epimorphic transition maps be zero, and let one of its
  stages be of finite type. Then one of its stages is zero.

## References

* [Stacks Project, Tag 0GV1](https://stacks.math.columbia.edu/tag/0GV1)
* [Stacks Project, Tag 03H6](https://stacks.math.columbia.edu/tag/03H6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite DCAG.SheafOfModules

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-- Finitely many sections over affine charts which map to zero in a filtered colimit map to zero at
one common stage. -/
private theorem exists_map_eq_zero_of_isColimit_of_finite {K : Type u} [SmallCategory K]
    [IsFiltered K] {D : K ⥤ Modules.{u, u} B S hS F hF} {c : Cocone D} (hc : IsColimit c)
    {T : Type*} [Finite T] {U : T → SmallEtale B S hS F}
    (hU : ∀ t, IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj
      (U t))))
    (k : K) (y : ∀ t, (D.obj k).val.obj (op (U t)))
    (hy : ∀ t, (c.ι.app k).val.app (op (U t)) (y t) = 0) :
    ∃ (l : K) (f : k ⟶ l), ∀ t, (D.map f).val.app (op (U t)) (y t) = 0 := by
  classical
  cases nonempty_fintype T
  suffices h : ∀ s : Finset T, ∃ (l : K) (f : k ⟶ l),
      ∀ t ∈ s, (D.map f).val.app (op (U t)) (y t) = 0 by
    obtain ⟨l, f, hf⟩ := h Finset.univ
    exact ⟨l, f, fun t ↦ hf t (Finset.mem_univ t)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨k, 𝟙 k, fun t ht ↦ absurd ht (Finset.notMem_empty t)⟩
  | insert a s ha ih =>
    obtain ⟨l, f, hf⟩ := ih
    have hya : (c.ι.app l).val.app (op (U a)) ((D.map f).val.app (op (U a)) (y a)) = 0 :=
      (congrArg (fun φ : D.obj k ⟶ c.pt ↦ φ.val.app (op (U a)) (y a)) (c.w f)).trans (hy a)
    obtain ⟨m, g, hg⟩ := exists_map_eq_zero_of_isColimit hc (hU a) l _ hya
    have hcomp : ∀ t, (D.map (f ≫ g)).val.app (op (U t)) (y t) =
        (D.map g).val.app (op (U t)) ((D.map f).val.app (op (U t)) (y t)) := fun t ↦ by
      rw [D.map_comp, SheafOfModules.comp_val, PresheafOfModules.comp_app,
        ConcreteCategory.comp_apply]
    refine ⟨m, f ≫ g, fun t ht ↦ ?_⟩
    rw [hcomp]
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact hg
    · rw [hf t ht, map_zero]

/-- A morphism of modules is zero if it vanishes on local generators over the members of a
covering. -/
private theorem eq_zero_of_generatesLocally {G M : Modules.{u, u} B S hS F hF} (h : G ⟶ M)
    {T : Type*} {V : T → SmallEtale B S hS F} (hV : (SmallEtale.topology B S hS F).CoversTop V)
    {n : T → ℕ} (s : ∀ t, Fin (n t) → G.val.obj (op (V t)))
    (hs : ∀ t, GeneratesLocally (smallEtaleRingedSite B S hS F hF).J G.val (s t))
    (h0 : ∀ t j, h.val.app (op (V t)) (s t j) = 0) : h = 0 := by
  have hnat {P Q : (SmallEtale B S hS F)ᵒᵖ} (r : P ⟶ Q) (z : G.val.obj P) :
      h.val.app Q (G.val.map r z) = M.val.map r (h.val.app P z) :=
    PresheafOfModules.naturality_apply h.val r z
  ext Z x
  refine (Presheaf.IsSheaf.isSeparated M.isSheaf) Z.unop _ (hV Z.unop) (h.val.app Z x) 0
    fun Y e he ↦ ?_
  rw [map_zero]
  obtain ⟨t, ⟨a⟩⟩ := (Sieve.mem_ofObjects_iff V e).1 he
  obtain ⟨R, hR, hlin⟩ := hs t Y a (G.val.map e.op x)
  refine (Presheaf.IsSheaf.isSeparated M.isSheaf) Y R hR _ 0 fun Y' e' he' ↦ ?_
  rw [map_zero]
  obtain ⟨coef, hcoef⟩ := hlin Y' e' he'
  refine (congrArg (M.val.map e'.op) (hnat e.op x).symm).trans
    ((hnat e'.op (G.val.map e.op x)).symm.trans
      ((congrArg (h.val.app (op Y')) hcoef.symm).trans ?_))
  refine (map_sum (h.val.app (op Y')).hom _ _).trans (Finset.sum_eq_zero fun j _ ↦ ?_)
  rw [(h.val.app (op Y')).hom.map_smul]
  refine (congrArg (coef j • ·) ((hnat (e' ≫ a).op (s t j)).trans ?_)).trans (smul_zero _)
  exact (congrArg _ (h0 t j)).trans (map_zero _)

/-- Let `X` be a quasi-compact algebraic space, `D` a filtered diagram of `𝒪_X`-modules with colimit
cocone `c`, and `g : 𝒢 ⟶ D_k` a morphism from a module of finite type with `g ≫ c_k = 0`. Then
`g ≫ D(f) = 0` for some `f : k ⟶ l`. -/
theorem exists_comp_map_eq_zero_of_isColimit_of_isFiniteType
    (hqc : IsQuasiCompactSpace B S hS F) {K : Type u} [SmallCategory K] [IsFiltered K]
    {D : K ⥤ Modules.{u, u} B S hS F hF} {c : Cocone D} (hc : IsColimit c)
    {G : Modules.{u, u} B S hS F hF} (hG : G.IsFiniteType) {k : K} (g : G ⟶ D.obj k)
    (hg : g ≫ c.ι.app k = 0) :
    ∃ (l : K) (f : k ⟶ l), g ≫ D.map f = 0 := by
  have : G.IsFiniteType := hG
  let J := (smallEtaleRingedSite B S hS F hF).J
  obtain ⟨I₀, W, hW, hgen⟩ := (isFiniteTypeSections_of_isFiniteType (J := J) G).exists_generators
  choose n s hs using hgen
  obtain ⟨A, hAaff, hAcov⟩ := SmallEtale.exists_affineObject_coversTop B S hS F hF hqc
  obtain ⟨ι₁, hι₁, V, f₁, hVaff, hle₁, hcov₁⟩ :=
    SmallEtale.exists_finite_affine_refinement B S hS F A hAaff _ (hW A)
  have := hι₁
  choose b hb using fun t ↦ (Sieve.mem_ofObjects_iff W (f₁ t)).1
    (hle₁ _ (Sieve.ofArrows_mk V f₁ t))
  let q t : V t ⟶ W (b t) := (hb t).some
  have hs₁ : ∀ t, GeneratesLocally J G.val
      (fun j ↦ G.val.restrictₛₗ (q t).op (s (b t) j)) := fun t ↦
    generatesLocally_restrict (q t) (hs (b t))
  have hVcov : J.CoversTop V :=
    GrothendieckTopology.CoversTop.of_exists_hom
      (DCAG.Sites.coversTop_bind hAcov (fun (_ : PUnit.{u + 2}) t ↦ f₁ t) (fun _ ↦ hcov₁))
      fun p ↦ ⟨p.2, ⟨𝟙 _⟩⟩
  have hy : ∀ p : Σ t : ι₁, Fin (n (b t)),
      (c.ι.app k).val.app (op (V p.1))
        (g.val.app (op (V p.1)) (G.val.restrictₛₗ (q p.1).op (s (b p.1) p.2))) = 0 := fun p ↦
    (congrArg (fun φ : G ⟶ c.pt ↦ φ.val.app (op (V p.1))
      (G.val.restrictₛₗ (q p.1).op (s (b p.1) p.2))) hg).trans rfl
  obtain ⟨l, f, hf⟩ := exists_map_eq_zero_of_isColimit_of_finite hc
    (T := Σ t : ι₁, Fin (n (b t))) (U := fun p ↦ V p.1) (fun p ↦ hVaff p.1) k _ hy
  exact ⟨l, f, eq_zero_of_generatesLocally (g ≫ D.map f) hVcov _ hs₁ fun t j ↦ hf ⟨t, j⟩⟩

/-- On a quasi-compact space, let a filtered colimit of modules with epimorphic transition maps be
zero, and let one of its stages be of finite type. Then one of its stages is zero. -/
theorem exists_isZero_of_isColimit_of_epi_of_isZero
    (hqc : IsQuasiCompactSpace B S hS F) {K : Type u} [SmallCategory K] [IsFiltered K]
    {D : K ⥤ Modules.{u, u} B S hS F hF} {c : Cocone D} (hc : IsColimit c)
    (hepi : ∀ {k l : K} (f : k ⟶ l), Epi (D.map f)) (hzero : IsZero c.pt) {k : K}
    (hk : (D.obj k).IsFiniteType) :
    ∃ l, IsZero (D.obj l) := by
  obtain ⟨l, f, hf⟩ := exists_comp_map_eq_zero_of_isColimit_of_isFiniteType hqc hc hk (𝟙 _)
    (hzero.eq_of_tgt _ _)
  refine ⟨l, (IsZero.iff_id_eq_zero _).2 ?_⟩
  have := hepi f
  rw [Category.id_comp] at hf
  exact (cancel_epi (D.map f)).1 (by rw [hf, Category.comp_id, comp_zero])

end AlgebraicGeometry.Space

end
