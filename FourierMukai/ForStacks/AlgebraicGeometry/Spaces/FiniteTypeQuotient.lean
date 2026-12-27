/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.CategoryTheory.Subobject.Colimit
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteTypeSubmoduleQcqs
public import StacksFrontier.AlgebraicGeometry.Spaces.Limits.FiniteTypeFilteredColimitVanishing

/-!
# Finite type submodules surjecting onto a module of finite type

Let `X` be a quasi-compact and quasi-separated algebraic space and `f : 𝒢 ⟶ ℱ` an epimorphism
of `𝒪_X`-modules with `𝒢` quasi-coherent and `ℱ` of finite type.  Then `f` restricts to an
epimorphism on a quasi-coherent submodule of finite type of `𝒢`.  This is the analogue for
algebraic spaces of AxiomMath's `AlgebraicGeometry.exists_finiteTypeQuasicoherentSubobject_epi_comp`
for schemes.

## Main definitions

* `AlgebraicGeometry.Space.cokernelArrowFunctor`: the diagram of quotients `ℱ / P k` of a module
  by a monotone family of submodules, with its projections
  `AlgebraicGeometry.Space.cokernelArrowFunctorπ`.

## Main results

* `AlgebraicGeometry.Space.exists_eq_top_of_forall_le_imp_eq_top_of_monotone`: on a
  quasi-compact algebraic space, a monotone family of submodules of a module of finite type,
  indexed by a small directed order and contained in no proper submodule, has the whole module
  as a member.
* `AlgebraicGeometry.Space.exists_eq_top_of_forall_le_imp_eq_top_of_directed`: the same for a
  directed family with any index type.
* `AlgebraicGeometry.Space.exists_forall_isIso_of_isColimit_of_mono`: an increasing sequence of
  submodules whose union is of finite type is stationary.
* `AlgebraicGeometry.Space.exists_finiteTypeQuasicoherentSubobject_epi_comp`: the statement
  above.

## References

* [Stacks Project, Tag 0829](https://stacks.math.columbia.edu/tag/0829)
* [Stacks Project, Tag 07V9](https://stacks.math.columbia.edu/tag/07V9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Quotients

variable {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}
  {M : Modules.{u, u} B S hS F hF} {K : Type u} [Preorder K] (P : K → Subobject M)
  (hP : Monotone P)

/-- The diagram `k ↦ M / P k` of the quotients of a module `M` by a monotone family `P` of
submodules. -/
def cokernelArrowFunctor : K ⥤ Modules.{u, u} B S hS F hF where
  obj k := cokernel (P k).arrow
  map {k l} h := cokernel.map _ _ (Subobject.ofLE _ _ (hP (leOfHom h))) (𝟙 M) (by simp)
  map_id k := coequalizer.hom_ext (by simp)
  map_comp f g := coequalizer.hom_ext (by simp)

/-- The projections `M ⟶ M / P k`, as a natural transformation from the constant diagram. -/
def cokernelArrowFunctorπ : (Functor.const K).obj M ⟶ cokernelArrowFunctor P hP where
  app k := cokernel.π (P k).arrow
  naturality k l h := by simp [cokernelArrowFunctor]

instance (k : K) : Epi ((cokernelArrowFunctorπ P hP).app k) :=
  inferInstanceAs (Epi (cokernel.π (P k).arrow))

/-- The composite `P k ⟶ M ⟶ M / P k` of the inclusion of the submodule and the projection to the
quotient is zero. -/
@[reassoc (attr := simp)]
theorem arrow_cokernelArrowFunctorπ_app (k : K) :
    (P k).arrow ≫ (cokernelArrowFunctorπ P hP).app k = 0 :=
  cokernel.condition _

/-- For `k ≤ l`, the projection `M ⟶ M / P k` followed by the transition morphism
`M / P k ⟶ M / P l` of the diagram of quotients is the projection `M ⟶ M / P l`. -/
@[reassoc (attr := simp)]
theorem cokernelArrowFunctorπ_app_comp_map {k l : K} (h : k ⟶ l) :
    (cokernelArrowFunctorπ P hP).app k ≫ (cokernelArrowFunctor P hP).map h =
      (cokernelArrowFunctorπ P hP).app l :=
  ((cokernelArrowFunctorπ P hP).naturality h).symm.trans (Category.id_comp _)

instance {k l : K} (h : k ⟶ l) : Epi ((cokernelArrowFunctor P hP).map h) :=
  have : Epi ((cokernelArrowFunctorπ P hP).app k ≫ (cokernelArrowFunctor P hP).map h) := by
    rw [cokernelArrowFunctorπ_app_comp_map]
    infer_instance
  epi_of_epi ((cokernelArrowFunctorπ P hP).app k) _

/-- The quotient `M / P k` is zero if and only if `P k` is all of `M`. -/
theorem isZero_cokernelArrowFunctor_obj_iff (k : K) :
    IsZero ((cokernelArrowFunctor P hP).obj k) ↔ P k = ⊤ := by
  rw [← Subobject.isIso_arrow_iff_eq_top]
  exact ⟨fun h ↦ have := Preadditive.epi_of_isZero_cokernel _ h; isIso_of_mono_of_epi _,
    fun h ↦ (Preadditive.epi_iff_isZero_cokernel' _ (cokernelIsCokernel (P k).arrow)).1
      h.epi_of_iso⟩

variable [Nonempty K] [IsDirectedOrder K]

/-- The colimit of the quotients `M / P k` by a directed family of submodules contained in no
proper submodule of `M` is zero. -/
theorem isZero_of_isColimit_cokernelArrowFunctor
    (hsup : ∀ N : Subobject M, (∀ k, P k ≤ N) → N = ⊤)
    {c : Cocone (cokernelArrowFunctor P hP)} (hc : IsColimit c) : IsZero c.pt := by
  let k₀ : K := Classical.arbitrary K
  obtain ⟨q, hq₀⟩ : ∃ q : M ⟶ c.pt, (cokernelArrowFunctorπ P hP).app k₀ ≫ c.ι.app k₀ = q :=
    ⟨_, rfl⟩
  have hq (k : K) : (cokernelArrowFunctorπ P hP).app k ≫ c.ι.app k = q := by
    obtain ⟨l, hkl, hl⟩ := exists_ge_ge k k₀
    rw [← c.w (homOfLE hkl), ← Category.assoc, cokernelArrowFunctorπ_app_comp_map, ← hq₀,
      ← c.w (homOfLE hl), ← Category.assoc, cokernelArrowFunctorπ_app_comp_map]
  have hle (k : K) : P k ≤ kernelSubobject q :=
    Subobject.le_of_comm (factorThruKernelSubobject q (P k).arrow (by
      rw [← hq k, arrow_cokernelArrowFunctorπ_app_assoc, zero_comp]))
      (factorThruKernelSubobject_comp_arrow _ _ _)
  have hq0 : q = 0 := by
    have h := (kernelSubobject_factors_iff q (𝟙 M)).1 (hsup _ hle ▸ Subobject.top_factors _)
    rwa [Category.id_comp] at h
  refine (IsZero.iff_id_eq_zero _).2 (hc.hom_ext fun k ↦
    (cancel_epi ((cokernelArrowFunctorπ P hP).app k)).1 ?_)
  rw [Category.comp_id, comp_zero, comp_zero, hq k, hq0]

include hP in
/-- On a quasi-compact algebraic space, a monotone family of submodules of a module `M` of
finite type which is indexed by a small nonempty directed order and contained in no proper
submodule of `M` has `M` as a member.

The colimit of the quotients `M / P k` is zero, and these quotients are of finite type with
epimorphic transition maps, so one of them is zero by AxiomMath's
`AlgebraicGeometry.Space.exists_isZero_of_isColimit_of_epi_of_isZero`.  For schemes this is
AxiomMath's `AlgebraicGeometry.exists_eq_top_of_iSup_eq_top_of_monotone`. -/
theorem exists_eq_top_of_forall_le_imp_eq_top_of_monotone (hqc : IsQuasiCompactSpace B S hS F)
    (hM : M.IsFiniteType) (hsup : ∀ N : Subobject M, (∀ k, P k ≤ N) → N = ⊤) :
    ∃ k, P k = ⊤ := by
  obtain ⟨l, hl⟩ := exists_isZero_of_isColimit_of_epi_of_isZero hqc
    (colimit.isColimit (cokernelArrowFunctor P hP)) (fun _ ↦ inferInstance)
    (isZero_of_isColimit_cokernelArrowFunctor P hP hsup (colimit.isColimit _))
    (k := Classical.arbitrary K) (Stacks.SheafOfModules.isFiniteType_of_epi
      (R := Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)
      ((cokernelArrowFunctorπ P hP).app _) hM)
  exact ⟨l, (isZero_cokernelArrowFunctor_obj_iff P hP l).1 hl⟩

omit [Preorder K] [Nonempty K] [IsDirectedOrder K] in
/-- On a quasi-compact algebraic space, a nonempty directed family of submodules of a module `M`
of finite type which is contained in no proper submodule of `M` has `M` as a member.  For schemes
this is AxiomMath's `AlgebraicGeometry.top_mem_of_directedOn_of_sSup_eq_top`. -/
theorem exists_eq_top_of_forall_le_imp_eq_top_of_directed {ι : Type*} [Nonempty ι]
    {Q : ι → Subobject M} (hQ : Directed (· ≤ ·) Q) (hqc : IsQuasiCompactSpace B S hS F)
    (hM : M.IsFiniteType) (hsup : ∀ N : Subobject M, (∀ i, Q i ≤ N) → N = ⊤) :
    ∃ i, Q i = ⊤ := by
  have hes : EssentiallySmall.{u} (smallEtaleRingedSite B S hS F hF).C :=
    inferInstanceAs (EssentiallySmall.{u} (SmallEtale B S hS F))
  have hgr : IsGrothendieckAbelian.{u} (Modules.{u, u} B S hS F hF) :=
    SheafOfModules.isGrothendieckAbelian_of_essentiallySmall _
  let e := orderIsoShrink.{u} (Set.range Q)
  have hQe (i : ι) : (e.symm (e ⟨Q i, i, rfl⟩)).1 = Q i := by simp
  have : Nonempty (Shrink.{u} (Set.range Q)) := ⟨e ⟨Q (Classical.arbitrary ι), _, rfl⟩⟩
  have : IsDirectedOrder (Shrink.{u} (Set.range Q)) := ⟨fun a b ↦ by
    obtain ⟨i, hi⟩ := (e.symm a).2
    obtain ⟨j, hj⟩ := (e.symm b).2
    obtain ⟨l, hil, hjl⟩ := hQ i j
    refine ⟨e ⟨Q l, l, rfl⟩, ?_, ?_⟩
    · rw [← e.symm.le_iff_le, ← Subtype.coe_le_coe, ← hi, hQe]
      exact hil
    · rw [← e.symm.le_iff_le, ← Subtype.coe_le_coe, ← hj, hQe]
      exact hjl⟩
  obtain ⟨k, hk⟩ := exists_eq_top_of_forall_le_imp_eq_top_of_monotone (fun k ↦ (e.symm k).1)
    (fun _ _ h ↦ e.symm.monotone h) hqc hM fun N hN ↦ hsup N fun i ↦ hQe i ▸ hN _
  obtain ⟨i, hi⟩ := (e.symm k).2
  exact ⟨i, hi.trans hk⟩

omit [Preorder K] [Nonempty K] [IsDirectedOrder K] in
/-- **An increasing sequence of submodules whose union is of finite type is stationary**, on a
quasi-compact algebraic space: if the maps of a sequence of modules to its colimit are monomorphisms
and the colimit is of finite type, then all but finitely many of them are isomorphisms. -/
theorem exists_forall_isIso_of_isColimit_of_mono {D : ℕ ⥤ Modules.{u, u} B S hS F hF}
    {c : Cocone D} (hc : IsColimit c) (hm : ∀ n, Mono (c.ι.app n))
    (hqc : IsQuasiCompactSpace B S hS F) (hfin : c.pt.IsFiniteType) :
    ∃ n, ∀ m, n ≤ m → IsIso (c.ι.app m) := by
  let Q (n : ℕ) : Subobject c.pt := Subobject.mk (c.ι.app n)
  have hQ : Monotone Q := fun m n h ↦
    Subobject.mk_le_mk_of_comm (D.map (homOfLE h)) (c.w (homOfLE h))
  obtain ⟨n, hn⟩ := exists_eq_top_of_forall_le_imp_eq_top_of_directed hQ.directed_le hqc hfin
    fun N hN ↦ (Subobject.isIso_arrow_iff_eq_top N).1 (by
      have hd : hc.desc ⟨_, { app := fun n ↦ Subobject.ofMkLE _ N (hN n)
                              naturality := fun _ _ _ ↦ (cancel_mono N.arrow).1 (by simp) }⟩ ≫
          N.arrow = 𝟙 _ := hc.hom_ext fun n ↦ by simp
      have : IsSplitEpi N.arrow := ⟨⟨_, hd⟩⟩
      exact isIso_of_mono_of_isSplitEpi _)
  exact ⟨n, fun m h ↦ (Subobject.isIso_iff_mk_eq_top _).2 (top_le_iff.1 (hn ▸ hQ h))⟩

end Quotients

/-- On a quasi-compact and quasi-separated algebraic space, an epimorphism `f : 𝒢 ⟶ ℱ` from a
quasi-coherent module onto a module of finite type stays an epimorphism after restriction to a
suitable quasi-coherent submodule of finite type of `𝒢`.

By AxiomMath's
`Space.isFiltered_and_nonempty_isColimit_finiteTypeQuasicoherentSubobjectCocone_of_qcqs`
(Stacks, Tag 0829), `𝒢` is the filtered colimit of its quasi-coherent submodules of finite type;
their images in `ℱ` form a directed family contained in no proper submodule of `ℱ`, so one of
them is `ℱ`.  For Noetherian schemes this is AxiomMath's
`AlgebraicGeometry.exists_finiteTypeQuasicoherentSubobject_epi_comp`. -/
theorem exists_finiteTypeQuasicoherentSubobject_epi_comp
    (X : AlgebraicSpaces B S hS) (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsAbsolutelyQuasiSeparated B S hS B.contains_terminal X.1)
    {G M : Modules.{u, u} B S hS X.1 X.2}
    [G.IsQuasicoherentOnSite] (hM : M.IsFiniteType) (f : G ⟶ M) [Epi f] :
    ∃ T : FiniteTypeQuasicoherentSubobject B S hS X.1 X.2 G, Epi (T.obj.arrow ≫ f) := by
  obtain ⟨hfil, ⟨hc⟩⟩ :=
    isFiltered_and_nonempty_isColimit_finiteTypeQuasicoherentSubobjectCocone_of_qcqs
      B.contains_terminal X hqc hqs G
  have hdir : Directed (· ≤ ·) fun T : FiniteTypeQuasicoherentSubobject B S hS X.1 X.2 G ↦
      imageSubobject (T.obj.arrow ≫ f) := by
    have hmono {T U : FiniteTypeQuasicoherentSubobject B S hS X.1 X.2 G} (h : T ⟶ U) :
        imageSubobject (T.obj.arrow ≫ f) ≤ imageSubobject (U.obj.arrow ≫ f) := by
      rw [← Subobject.ofLE_arrow (leOfHom h.hom), Category.assoc]
      exact imageSubobject_comp_le _ _
    intro T U
    obtain ⟨V, hTV, hUV, -⟩ := IsFilteredOrEmpty.cocone_objs T U
    exact ⟨V, hmono hTV, hmono hUV⟩
  have := hfil.nonempty
  have : Epi (X := (finiteTypeQuasicoherentSubobjectCocone B S hS X.1 X.2 G).pt) f := ‹Epi f›
  obtain ⟨T, hT⟩ := exists_eq_top_of_forall_le_imp_eq_top_of_directed hdir hqc hM fun N hN ↦
    Subobject.eq_top_of_forall_imageSubobject_comp_le hc f N hN
  refine ⟨T, ?_⟩
  have : Epi (imageSubobject (T.obj.arrow ≫ f)).arrow :=
    (Subobject.epi_iff_mk_eq_top _).2 (by rwa [Subobject.mk_arrow])
  have h := epi_comp (factorThruImageSubobject (T.obj.arrow ≫ f))
    (imageSubobject (T.obj.arrow ≫ f)).arrow
  rwa [imageSubobject_arrow_comp] at h

end AlgebraicGeometry.Space
