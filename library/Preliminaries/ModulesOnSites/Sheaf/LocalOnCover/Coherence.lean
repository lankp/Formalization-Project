/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LocalOnCover/Coherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; names of modules. It was
changed by Pat Lank in 2026.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Relocalization
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
import Preliminaries.ModulesOnSites.Topologies.CoherentKernelOnSite

/-!
# Coherence is local on a covering

## Main results

* `DCAG.SheafOfModules.isCoherentOnSite_iff_exists_cover_isCoherentOnSite`: a sheaf of modules is
  coherent if and only if its restrictions to the members of a family of objects that covers the
  site are.

## References

* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 04IX](https://stacks.math.columbia.edu/tag/04IX)
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits Opposite
open AlgebraicGeometry

namespace DCAG.SheafOfModules

universe u v w m u₁ v₁ u₂ v₂

/-- The sections over `V ⟶ U` of the restriction of `M` to `U` are the sections of `M` over `V`. -/
private noncomputable def overObjIso
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} {M : SheafOfModules.{m} R}
    (U : C) (V : Over U) :
    (M.over U).val.obj (op V) ≅ M.val.obj (op V.left) := by
  change (ModuleCat.restrictScalars (RingHom.id _)).obj _ ≅ _
  exact ModuleCat.restrictScalarsId'App (RingHom.id _) rfl _

/-- A generating family of sections over `A` restricts to one over each object of a slice site with
a morphism to `A`. -/
private theorem generates_on_slice
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} {M : SheafOfModules.{m} R}
    {A U : C} {n : ℕ} (s : Fin n → M.val.obj (op A))
    (hs : PresheafOfModules.Generates J M.val s)
    (V : Over U) (g : V.left ⟶ A) :
    PresheafOfModules.Generates (J.over U) (M.over U).val
      (fun i =>
        ((M.val.map g.op (s i) : M.val.obj (op V.left)) :
          (M.over U).val.obj (op V))) := by
  intro W f t
  obtain ⟨S, hS, hSgen⟩ := hs W.left (f.left ≫ g)
    (t : M.val.obj (op W.left))
  refine ⟨(Sieve.overEquiv W).symm S, J.overEquiv_symm_mem_over W S hS, ?_⟩
  intro Z k hk
  have hk' : S k.left := by simpa using hk
  obtain ⟨a, ha⟩ := hSgen Z.left k.left hk'
  refine ⟨a, ?_⟩
  have hc (i : Fin n) :
      M.val.restrictₛₗ (k.left ≫ f.left).op (M.val.map g.op (s i)) =
        M.val.restrictₛₗ (k.left ≫ f.left ≫ g).op (s i) := by
    change M.val.map ((k.left ≫ f.left).op) (M.val.map g.op (s i)) =
      M.val.map (k.left ≫ f.left ≫ g).op (s i)
    have hcomp := M.val.map_comp_apply g.op (k.left ≫ f.left).op (s i)
    have he : g.op ≫ (k.left ≫ f.left).op = (k.left ≫ f.left ≫ g).op := by
      simp only [← op_comp]
      cat_disch
    exact hcomp.symm.trans (M.val.congr_map_apply he (s i))
  change (∑ i, a i • M.val.restrictₛₗ (k.left ≫ f.left).op
      (M.val.map g.op (s i))) = M.val.restrictₛₗ k.left.op t
  simpa only [hc] using ha

/-- The relations of sections of the restriction of `M` to `U`, over an object `V` of the slice, are
the relations of these sections of `M`. -/
private noncomputable def relationsIteratedSliceIso
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} {M : SheafOfModules.{m} R}
    (U : C) (V : Over U) {n : ℕ}
    (s : Fin n → (M.over U).val.obj (op V)) :
    ((PresheafOfModules.pushforward₀ (F := (Over.iteratedSliceEquiv V).inverse)
      ((Over.forget V).op ⋙ (R.over U).obj)).obj
      (PresheafOfModules.relations (M.over U).val s)) ≅
      PresheafOfModules.relations M.val
        (fun i => (overObjIso (R := R) (M := M) U V).hom.hom (s i)) :=
  PresheafOfModules.isoMk (fun Z => Iso.refl _)
/-- The relations of sections of `M` over `V` are the relations of these sections of the restriction
of `M` to `U`. -/
private noncomputable def relationsIteratedSliceSymmIso
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} {M : SheafOfModules.{m} R}
    (U : C) (V : Over U) {n : ℕ}
    (s : Fin n → M.val.obj (op V.left)) :
    ((PresheafOfModules.pushforward₀ (F := (Over.iteratedSliceEquiv V).functor)
      ((Over.forget V.left).op ⋙ R.obj)).obj
      (PresheafOfModules.relations M.val s)) ≅
      PresheafOfModules.relations (M.over U).val
        (fun i => (overObjIso U V).inv.hom (s i)) :=
  PresheafOfModules.isoMk (fun Z => Iso.refl _)

/-- The restriction to `V` of the relations of sections of `M` over `U` is the presheaf of relations
of the restricted sections. -/
private noncomputable def relationsRestrictIso
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} (M : SheafOfModules.{m} R)
    {U : C} {n : ℕ} (s : Fin n → M.val.obj (op U)) (V : Over U) :
    ((PresheafOfModules.pushforward₀ (Over.forget V)
      ((Over.forget U).op ⋙ R.obj)).obj
      (PresheafOfModules.relations M.val s)) ≅
    PresheafOfModules.relations (M.over U).val
      (fun i => M.val.map V.hom.op (s i)) := by
  let e (W : (Over V)ᵒᵖ) :
      (((PresheafOfModules.pushforward₀ (Over.forget V)
        ((Over.forget U).op ⋙ R.obj)).obj
        (PresheafOfModules.relations M.val s)).obj W) ≅
      (PresheafOfModules.relations (M.over U).val
        (fun i => M.val.map V.hom.op (s i))).obj W := by
    refine LinearEquiv.toModuleIso (LinearEquiv.ofEq _ _ ?_)
    congr 1
    congr 1
    funext i
    change M.val.map W.unop.left.hom.op (s i) =
      M.val.map W.unop.hom.left.op (M.val.map V.hom.op (s i))
    rw [← M.val.map_comp_apply, ← op_comp, Over.w W.unop.hom]
  refine PresheafOfModules.isoMk e ?_
  intro W Z f
  ext a
  rfl

/-- An equivalence of sites carries a covering family of objects to a covering family. -/
private theorem coversTop_map_of_denseEquiv
    {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
    {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D}
    (e : C ≌ D) [e.functor.IsDenseSubsite J K]
    {I : Type*} (Xc : I → C) (hX : J.CoversTop Xc) :
    K.CoversTop (fun i => e.functor.obj (Xc i)) := by
  intro Z
  let S := Sieve.ofObjects Xc (e.inverse.obj Z)
  have hS : S ∈ J (e.inverse.obj Z) := hX (e.inverse.obj Z)
  have hpush : S.functorPushforward e.functor ∈ K
      (e.functor.obj (e.inverse.obj Z)) :=
    (e.functor.functorPushforward_mem_iff J K).2 hS
  have hcover : Sieve.ofObjects (fun i => e.functor.obj (Xc i))
      (e.functor.obj (e.inverse.obj Z)) ∈ K (e.functor.obj (e.inverse.obj Z)) :=
    K.superset_covering (Sieve.functorPushforward_ofObjects_le _ _ _) hpush
  have hpull := K.pullback_stable (e.counitIso.inv.app Z) hcover
  refine K.superset_covering ?_ hpull
  intro T f hf
  rw [Sieve.pullback_apply] at hf
  change (∃ i, Nonempty (T ⟶ e.functor.obj (Xc i))) at hf ⊢
  exact hf

/-- The inverse of an equivalence of sites carries a generating family of sections to one. -/
private theorem generates_pushforward_of_equiv
    {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
    {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D}
    (e : C ≌ D) [e.functor.IsDenseSubsite J K]
    {S : Cᵒᵖ ⥤ RingCat.{w}} {M : PresheafOfModules.{m} S} {A : C} {n : ℕ}
    {s : Fin n → M.obj (op A)} (hs : PresheafOfModules.Generates J M s) :
    PresheafOfModules.Generates K ((PresheafOfModules.pushforward₀ (F := e.inverse) S).obj M)
      (U := e.functor.obj A) (fun j => M.map (e.unitInv.app A).op (s j)) := by
  intro Z f t
  let f' : e.inverse.obj Z ⟶ A := e.inverse.map f ≫ e.unitInv.app A
  obtain ⟨T, hT, hTgen⟩ := hs (e.inverse.obj Z) f' t
  refine ⟨(T.functorPushforward e.functor).pullback (e.counitIso.inv.app Z),
    K.pullback_stable (e.counitIso.inv.app Z)
      ((e.functor.functorPushforward_mem_iff J K).2 hT), fun Y g hg => ?_⟩
  rw [Sieve.pullback_apply, Sieve.mem_functorPushforward_functor] at hg
  have htri : e.inverse.map (g ≫ e.counitIso.inv.app Z) ≫ e.unitInv.app (e.inverse.obj Z) =
      e.inverse.map g := by
    rw [Functor.map_comp, Category.assoc, Equivalence.inverse_counitInv_comp]
    exact Category.comp_id _
  obtain ⟨a, ha⟩ := hTgen (e.inverse.obj Y) (e.inverse.map g) (htri ▸ hg)
  refine ⟨a, Eq.trans (Finset.sum_congr rfl fun j _ => ?_) ha⟩
  refine congrArg (fun z => a j • z) ((M.map_comp_apply _ _ (s j)).symm.trans
    (M.congr_map_apply ?_ (s j)))
  exact congrArg Quiver.Hom.op (show e.inverse.map (g ≫ f) ≫ e.unitInv.app A = e.inverse.map g ≫ f'
    by rw [Functor.map_comp, Category.assoc])

/-- The direct image along an equivalence of sites preserves sheaves of modules of finite type. -/
private theorem isFiniteType_pushforward_of_equiv
    {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
    {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D}
    (e : C ≌ D) [e.functor.IsDenseSubsite J K]
    {S : Cᵒᵖ ⥤ RingCat.{w}} {M : PresheafOfModules.{m} S}
    (hM : PresheafOfModules.IsFiniteType J M) :
    PresheafOfModules.IsFiniteType K
      ((PresheafOfModules.pushforward₀ (F := e.inverse) S).obj M) := by
  obtain ⟨I, A, hA, hgen⟩ := hM.exists_generators
  refine ⟨⟨Set.range fun i => e.functor.obj (A i), Subtype.val, fun Z => ?_, ?_⟩⟩
  · refine K.superset_covering (fun Y f hf => ?_) (coversTop_map_of_denseEquiv e A hA Z)
    rw [Sieve.mem_ofObjects_iff] at hf ⊢
    obtain ⟨i, ⟨g⟩⟩ := hf
    exact ⟨⟨_, ⟨i, rfl⟩⟩, ⟨g⟩⟩
  · rintro ⟨_, ⟨i, rfl⟩⟩
    obtain ⟨n, s, hs⟩ := hgen i
    exact ⟨n, _, generates_pushforward_of_equiv e hs⟩

/-- Sections that generate the restriction of `M` to the slice over `U` generate `M`. -/
private theorem generates_of_pushforward_forget
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Cᵒᵖ ⥤ RingCat.{w}} {M : PresheafOfModules.{m} R}
    {U : C} {V : Over U} {n : ℕ}
    (s : Fin n → M.obj (op V.left))
    (hs : PresheafOfModules.Generates (J.over U)
      ((PresheafOfModules.pushforward₀ (Over.forget U) R).obj M) s) :
    PresheafOfModules.Generates J M s := by
  intro W f t
  let Y : Over U := Over.mk (f ≫ V.hom)
  let q : Y ⟶ V := Over.homMk f
  obtain ⟨T, hT, hTgen⟩ := hs Y q t
  refine ⟨Sieve.overEquiv Y T, (J.mem_over_iff T).mp hT, ?_⟩
  intro Z k hk
  have hk' : T (Over.homMk k : Over.mk (k ≫ Y.hom) ⟶ Y) := by
    exact (Sieve.overEquiv_iff T k).mp hk
  let Z' : Over U := Over.mk (k ≫ Y.hom)
  let q' : Z' ⟶ Y := Over.homMk k
  obtain ⟨a, ha⟩ := hTgen Z' q' hk'
  refine ⟨a, ?_⟩
  change (∑ i, a i • M.restrictₛₗ (k ≫ f).op (s i)) = M.restrictₛₗ k.op t
  convert ha using 1 <;> rfl

private theorem generates_transport_obj
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Cᵒᵖ ⥤ RingCat.{w}} {M : PresheafOfModules.{m} R}
    {A B : C} (h : A = B) {n : ℕ} (s : Fin n → M.obj (op A))
    (hs : PresheafOfModules.Generates J M s) :
    PresheafOfModules.Generates J M
      (fun i => h ▸ s i) := by
  cases h
  exact hs

/-- A presheaf of modules is of finite type if its restrictions to the objects of a covering family
are. -/
private theorem isFiniteType_of_restrictions
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Cᵒᵖ ⥤ RingCat.{w}} {M : PresheafOfModules.{m} R}
    {I : Type u₁} (U : I → C) (hU : J.CoversTop U)
    (hM : ∀ i, PresheafOfModules.IsFiniteType (J.over (U i))
      ((PresheafOfModules.pushforward₀ (Over.forget (U i)) R).obj M)) :
    PresheafOfModules.IsFiniteType J M := by
  classical
  choose Ii Vi hVi hgen using fun i => (hM i).exists_generators
  let A : (Σ i, Ii i) → C := fun j => (Vi j.1 j.2).left
  let T : Set C := Set.range A
  have hflat : J.CoversTop A := hU.over hVi
  refine ⟨⟨T, fun t => t.1, ?_, ?_⟩⟩
  · intro Z
    apply J.superset_covering ?_ (hflat Z)
    intro Y f hf
    rw [Sieve.mem_ofObjects_iff] at hf ⊢
    obtain ⟨j, ⟨g⟩⟩ := hf
    exact ⟨⟨A j, ⟨j, rfl⟩⟩, ⟨g⟩⟩
  · intro t
    change ∃ (n : ℕ) (s : Fin n → M.obj (op (t : C))),
      PresheafOfModules.Generates J M s
    obtain ⟨j, hj⟩ := t.2
    obtain ⟨n, s, hs⟩ := hgen j.1 j.2
    let s' : Fin n → M.obj (op (A j)) := fun i => s i
    have hs' : PresheafOfModules.Generates J M s' :=
      generates_of_pushforward_forget s hs
    exact ⟨n, fun i => hj ▸ s' i,
      generates_transport_obj (M := M) hj s' hs'⟩

/-- The objects of the slice over `U` with a morphism to a member of the family `Xc`. -/
private def inducedCoverInSlice {C : Type u} [Category.{v} C] {U : C}
    {I : Type w} (Xc : I → C) :
    (Σ i, Σ V : Over U, V.left ⟶ Xc i) → Over U := fun j => j.2.1

/-- If the family `Xc` covers the site, then the family `inducedCoverInSlice Xc` covers the slice.
-/
private theorem inducedCoverInSlice_coversTop
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    {I : Type w} (Xc : I → C) (hX : J.CoversTop Xc) (U : C) :
    (J.over U).CoversTop (inducedCoverInSlice Xc) := by
  intro Z
  rw [J.mem_over_iff]
  apply J.superset_covering ?_ (hX Z.left)
  intro T f hf
  rw [Sieve.overEquiv_iff]
  obtain ⟨i, ⟨g⟩⟩ := (Sieve.mem_ofObjects_iff Xc f).mp hf
  refine ⟨⟨i, ⟨Over.mk (f ≫ Z.hom), g⟩⟩, ?_⟩
  exact ⟨𝟙 _⟩

/-- If the presheaf of modules of a sheaf of modules is of finite type, then so is that of its
restriction to a slice. -/
theorem isFiniteType_over
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
    (M : SheafOfModules.{m} R)
    (hM : PresheafOfModules.IsFiniteType J M.val) (U : C) :
    PresheafOfModules.IsFiniteType (J.over U) (M.over U).val := by
  classical
  obtain ⟨I, A, hA, hgen⟩ := hM.exists_generators
  refine ⟨⟨(Σ i, Σ V : Over U, V.left ⟶ A i), inducedCoverInSlice A,
    inducedCoverInSlice_coversTop J A hA U, ?_⟩⟩
  intro j
  obtain ⟨n, s, hs⟩ := hgen j.1
  exact ⟨n, fun i => M.val.map j.2.2.op (s i),
    generates_on_slice s hs (j.2.1) j.2.2⟩

/-- The presheaf of modules of a sheaf of modules is of finite type if those of its restrictions to
the members of a family of objects that covers the site are. -/
theorem isFiniteType_of_over
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
    (M : SheafOfModules.{m} R)
    {I : Type u₁} (U : I → C) (hU : J.CoversTop U)
    (hM : ∀ i, PresheafOfModules.IsFiniteType
      (J.over (U i)) (M.over (U i)).val) :
    PresheafOfModules.IsFiniteType J M.val := by
  exact isFiniteType_of_restrictions U hU hM

/-- Let `s` be a finite family of sections of a sheaf of modules over `A`. The relations between the
sections `s` are of finite type if they are on each member of a family of objects that covers the
slice over `A`. -/
theorem relations_isFiniteType_of_coversTop
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
    (M : SheafOfModules.{m} R) {A : C} {n : ℕ} (s : Fin n → M.val.obj (op A))
    {I : Type u₁} (V : I → Over A) (hV : (J.over A).CoversTop V)
    (hrel : ∀ i, PresheafOfModules.IsFiniteType (J.over (V i).left)
      (PresheafOfModules.relations M.val
        (fun j => M.val.restrictₛₗ (V i).hom.op (s j)))) :
    PresheafOfModules.IsFiniteType (J.over A) (PresheafOfModules.relations M.val s) := by
  apply isFiniteType_of_restrictions V hV
  intro i
  let : (V i).iteratedSliceEquiv.symm.functor.IsDenseSubsite
      (J.over (V i).left) ((J.over A).over (V i)) := by
    change (V i).iteratedSliceEquiv.inverse.IsDenseSubsite
      (J.over (V i).left) ((J.over A).over (V i))
    infer_instance
  have hiter := presheaf_isFiniteType_of_iso
    (relationsIteratedSliceSymmIso (R := R) (M := M) A (V i)
      (fun j => M.val.restrictₛₗ (V i).hom.op (s j)))
    (isFiniteType_pushforward_of_equiv (K := (J.over A).over (V i))
      (Over.iteratedSliceEquiv (V i)).symm (hrel i))
  exact presheaf_isFiniteType_of_iso (relationsRestrictIso M s (V i)).symm hiter

/-- The restriction of a coherent sheaf of modules to a slice is coherent. -/
theorem isCoherentOnSite_over
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
    (M : SheafOfModules.{m} R) (hM : SheafOfModules.IsCoherentOnSite M) (A : C) :
    SheafOfModules.IsCoherentOnSite (R := R.over A) (M.over A) := by
  refine .mk' (isFiniteType_over M hM.isFiniteType A) ?_
  intro V n s
  let s' : Fin n → M.val.obj (op V.left) := fun j =>
    (overObjIso (R := R) (M := M) A V).hom.hom (s j)
  have hbase := hM.kernel_isFiniteType V.left n s'
  let e := (Over.iteratedSliceEquiv V).symm
  let : e.functor.IsDenseSubsite (J.over V.left) ((J.over A).over V) := by
    dsimp [e]
    infer_instance
  have hpush := isFiniteType_pushforward_of_equiv
    (J := J.over V.left) (K := (J.over A).over V) e hbase
  exact presheaf_isFiniteType_of_iso
    (relationsIteratedSliceSymmIso (R := R) (M := M) A V s') hpush

/-- A sheaf of modules is coherent if its restrictions to the members of a family of objects that
covers the site are. -/
theorem isCoherentOnSite_of_coversTop
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
    (M : SheafOfModules.{m} R) {I : Type (max u v)} (U : I → C) (hU : J.CoversTop U)
    (hM : ∀ i, SheafOfModules.IsCoherentOnSite (R := R.over (U i)) (M.over (U i))) :
    SheafOfModules.IsCoherentOnSite M := by
  refine .mk' (isFiniteType_of_over M U hU (fun i => (hM i).isFiniteType)) ?_
  intro A n s
  refine relations_isFiniteType_of_coversTop M s (inducedCoverInSlice U)
    (inducedCoverInSlice_coversTop J U hU A) ?_
  rintro ⟨i, V, g⟩
  let W : Over (U i) := Over.mk g
  let t : Fin n → (M.over (U i)).val.obj (op W) :=
    fun j => M.val.map V.hom.op (s j)
  have hrel := (hM i).kernel_isFiniteType W n t
  let : W.iteratedSliceEquiv.functor.IsDenseSubsite
      ((J.over (U i)).over W) (J.over V.left) := by
    change W.iteratedSliceEquiv.functor.IsDenseSubsite
      ((J.over (U i)).over W) (J.over W.left)
    infer_instance
  exact presheaf_isFiniteType_of_iso
    (relationsIteratedSliceIso (M := M) (U i) W t)
    (isFiniteType_pushforward_of_equiv (K := J.over V.left)
      (Over.iteratedSliceEquiv W) hrel)

variable (X : AlgebraicGeometry.RingedSite.{u, v, w})
  (F : SheafOfModules.{m} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))

/-- A sheaf of modules is coherent if and only if its restrictions to the members of a family of
objects that covers the site are. -/
@[stacks 03DN "coherent"]
theorem isCoherentOnSite_iff_exists_cover_isCoherentOnSite :
    SheafOfModules.IsCoherentOnSite F ↔
      ∃ (I : Type (max u v)) (U : I → X.C), X.J.CoversTop U ∧
        ∀ i : I, SheafOfModules.IsCoherentOnSite
          (R := (DCAG.SheafOfModules.Tensor.ringSheaf (X.over (U i)).O)) (F.over (U i)) := by
  constructor
  · intro h
    obtain ⟨I, U, hU, -⟩ := h.isFiniteType.exists_generators
    let I' := ULift.{max u v} I
    have hU' : X.J.CoversTop (fun i : I' => U i.down) := by
      intro Z
      have hS : Sieve.ofObjects (fun i : I' => U i.down) Z =
          Sieve.ofObjects U Z := by
        ext Y f
        rw [Sieve.mem_ofObjects_iff, Sieve.mem_ofObjects_iff]
        constructor
        · rintro ⟨i, ⟨g⟩⟩
          exact ⟨i.down, ⟨g⟩⟩
        · rintro ⟨i, ⟨g⟩⟩
          exact ⟨ULift.up i, ⟨g⟩⟩
      simpa [hS] using hU Z
    refine ⟨I', fun i => U i.down, hU', ?_⟩
    intro i
    exact isCoherentOnSite_over F h (U i.down)
  · rintro ⟨I, U, hU, hlocal⟩
    exact isCoherentOnSite_of_coversTop F U hU hlocal

end DCAG.SheafOfModules

end
