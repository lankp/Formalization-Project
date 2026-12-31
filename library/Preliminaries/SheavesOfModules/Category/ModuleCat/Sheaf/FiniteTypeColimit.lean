/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FiniteTypeColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomStalk
public import Preliminaries.SheavesOfModules.Colimits

/-!
# Directed colimits of sheaves of modules that are of finite type

## Main results

* `DCAG.SheafOfModules.exists_local_lift_from_stage`: a section of a directed colimit comes from a
  member of the system near every point.
* `DCAG.SheafOfModules.exists_epi_to_colimit_of_isFiniteType`: Let a directed colimit of modules on
  a quasi-compact space be of finite type. Then it is a quotient of a member of the system.
* `DCAG.SheafOfModules.exists_isIso_to_colimit_of_isFiniteType`: Let a directed colimit of modules
  on a quasi-compact space be of finite type, with injective transition maps. Then it is a member of
  the system.

## References

* [Stacks Project, Tag 01BB](https://stacks.math.columbia.edu/tag/01BB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace DCAG.SheafOfModules

variable {X : TopCat.{u}}
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ U, HasWeakSheafify ((Opens.grothendieckTopology X).over U) AddCommGrpCat.{u}]
  [∀ U, ((Opens.grothendieckTopology X).over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
  {I : Type u} [Preorder I] [Nonempty I] [IsDirectedOrder I]

omit [∀ U, HasWeakSheafify ((Opens.grothendieckTopology X).over U) AddCommGrpCat.{u}]
  [∀ U, ((Opens.grothendieckTopology X).over U).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- A section of a directed colimit comes from a member of the system near every point. -/
lemma exists_local_lift_from_stage (F : I ⥤ SheafOfModules.{u} R)
    (V : Opens X) (x : X) (hxV : x ∈ V)
    (s : (colimit F).val.presheaf.obj (op V)) :
    ∃ (W : Opens X) (hWV : W ≤ V) (_hxW : x ∈ W) (i : I)
      (t : (F.obj i).val.presheaf.obj (op W)),
      (ConcreteCategory.hom (((SheafOfModules.toSheaf R).map
        (colimit.ι F i)).hom.app (op W))) t =
        (colimit F).val.presheaf.map (homOfLE hWV).op s := by
  let St := AlgebraicGeometry.SheafOfModules.stalkFunctor R x
  obtain ⟨i, ti, hti⟩ := Concrete.isColimit_exists_rep (F ⋙ St)
    (isColimitOfPreserves St (colimit.isColimit F))
    (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (colimit F).val.presheaf V x hxV s)
  obtain ⟨V₀, hxV₀, t₀, rfl⟩ := TopCat.Presheaf.exists_germ_eq (F.obj i).val.presheaf ti
  let f := ((SheafOfModules.toSheaf R).map (colimit.ι F i)).hom
  obtain ⟨W, hxW, hWV₀, hWV, hs⟩ := TopCat.Presheaf.germ_eq (colimit F).val.presheaf x hxV₀ hxV
    (f.app (op V₀) t₀) s
    ((TopCat.Presheaf.stalkFunctor_map_germ_apply V₀ x hxV₀ f t₀).symm.trans hti)
  exact ⟨W, leOfHom hWV, hxW, i, (F.obj i).val.presheaf.map hWV₀.op t₀,
    (ConcreteCategory.congr_hom (f.naturality hWV₀.op) t₀).trans hs⟩

private lemma exists_common_upper_bound {J : Type*} [Finite J]
    (f : J → I) : ∃ k : I, ∀ j, f j ≤ k := by
  obtain ⟨k, hk⟩ := (Set.finite_range f).bddAbove
  exact ⟨k, fun j ↦ hk ⟨j, rfl⟩⟩

omit [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ U, HasWeakSheafify ((Opens.grothendieckTopology X).over U) AddCommGrpCat.{u}]
  [∀ U, ((Opens.grothendieckTopology X).over U).WEqualsLocallyBijective AddCommGrpCat.{u}] in
private lemma stalkFunctor_preserves_mono (x : X) {M N : SheafOfModules.{u} R}
    (f : M ⟶ N) [Mono f] :
    Mono ((AlgebraicGeometry.SheafOfModules.stalkFunctor R x).map f) := by
  have hm : Mono ((SheafOfModules.toSheaf R).map f) :=
    CategoryTheory.preserves_mono_of_preservesLimit (SheafOfModules.toSheaf R) f
  have hs : Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((SheafOfModules.toSheaf R).map f).hom) :=
    (TopCat.Presheaf.mono_iff_stalk_mono ((SheafOfModules.toSheaf R).map f)).mp hm x
  exact (ModuleCat.mono_iff_injective _).mpr fun _ _ h ↦
    (AddCommGrpCat.mono_iff_injective _).mp hs h

omit [∀ U, HasWeakSheafify ((Opens.grothendieckTopology X).over U) AddCommGrpCat.{u}]
  [∀ U, ((Opens.grothendieckTopology X).over U).WEqualsLocallyBijective AddCommGrpCat.{u}] in
private lemma colimit_ι_mono (F : I ⥤ SheafOfModules.{u} R)
    [∀ (i j : I) (f : i ⟶ j), Mono (F.map f)] (i : I) :
    Mono (colimit.ι F i) := by
  apply (SheafOfModules.toSheaf R).mono_of_mono_map
  apply (TopCat.Presheaf.mono_iff_stalk_mono _).mpr
  intro x
  let G := F ⋙ AlgebraicGeometry.SheafOfModules.stalkFunctor R x
  have _ : ∀ (j k : I) (f : j ⟶ k), Mono (G.map f) := fun _ _ f ↦
    stalkFunctor_preserves_mono R x (F.map f)
  have _ : PreservesColimits (AlgebraicGeometry.SheafOfModules.stalkFunctor R x) :=
    AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesColimits R x
  have hm : Mono ((AlgebraicGeometry.SheafOfModules.stalkFunctor R x).map (colimit.ι F i)) :=
    (isColimitOfPreserves (AlgebraicGeometry.SheafOfModules.stalkFunctor R x)
      (colimit.isColimit F)).mono_ι_app_of_isFiltered i
  exact (AddCommGrpCat.mono_iff_injective _).mpr ((ModuleCat.mono_iff_injective _).mp hm)

omit [∀ U, HasWeakSheafify ((Opens.grothendieckTopology X).over U) AddCommGrpCat.{u}]
  [∀ U, ((Opens.grothendieckTopology X).over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- A morphism of modules commutes with restriction. -/
private lemma app_res {M N : SheafOfModules.{u} R} (φ : M ⟶ N) {V W : Opens X} (g : W ⟶ V)
    (m : M.val.obj (op V)) : φ.val.app (op W) (res M g m) = res N g (φ.val.app (op V) m) :=
  PresheafOfModules.naturality_apply φ.val g.op m

omit [∀ U, HasWeakSheafify ((Opens.grothendieckTopology X).over U) AddCommGrpCat.{u}]
  [∀ U, ((Opens.grothendieckTopology X).over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [Nonempty I] [IsDirectedOrder I] in
/-- The morphisms to the colimit are compatible with the transition maps, on sections. -/
private lemma colimit_ι_app_map (F : I ⥤ SheafOfModules.{u} R) {i j : I} (f : i ⟶ j) (W : Opens X)
    (m : (F.obj i).val.obj (op W)) :
    (colimit.ι F j).val.app (op W) ((F.map f).val.app (op W) m) =
      (colimit.ι F i).val.app (op W) m :=
  congrArg (fun q : F.obj i ⟶ colimit F ↦ q.val.app (op W) m) (colimit.w F f)

omit [∀ U, HasWeakSheafify ((Opens.grothendieckTopology X).over U) AddCommGrpCat.{u}]
  [∀ U, ((Opens.grothendieckTopology X).over U).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- Finitely many sections of a directed colimit come from one member of the system near every
point. -/
private lemma exists_common_lift (F : I ⥤ SheafOfModules.{u} R) (x : X) {J : Type*} [Finite J]
    (U : Opens X) (hx : x ∈ U) (s : J → (colimit F).val.obj (op U)) :
    ∃ (W : Opens X) (g : W ⟶ U), x ∈ W ∧ ∃ (k : I) (t : J → (F.obj k).val.obj (op W)),
      ∀ j, (colimit.ι F k).val.app (op W) (t j) = res (colimit F) g (s j) := by
  choose V hVU hxV i t ht using fun j ↦ exists_local_lift_from_stage R F U x hx (s j)
  obtain ⟨W, hxW, hW⟩ := exists_nbhd_le x V hxV
  obtain ⟨k, hk⟩ := exists_common_upper_bound i
  refine ⟨W ⊓ U, homOfLE inf_le_right, ⟨hxW, hx⟩, k, fun j ↦ (F.map (homOfLE (hk j))).val.app _
    (res (F.obj (i j)) (homOfLE (inf_le_left.trans (hW j))) (t j)), fun j ↦ ?_⟩
  refine (colimit_ι_app_map R F _ _ _).trans ((app_res R (colimit.ι F (i j)) _ (t j)).trans ?_)
  exact (congrArg (res (colimit F) _) (ht j)).trans (res_res _ _ _ _)

/-- Let a directed colimit of modules on a quasi-compact space be of finite type.  Then it is a
quotient of a member of the system. -/
@[stacks 01BB "surjective stage"]
lemma exists_epi_to_colimit_of_isFiniteType [CompactSpace X]
    (F : I ⥤ SheafOfModules.{u} R)
    [SheafOfModules.IsFiniteType (colimit F)] :
    ∃ i : I, Epi (colimit.ι F i) := by
  let G x := (nonempty_localGenerators (colimit F) x).some
  choose W g hxW k t ht using fun x ↦
    exists_common_lift R F x (G x).nhd (G x).mem_nhd (G x).gens
  have hW : IsOpenCover W := .mk (eq_top_iff.2 fun x _ ↦ Opens.mem_iSup.2 ⟨x, hxW x⟩)
  obtain ⟨S, hS⟩ := hW.exists_finite_of_compactSpace
  obtain ⟨k₀, hk₀⟩ := exists_common_upper_bound fun a : S ↦ k a.1
  refine ⟨k₀, EpiMono.epi_of_isLocallySurjective _ ⟨fun {V} s ↦ ?_⟩⟩
  rw [Opens.mem_grothendieckTopology]
  intro y hy
  obtain ⟨a, hya⟩ := hS.exists_mem y
  obtain ⟨V', h, hyV', c, hc⟩ := (G a).generates (V := V ⊓ W a) (homOfLE inf_le_right ≫ g a)
    (res (colimit F) (homOfLE inf_le_left) s) y ⟨hy, hya⟩
  refine ⟨V', h ≫ homOfLE inf_le_left, ⟨∑ j, c j • res (F.obj k₀) (h ≫ homOfLE inf_le_right)
    ((F.map (homOfLE (hk₀ a))).val.app _ (t a j)), ?_⟩, hyV'⟩
  refine (map_sum ((colimit.ι F k₀).val.app (op V')).hom _ _).trans
    (Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) (hc.symm.trans (res_res _ _ _ s)))
  refine (map_smul ((colimit.ι F k₀).val.app (op V')).hom _ _).trans (congrArg (c j • ·) ?_)
  refine (app_res R (colimit.ι F k₀) _ _).trans ?_
  exact (congrArg (res (colimit F) _) ((colimit_ι_app_map R F _ _ _).trans (ht a j))).trans
    (res_res _ _ _ _)

/-- Let a directed colimit of modules on a quasi-compact space be of finite type, with injective
transition maps.  Then it is a member of the system. -/
@[stacks 01BB "injective transition maps"]
lemma exists_isIso_to_colimit_of_isFiniteType [CompactSpace X]
    (F : I ⥤ SheafOfModules.{u} R)
    [∀ (i j : I) (f : i ⟶ j), Mono (F.map f)]
    [SheafOfModules.IsFiniteType (colimit F)] :
    ∃ i : I, IsIso (colimit.ι F i) := by
  obtain ⟨i, hi⟩ := exists_epi_to_colimit_of_isFiniteType R F
  have := colimit_ι_mono R F i
  exact ⟨i, isIso_of_mono_of_epi _⟩

end DCAG.SheafOfModules

end
