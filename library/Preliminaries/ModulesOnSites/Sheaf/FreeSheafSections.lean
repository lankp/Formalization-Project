/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FreeSheafSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.Topology.Sheaves.Abelian
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeExtension
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover

/-!
# Sections of finite free sheaves of modules

## Main definitions

* `DCAG.SheafOfModules.GeneratesLocally`: a finite family of sections generates a presheaf of
  modules locally.
* `DCAG.SheafOfModules.IsFiniteTypeSections`: a presheaf of modules is generated locally by finitely
  many sections.

## Main results

* `DCAG.SheafOfModules.app_eq_sum_smul_freeCoord`: a morphism out of a finite free sheaf of modules
  in coordinates.
* `DCAG.SheafOfModules.isFiniteTypeSections_of_isFiniteType`: a sheaf of modules of finite type is
  generated locally by finitely many sections.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 01B4](https://stacks.math.columbia.edu/tag/01B4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite SheafOfModules

universe t v u m i

namespace DCAG.SheafOfModules

section Decomposition

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}
  [HasWeakSheafify J AddCommGrpCat.{t}] [J.WEqualsLocallyBijective AddCommGrpCat.{t}]

/-- The value over an object of the tautological section of a free sheaf of modules indexed by
`i` is the image of the unit section under the `i`-th summand inclusion. -/
lemma freeSection_eval {I : Type t} (i : I) (V : Cᵒᵖ) :
    (freeSection (R := R) i).eval V = (ιFree (R := R) i).val.app V (unitOne V) := by
  rw [show (freeSection (R := R) i).eval V
      = ((free (R := R) I).unitHomEquiv.symm (freeSection (R := R) i)).val.app V (unitOne V) from
        (unitHomEquiv_symm_app_unitOne _ V).symm,
    show (free (R := R) I).unitHomEquiv.symm (freeSection (R := R) i) = ιFree i from
      (unitHomEquiv_symm_freeHomEquiv_apply (𝟙 (free (R := R) I)) i).trans (Category.comp_id _)]

/-- The image of the unit section under the `i`-th summand inclusion followed by a morphism out
of the free sheaf of modules is the `i`-th member of the corresponding family of sections. -/
lemma app_unitOne_ιFree_comp {N : SheafOfModules.{t} R} {I : Type t} (p : free I ⟶ N)
    (i : I) (V : Cᵒᵖ) :
    (ιFree (R := R) i ≫ p).val.app V (unitOne V) = (N.freeHomEquiv p i).eval V := by
  rw [← unitHomEquiv_symm_freeHomEquiv_apply, unitHomEquiv_symm_app_unitOne]

/-- A morphism out of a finite free sheaf of modules sends a section to the combination of the
images of the basis sections with its coordinates as coefficients. -/
theorem app_eq_sum_smul_freeCoord {N : SheafOfModules.{t} R} {I : Type t} [Fintype I]
    [DecidableEq I] (p : free I ⟶ N) (V : Cᵒᵖ) (e : ToType ((free (R := R) I).val.obj V)) :
    p.val.app V e = ∑ i, freeCoord (S := R) V e i • (N.freeHomEquiv p i).eval V := by
  have h := app_freeMk p V (freeCoord (S := R) V e)
  rw [freeMk_freeCoord] at h
  exact h.trans (Finset.sum_congr rfl fun i _ => by rw [app_unitOne_ιFree_comp])

/-- Every section of the image of a morphism out of a finite free sheaf of modules is a linear
combination of the images of the tautological sections. -/
theorem exists_eq_sum_smul_freeHomEquiv {N : SheafOfModules.{t} R} {I : Type t} [Fintype I]
    (p : free I ⟶ N) (V : Cᵒᵖ) (e : ToType ((free (R := R) I).val.obj V)) :
    ∃ a : I → ToType (R.obj.obj V),
      ∑ i, a i • (N.freeHomEquiv p i).eval V = p.val.app V e := by
  classical
  exact ⟨freeCoord (S := R) V e, (app_eq_sum_smul_freeCoord p V e).symm⟩

end Decomposition

/-! ### Local generation by a finite family of sections -/

section Generates

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{t}}

/-- A finite family of sections of a presheaf of modules over `U` generates it if every section over
an object over `U` is locally a linear combination of the restrictions of the family. -/
def GeneratesLocally (J : GrothendieckTopology C) (M : PresheafOfModules.{m} R)
    {U : C} {I : Type*} [Fintype I] (s : I → M.obj (op U)) : Prop :=
  ∀ (V : C) (f : V ⟶ U) (t : M.obj (op V)),
    ∃ S : Sieve V, S ∈ J V ∧ ∀ (W : C) (g : W ⟶ V), S g →
      ∃ a : I → R.obj (op W),
        ∑ i, a i • M.restrictₛₗ (g ≫ f).op (s i) = M.restrictₛₗ g.op t

/-- Local generation is unchanged by reindexing the family along a bijection. -/
theorem generatesLocally_comp_equiv {J : GrothendieckTopology C} {M : PresheafOfModules.{m} R}
    {U : C} {I I' : Type*} [Fintype I] [Fintype I'] (e : I' ≃ I) (s : I → M.obj (op U))
    (hs : GeneratesLocally J M s) : GeneratesLocally J M (s ∘ e) := by
  intro V f t
  obtain ⟨S, hS, h⟩ := hs V f t
  refine ⟨S, hS, fun W g hg => ?_⟩
  obtain ⟨a, ha⟩ := h W g hg
  exact ⟨a ∘ e, ha ▸ (Fintype.sum_equiv e _ _ fun _ => rfl)⟩

/-- A presheaf of modules is of finite type if some family of objects covering the site carries a
finite generating family of sections. -/
class IsFiniteTypeSections (J : GrothendieckTopology C) (M : PresheafOfModules.{m} R) : Prop where
  /-- A covering family with finitely many local generators on each member. -/
  exists_generators : ∃ (I : Type u) (U : I → C), J.CoversTop U ∧
    ∀ i, ∃ (n : ℕ) (s : Fin n → M.obj (op (U i))), GeneratesLocally J M s

end Generates

/-! ### The presheaf of relations among a finite family of sections -/

section Relations

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{t}}

/-- The submodule of relations over `V` between a finite family of sections of `M` over `U`. -/
noncomputable abbrev relationsSubmodule (M : PresheafOfModules.{m} R) {U : C} {I : Type i}
    [Fintype I] (s : I → M.obj (op U)) (V : Over U) :
    Submodule (R.obj (op V.left)) (I → R.obj (op V.left)) :=
  LinearMap.ker (Fintype.linearCombination (R.obj (op V.left))
    (fun i => M.restrictₛₗ V.hom.op (s i)))

end Relations

/-! ### Mathlib's finite type implies local generation -/

section Bridge

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}
  [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{t}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{t}]

/-- An epimorphism out of a finite free sheaf of modules onto a restriction `M|_U` exhibits `M` as
locally generated over `U` by the images of the tautological sections. -/
theorem generatesLocally_of_epi {M : SheafOfModules.{t} R} (U : C) {I : Type t} [Fintype I]
    (p : free (R := R.over U) I ⟶ M.over U) [Epi p] :
    GeneratesLocally J M.val (fun i => evalOver ((M.over U).freeHomEquiv p i)) := by
  intro V f t
  obtain ⟨S', hS', hsec⟩ := EpiMono.exists_covering_of_epi p (V := Over.mk f) t
  refine ⟨Sieve.overEquiv (Over.mk f) S', (J.mem_over_iff _).mp hS', fun W g hg => ?_⟩
  obtain ⟨e, he⟩ := hsec (Over.homMk g : Over.mk (g ≫ f) ⟶ Over.mk f)
    ((Sieve.overEquiv_iff _ _).mp hg)
  obtain ⟨a, ha⟩ := exists_eq_sum_smul_freeHomEquiv p (op (Over.mk (g ≫ f))) e
  have h1 : ∀ i, ((M.over U).freeHomEquiv p i).eval (op (Over.mk (g ≫ f)))
      = (M.over U).val.map (Over.homMk (g ≫ f) (Category.comp_id _) :
            Over.mk (g ≫ f) ⟶ Over.mk (𝟙 U)).op
          (evalOver ((M.over U).freeHomEquiv p i)) := fun i =>
    (PresheafOfModules.sections_property ((M.over U).freeHomEquiv p i)
      (Over.homMk (g ≫ f) (Category.comp_id _) :
        Over.mk (g ≫ f) ⟶ Over.mk (𝟙 U)).op).symm
  exact ⟨fun i => a i,
    ((Finset.sum_congr rfl fun i _ => congrArg (a i • ·) (h1 i)).symm.trans ha).trans he⟩

/-- A finite generating family in the sheafification-free sense induces an epimorphism from the
finite free sheaf of modules on the slice site. -/
theorem epi_freeHomEquiv_symm_mkOver {M : SheafOfModules.{t} R} {U : C} {I : Type t} [Fintype I]
    (s : I → M.val.obj (op U)) (hs : GeneratesLocally J M.val s) :
    Epi ((M.over U).freeHomEquiv.symm (fun i => mkOver (M := M) (V := U) (s i))) := by
  classical
  set p := (M.over U).freeHomEquiv.symm (fun i => mkOver (M := M) (V := U) (s i)) with hp
  have hgen : ∀ (i : I) (Z : Over U),
      (ιFree (R := R.over U) i ≫ p).val.app (op Z) (unitOne (op Z))
        = (mkOver (M := M) (V := U) (s i)).eval (op Z) := fun i Z => by
    rw [app_unitOne_ιFree_comp, hp, Equiv.apply_symm_apply]
  refine EpiMono.epi_of_isLocallySurjective p ⟨fun {Z} tz => ?_⟩
  obtain ⟨T, hT, ht⟩ := hs Z.left Z.hom tz
  refine (J.over U).superset_covering ?_ (J.overEquiv_symm_mem_over Z T hT)
  intro W f hf
  obtain ⟨a, ha⟩ := ht W.left f.left hf
  have hw : ∀ i, M.val.restrictₛₗ (f.left ≫ Z.hom).op (s i) = M.val.map W.hom.op (s i) :=
    fun i => M.val.congr_map_apply (congrArg Quiver.Hom.op (Over.w f)) _
  exact ⟨freeMk (S := R.over U) (op W) a, (app_freeMk p (op W) a).trans
    ((Finset.sum_congr rfl fun i _ => congrArg _ ((hgen i W).trans (hw i).symm)).trans ha)⟩

/-- A sheaf of modules of finite type is generated locally by finitely many sections. -/
theorem isFiniteTypeSections_of_isFiniteType (M : SheafOfModules.{t} R) [M.IsFiniteType] :
    IsFiniteTypeSections J M.val := by
  classical
  obtain ⟨σ, hσ⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  refine ⟨σ.I, σ.X, σ.coversTop, fun i => ?_⟩
  have := (hσ.isFiniteType i).finite
  cases nonempty_fintype (σ.generators i).I
  exact ⟨Fintype.card (σ.generators i).I, _,
    generatesLocally_comp_equiv (Fintype.equivFin _).symm _
      (generatesLocally_of_epi (σ.X i) (σ.generators i).π)⟩

end Bridge

end DCAG.SheafOfModules

end
