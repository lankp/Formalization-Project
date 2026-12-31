/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FinitePresentationSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel
public import Preliminaries.ModulesOnSites.Sheaf.RelationsKernel
public import Preliminaries.ModulesOnSites.Sheaf.SliceScalarRestriction
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackPresentationData

/-!
# Finite presentations from sections and relations

## Main results

* `DCAG.SheafOfModules.exists_isFinite_presentation_over_of_relations`: a sheaf of modules has a
  finite presentation over `V` if finitely many sections over `V` generate it locally and finitely
  many relations generate the relations between these locally.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DO](https://stacks.math.columbia.edu/tag/03DO)
* [Stacks Project, Tag 01BN](https://stacks.math.columbia.edu/tag/01BN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite SheafOfModules
open DCAG.Sheaves.LocalGeneration

universe u v u'

namespace DCAG.SheafOfModules

/-! ### Local generation -/

section Bridge

variable {C : Type u'} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {N : SheafOfModules.{u} R} {V : C}

/-- A family of sections which `DCAG.Sheaves.LocalGeneration.LocallySpans` generates locally in
the sense of `DCAG.SheafOfModules.GeneratesLocally`. -/
theorem generatesLocally_of_locallySpans {n : ℕ} (s : Fin n → ToType (N.val.obj (op V)))
    (hs : LocallySpans N s) : GeneratesLocally J N.val s := by
  intro W f x
  refine ⟨spanSieve N (fun i => restr N f.op (s i)) x, hs W f x, fun Z g hg => ?_⟩
  obtain ⟨a, ha⟩ := hg
  refine ⟨a, Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ha⟩
  exact congrArg (a i • ·)
    ((congrArg (fun h => restr N h (s i)) (op_comp (f := g) (g := f))).trans
      (restr_restr N f.op g.op (s i)).symm)

end Bridge

/-! ### Global sections from a section over the terminal object of a slice site -/

section Terminal

variable {C : Type u'} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}

/-- A section over the terminal object `Over.mk (𝟙 V)` of the slice site at `V`, read as a global
section of a sheaf of modules on that site. -/
noncomputable def overTerminalSection {V : C} {K : SheafOfModules.{u} (R.over V)}
    (x : ToType (K.val.obj (op (Over.mk (𝟙 V))))) : K.sections :=
  (FiniteTypeKernel.sectionsEquivOfTerminal K Over.mkIdTerminal).symm x

/-- The value of `overTerminalSection x` over `W` is the restriction of `x` along the morphism
`Over.homMk W.hom` from `W` to the terminal object. -/
@[simp]
lemma overTerminalSection_val {V : C} {K : SheafOfModules.{u} (R.over V)}
    (x : ToType (K.val.obj (op (Over.mk (𝟙 V))))) (W : Over V) :
    (overTerminalSection x).val (op W)
      = K.val.map (Over.homMk W.hom (Category.comp_id _) : W ⟶ Over.mk (𝟙 V)).op x :=
  congrArg (fun g : W ⟶ Over.mk (𝟙 V) => K.val.map g.op x)
    (Over.mkIdTerminal.hom_ext _ _)

end Terminal

/-! ### Decoding section-level presentation data -/

section Decode

variable {C : Type u'} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The generating sections of `N.over V` of a finite family of sections over `V` that generates `N`
locally. -/
noncomputable def generatorsOfGeneratesLocally (N : SheafOfModules.{u} R) {V : C} {n : ℕ}
    (s : Fin n → ToType (N.val.obj (op V))) (hs : GeneratesLocally J N.val s) :
    (N.over V).GeneratingSections where
  I := ULift.{u} (Fin n)
  s i := mkOver (s i.down)
  epi := epi_freeHomEquiv_symm_mkOver _ (generatesLocally_comp_equiv Equiv.ulift s hs)

/-- The morphism out of the free sheaf given by `generatorsOfGeneratesLocally N s hs` is
`DCAG.SheafOfModules.freeToOver` of the family `s`. -/
@[simp]
lemma generatorsOfGeneratesLocally_π (N : SheafOfModules.{u} R) {V : C} {n : ℕ}
    (s : Fin n → ToType (N.val.obj (op V))) (hs : GeneratesLocally J N.val s) :
    (generatorsOfGeneratesLocally N s hs).π
      = freeToOver N (fun i : ULift.{u} (Fin n) => s i.down) := rfl

/-- Let `t j` be relations between the sections `s` that locally generate all of them, and let `w j`
be the sections of the kernel `K` of the morphism from the free sheaf given by `s` with coordinates
`t j`. Then the `w j` generate `K` locally. -/
private theorem spanSieve_overTerminalSection_mem (N : SheafOfModules.{u} R) {V : C} {m : ℕ}
    {I : Type u} [DecidableEq I] [Fintype I] (s : I → ToType (N.val.obj (op V)))
    (t : Fin m → I → ToType (R.obj.obj (op V)))
    (hall : ∀ (W : Over V) (a : I → ToType (R.obj.obj (op W.left))),
      a ∈ relationsSubmodule N.val s W →
      ∃ S : Sieve W.left, S ∈ J W.left ∧ ∀ (Z : C) (h : Z ⟶ W.left), S h →
        ∃ c : Fin m → ToType (R.obj.obj (op Z)),
          ∀ i, resR R h (a i) = ∑ j, c j * resR R (h ≫ W.hom) (t j i))
    (w : Fin m → ToType ((kernel (freeToOver N s)).val.obj (op (Over.mk (𝟙 V)))))
    (hw : ∀ j, coordsOver (Over.mk (𝟙 V))
      ((kernel.ι (freeToOver N s)).val.app (op (Over.mk (𝟙 V))) (w j)) = t j)
    (W : Over V) (x : ToType ((kernel (freeToOver N s)).val.obj (op W))) :
    spanSieve (kernel (freeToOver N s)) (fun j => (overTerminalSection (w j)).val (op W)) x ∈
      (J.over V) W := by
  obtain ⟨S, hS, hc⟩ := hall W _ (coordsOver_kernel_mem_relationsSubmodule N s W x)
  refine (J.over V).superset_covering ?_ (J.overEquiv_symm_mem_over W S hS)
  intro W' f hf
  obtain ⟨c, hcc⟩ := hc W'.left f.left hf
  refine ⟨fun j => c j, injective_app_kernel_ι (freeToOver N s) (op W') ?_⟩
  refine (coordsOver_bijective W').injective (funext fun i => ?_)
  have hcoord (j : Fin m) : coordsOver W' ((kernel.ι (freeToOver N s)).val.app (op W')
      (restr (kernel (freeToOver N s)) f.op ((overTerminalSection (w j)).val (op W)))) i =
        resR R (f.left ≫ W.hom) (t j i) := by
    refine (coordsOver_app_map _ f _ i).trans ?_
    rw [overTerminalSection_val, coordsOver_app_map, hw]
    exact resR_resR R W.hom f.left (t j i)
  refine (coordsOver_app_sum_smul _ W' Finset.univ c _ i).trans ?_
  refine Eq.trans ?_ (coordsOver_app_map _ f x i).symm
  exact (Finset.sum_congr rfl fun j _ => congrArg (c j * ·) (hcoord j)).trans (hcc i).symm

/-- Section-level finite presentation data over `V` yields a finite presentation of `N.over V`. -/
theorem exists_isFinite_presentation_over_of_relations (N : SheafOfModules.{u} R) {V : C}
    {n m : ℕ} (s : Fin n → ToType (N.val.obj (op V)))
    (t : Fin m → Fin n → ToType (R.obj.obj (op V)))
    (hrel : ∀ j, ∑ i, t j i • s i = 0)
    (hgen : GeneratesLocally J N.val s)
    (hall : ∀ (W : C) (g : W ⟶ V) (a : Fin n → ToType (R.obj.obj (op W))),
      ∑ i, a i • res N g (s i) = 0 →
      ∃ S : Sieve W, S ∈ J W ∧ ∀ (Z : C) (h : Z ⟶ W), S h →
        ∃ c : Fin m → ToType (R.obj.obj (op Z)),
          ∀ i, resR R h (a i) = ∑ j, c j * resR R (h ≫ g) (t j i)) :
    ∃ P : (N.over V).Presentation, P.IsFinite := by
  set s' : ULift.{u} (Fin n) → ToType (N.val.obj (op V)) := fun i => s i.down with hs'
  set gen := generatorsOfGeneratesLocally N s hgen with hgen'
  have hmemRel (W : Over V) (a : ULift.{u} (Fin n) → ToType (R.obj.obj (op W.left))) :
      a ∈ relationsSubmodule N.val s' W ↔ ∑ i : Fin n, a (ULift.up i) • res N W.hom (s i) = 0 := by
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
    exact Iff.of_eq (congrArg (· = 0) (Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl))
  have hrow (j : Fin m) : (fun i => t j i.down) ∈ relationsSubmodule N.val s' (Over.mk (𝟙 V)) :=
    (hmemRel _ _).2 (by simpa [res_id] using hrel j)
  choose w hw using fun j => exists_kernel_section_coordsOver_eq N s' (Over.mk (𝟙 V)) _ (hrow j)
  obtain ⟨rel, hrelEquiv⟩ := exists_generatingSections_of_locally_spanning_sections
    (kernel (freeToOver N s')) m (fun j => overTerminalSection (w j))
    (spanSieve_overTerminalSection_mem N s' (fun j i => t j i.down) (fun W a ha => by
      obtain ⟨S, hS, hc⟩ := hall W.left W.hom _ ((hmemRel W a).1 ha)
      refine ⟨S, hS, fun Z h hh => ?_⟩
      obtain ⟨c, hcc⟩ := hc Z h hh
      exact ⟨c, fun i => hcc i.down⟩) w hw)
  exact ⟨⟨gen, rel⟩,
    { isFiniteType_generators := ⟨inferInstanceAs (Finite (ULift.{u} (Fin n)))⟩
      isFiniteType_relations := ⟨Finite.of_equiv (Fin m) hrelEquiv.some.symm⟩ }⟩

/-- Section-level finite presentation data over `V`, with local generation in the
`DCAG.Sheaves.LocalGeneration.LocallySpans` form, yields a finite presentation of
`N.over V`. -/
theorem exists_isFinite_presentation_over_of_locallySpans (N : SheafOfModules.{u} R) {V : C}
    {n m : ℕ} (s : Fin n → ToType (N.val.obj (op V)))
    (t : Fin m → Fin n → ToType (R.obj.obj (op V)))
    (hrel : ∀ j, combinationValue N (t j) s = 0)
    (hgen : LocallySpans N s)
    (hall : ∀ (W : C) (g : W ⟶ V) (a : Fin n → ToType (R.obj.obj (op W))),
      combinationValue N a (fun i => restr N g.op (s i)) = 0 →
      ∃ S : Sieve W, S ∈ J W ∧ ∀ (Z : C) (h : Z ⟶ W), S h →
        ∃ c : Fin m → ToType (R.obj.obj (op Z)),
          ∀ i, resR R h (a i) = ∑ j, c j * resR R (h ≫ g) (t j i)) :
    ∃ P : (N.over V).Presentation, P.IsFinite :=
  exists_isFinite_presentation_over_of_relations N s t hrel
    (generatesLocally_of_locallySpans s hgen) hall

/-- Section-level presentation data satisfying
`DCAG.Sheaves.LocalGeneration.IsPresentationData` over `V` yields a finite presentation of
`N.over V`. -/
theorem exists_isFinite_presentation_over_of_isPresentationData (N : SheafOfModules.{u} R)
    {V : C} {n m : ℕ} (s : Fin n → ToType (N.val.obj (op V)))
    (t : Fin m → Fin n → ToType (R.obj.obj (op V))) (h : IsPresentationData N s t) :
    ∃ P : (N.over V).Presentation, P.IsFinite := by
  refine exists_isFinite_presentation_over_of_locallySpans N s t h.1 h.2.1 fun W g a ha => ?_
  refine ⟨relationSpanSieve R (fun j i => R.obj.map g.op (t j i)) a, h.2.2 W g a ha,
    fun Z k hk => ?_⟩
  obtain ⟨c, hc⟩ := hk
  exact ⟨c, fun i => (hc i).symm.trans
    (Finset.sum_congr rfl fun j _ => congrArg (c j * ·) (resR_resR R g k (t j i)))⟩

end Decode

end DCAG.SheafOfModules

end
