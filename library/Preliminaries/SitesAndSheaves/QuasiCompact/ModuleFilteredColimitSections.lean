/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/QuasiCompact/ModuleFilteredColimitSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel
public import Preliminaries.ModulesOnSites.Sheaf.FreeSheafSections
public import Preliminaries.ModulesOnSites.Sites.QuasiCompact.ModuleSections

/-!
# Sections of a filtered colimit of sheaves of modules over a quasi-compact object

Let `R` be a sheaf of rings on a site and let `D : I ⥤ SheafOfModules R` be a filtered diagram
with colimit `c.pt`. A section of `c.pt` comes locally, over quasi-compact objects, from a section
of some `D.obj k`. The transition maps need not be monomorphisms.

## Main results

* `DCAG.Sites.exists_covering_stage_of_section`: this statement for one section.
* `DCAG.Sites.exists_covering_stage_of_finite_family`: the same for finitely many sections and one
  `k`.
* `DCAG.Sites.coversTop_bind`: coverings of the members of a family that covers the final object
  give a family that covers the final object.
* `DCAG.SheafOfModules.generatesLocally_restrict`: local generation by finitely many sections is
  stable under restriction.

## References

* [Stacks Project, Tag 0935](https://stacks.math.columbia.edu/tag/0935)
* [Stacks Project, Tag 0738](https://stacks.math.columbia.edu/tag/0738)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w t vI uI v u

namespace DCAG.Sites

/-- Equal morphisms of sheaves of modules have the same values on sections. -/
private lemma app_apply_congr {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{t}} {M N : SheafOfModules.{t} R} {f g : M ⟶ N} (h : f = g) {W : C}
    (x : ToType (M.val.obj (op W))) : f.val.app (op W) x = g.val.app (op W) x := by
  rw [h]

section CoversTop

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Let the family `X` cover the final object and let every `X i` be covered by the `Y i m`. Then
the family of all `Y i m` covers the final object. -/
lemma coversTop_bind {ι : Type*} {X : ι → C} (hX : J.CoversTop X) {κ : ι → Type*}
    {Y : ∀ i, κ i → C} (g : ∀ i (m : κ i), Y i m ⟶ X i)
    (hg : ∀ i, Sieve.ofArrows (Y i) (g i) ∈ J (X i)) :
    J.CoversTop (fun p : Σ i, κ i ↦ Y p.1 p.2) := by
  intro Z
  refine J.transitive (hX Z) _ fun W h hh ↦ ?_
  obtain ⟨i, ⟨a⟩⟩ := (Sieve.mem_ofObjects_iff X h).1 hh
  refine J.superset_covering ?_ (J.pullback_stable a (hg i))
  rintro W' b ⟨T, p, q, ⟨m⟩, hpq⟩
  exact (Sieve.mem_ofObjects_iff _ _).2 ⟨⟨i, m⟩, ⟨p⟩⟩

end CoversTop

section FilteredColimit

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}
  [HasSheafify J AddCommGrpCat.{t}] [J.WEqualsLocallyBijective AddCommGrpCat.{t}]
  {I : Type uI} [Category.{vI} I] [IsFiltered I]
  (D : I ⥤ SheafOfModules.{t} R) [HasColimitsOfShape (Discrete I) (SheafOfModules.{t} R)]
  (c : Cocone D)

/-- The morphism from the coproduct of the `D.obj i` to the point of a cocone. It is an
abbreviation, so that the lemmas on `Sigma.desc` apply. -/
private noncomputable abbrev stagesDesc : (∐ fun i ↦ D.obj i) ⟶ c.pt :=
  Sigma.desc (fun i ↦ c.ι.app i)

omit [HasSheafify J AddCommGrpCat.{t}] [J.WEqualsLocallyBijective AddCommGrpCat.{t}]
  [IsFiltered I] in
/-- The coproduct of the objects of a diagram maps onto its colimit. -/
private lemma epi_stagesDesc (hc : IsColimit c) : Epi (stagesDesc D c) where
  left_cancellation {Z} f g h := hc.hom_ext fun i ↦ by
    rw [show c.ι.app i = Sigma.ι (fun i ↦ D.obj i) i ≫ stagesDesc D c by simp,
      Category.assoc, Category.assoc, h]

omit [HasSheafify J AddCommGrpCat.{t}] [J.WEqualsLocallyBijective AddCommGrpCat.{t}]
  [IsFiltered I] in
/-- Over a quasi-compact object, the sections of the coproduct of the `D.obj i` are sums of images
of sections of the summands. -/
private lemma mem_closure_range_ι (W : C) (hW : J.IsQuasiCompactObject W)
    (y : ToType ((∐ fun i ↦ D.obj i).val.obj (op W))) :
    y ∈ AddSubgroup.closure
      (⋃ i : I, Set.range (fun x : ToType ((D.obj i).val.obj (op W)) ↦
        (Sigma.ι (fun i ↦ D.obj i) i).val.app (op W) x)) := by
  set G := SheafOfModules.toSheaf.{t} R ⋙ (sheafSections J AddCommGrpCat.{t}).obj (op W)
  have hpres : PreservesColimitsOfShape (Discrete I) G :=
    sheafOfModules_sections_preserves_coproducts J R W hW I
  have hcol : IsColimit (G.mapCocone (Cofan.mk (∐ fun i ↦ D.obj i)
      (Sigma.ι (fun i ↦ D.obj i)))) :=
    isColimitOfPreserves G (coproductIsCoproduct (fun i ↦ D.obj i))
  set H := AddSubgroup.closure
      (⋃ i : I, Set.range (fun x : ToType ((D.obj i).val.obj (op W)) ↦
        (Sigma.ι (fun i ↦ D.obj i) i).val.app (op W) x))
  have hmem (i : I) (x : ToType ((D.obj i).val.obj (op W))) :
      (Sigma.ι (fun i ↦ D.obj i) i).val.app (op W) x ∈ H :=
    AddSubgroup.subset_closure (Set.mem_iUnion.2 ⟨i, Set.mem_range_self x⟩)
  let Q : AddCommGrpCat.{t} :=
    AddCommGrpCat.of (ToType ((∐ fun i ↦ D.obj i).val.obj (op W)) ⧸ H)
  let q : G.obj (∐ fun i ↦ D.obj i) ⟶ Q := AddCommGrpCat.ofHom (QuotientAddGroup.mk' H)
  have hq : q = 0 := by
    refine hcol.hom_ext fun i ↦ ?_
    ext x
    exact (QuotientAddGroup.eq_zero_iff _).2 (hmem i.as x)
  exact (QuotientAddGroup.eq_zero_iff _).1 (ConcreteCategory.congr_hom hq y)

omit [HasSheafify J AddCommGrpCat.{t}] [J.WEqualsLocallyBijective AddCommGrpCat.{t}] in
/-- Over a quasi-compact object, the image in `c.pt` of a section of the coproduct is the image of a
section of one `D.obj k`. -/
private lemma exists_stage (W : C) (hW : J.IsQuasiCompactObject W)
    (y : ToType ((∐ fun i ↦ D.obj i).val.obj (op W))) :
    ∃ (k : I) (z : ToType ((D.obj k).val.obj (op W))),
      (c.ι.app k).val.app (op W) z = (stagesDesc D c).val.app (op W) y := by
  have hι (i : I) (x : ToType ((D.obj i).val.obj (op W))) :
      (stagesDesc D c).val.app (op W) ((Sigma.ι (fun i ↦ D.obj i) i).val.app (op W) x) =
        (c.ι.app i).val.app (op W) x := by
    have h : (Sigma.ι (fun i ↦ D.obj i) i ≫ stagesDesc D c) = c.ι.app i := by simp
    exact app_apply_congr h x
  have hw {i j : I} (f : i ⟶ j) (x : ToType ((D.obj i).val.obj (op W))) :
      (c.ι.app j).val.app (op W) ((D.map f).val.app (op W) x) =
        (c.ι.app i).val.app (op W) x :=
    app_apply_congr (c.w f) x
  induction (mem_closure_range_ι D W hW y) using AddSubgroup.closure_induction with
  | mem x hx =>
      obtain ⟨i, z, rfl⟩ := Set.mem_iUnion.1 hx
      exact ⟨i, z, (hι i z).symm⟩
  | zero =>
      have : Nonempty I := IsFiltered.nonempty
      exact ⟨Classical.arbitrary I, 0, by simp⟩
  | add a b _ _ ha hb =>
      obtain ⟨k₁, z₁, h₁⟩ := ha
      obtain ⟨k₂, z₂, h₂⟩ := hb
      refine ⟨IsFiltered.max k₁ k₂,
        (D.map (IsFiltered.leftToMax k₁ k₂)).val.app (op W) z₁ +
          (D.map (IsFiltered.rightToMax k₁ k₂)).val.app (op W) z₂, ?_⟩
      rw [map_add, map_add, hw, hw, h₁, h₂]
  | neg a _ ha =>
      obtain ⟨k, z, h⟩ := ha
      exact ⟨k, -z, by rw [map_neg, map_neg, h]⟩

/-- Let `x` be a section over `Z` of the colimit of a filtered diagram `D` of sheaves of modules.
There is a covering sieve of `Z` such that over every quasi-compact member of it the restriction of
`x` is the image of a section of one `D.obj k`. -/
theorem exists_covering_stage_of_section (hc : IsColimit c) {Z : C}
    (x : ToType (c.pt.val.obj (op Z))) :
    ∃ S : Sieve Z, S ∈ J Z ∧ ∀ (V : C) (g : V ⟶ Z), S g → J.IsQuasiCompactObject V →
      ∃ (k : I) (z : ToType ((D.obj k).val.obj (op V))),
        (c.ι.app k).val.app (op V) z = c.pt.val.map g.op x := by
  have := epi_stagesDesc D c hc
  have hls : Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf R.obj).map (stagesDesc D c).val) :=
    DCAG.SheafOfModules.EpiMono.isLocallySurjective_of_epi _
  refine ⟨Presheaf.imageSieve ((PresheafOfModules.toPresheaf R.obj).map (stagesDesc D c).val) x,
    hls.imageSieve_mem x, fun V g hg hV ↦ ?_⟩
  obtain ⟨y, hy⟩ := hg
  obtain ⟨k, z, hz⟩ := exists_stage D c V hV y
  exact ⟨k, z, hz.trans hy⟩

/-- For finitely many sections over `Z` of the colimit there is a covering sieve of `Z` such that
over every quasi-compact member of it their restrictions are images of sections of one `D.obj k`. -/
theorem exists_covering_stage_of_finite_family (hc : IsColimit c) {Z : C} {T : Type w}
    [Finite T] (x : T → ToType (c.pt.val.obj (op Z))) :
    ∃ S : Sieve Z, S ∈ J Z ∧ ∀ (V : C) (g : V ⟶ Z), S g → J.IsQuasiCompactObject V →
      ∃ (k : I) (z : T → ToType ((D.obj k).val.obj (op V))),
        ∀ t, (c.ι.app k).val.app (op V) (z t) = c.pt.val.map g.op (x t) := by
  classical
  choose S hS hlift using fun t ↦ exists_covering_stage_of_section D c hc (x t)
  refine ⟨⨅ t, S t, DCAG.SheafOfModules.FiniteTypeKernel.iInf_mem J _ hS,
    fun V g hg hV ↦ ?_⟩
  choose kk zz hzz using fun t ↦
    hlift t V g ((DCAG.SheafOfModules.FiniteTypeKernel.iInf_apply _ _).1 hg t) hV
  obtain ⟨k, hk⟩ := DCAG.Filtered.exists_hom_of_finite (I := I) kk
  refine ⟨k, fun t ↦ (D.map (hk t).some).val.app (op V) (zz t), fun t ↦ ?_⟩
  exact (app_apply_congr (c.w (hk t).some) (zz t)).trans (hzz t)

end FilteredColimit

end DCAG.Sites

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Cᵒᵖ ⥤ RingCat.{t}}

/-- If finitely many sections over `U` generate a presheaf of modules locally over `U`, then their
restrictions along `U' ⟶ U` generate it locally over `U'`. -/
lemma generatesLocally_restrict {M : PresheafOfModules.{t} R} {U U' : C} (h : U' ⟶ U)
    {T : Type*} [Fintype T] {s : T → ToType (M.obj (op U))} (hs : GeneratesLocally J M s) :
    GeneratesLocally J M (fun i ↦ M.restrictₛₗ h.op (s i)) := by
  intro V f x
  obtain ⟨S, hS, hcov⟩ := hs V (f ≫ h) x
  refine ⟨S, hS, fun W g hg ↦ ?_⟩
  obtain ⟨a, ha⟩ := hcov W g hg
  refine ⟨a, ?_⟩
  rw [← ha]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (a i • ·) ?_
  change M.map (g ≫ f).op (M.map h.op (s i)) = M.map (g ≫ f ≫ h).op (s i)
  rw [← M.map_comp_apply, ← op_comp]
  exact M.congr_map_apply (by rw [Category.assoc]) _

end DCAG.SheafOfModules
