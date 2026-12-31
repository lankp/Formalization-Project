/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackPresentationEncode.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SliceScalarRestriction
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackPresentationData
public import Preliminaries.SitesAndSheaves.Topos.JointlyLocallyInhabited

/-!
# Finite presentations as data of sections

Let `F` be a sheaf of modules of finite presentation on a ringed site.

## Main results

* `DCAG.Sheaves.LocalGeneration.jointlyLocallyInhabited_presDataSheaf`: every object is covered by
  objects over which `n` sections and `m` relations present `F`, for some `n` and `m`.
* `DCAG.Sheaves.LocalGeneration.exists_isPresentationData_of_presentation`: a finite presentation
  gives such data.

## References

* [Stacks Project, Tag 03DO](https://stacks.math.columbia.edu/tag/03DO)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 01BD](https://stacks.math.columbia.edu/tag/01BD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite SheafOfModules
open DCAG.SheafOfModules

universe v u w

namespace DCAG.Sheaves.LocalGeneration

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

section Presentation

variable (M : SheafOfModules.{w} R) (W : C) [HasSheafify (J.over W) AddCommGrpCat.{w}]
  [(J.over W).WEqualsLocallyBijective AddCommGrpCat.{w}] (p : (M.over W).Presentation)

/-- The generating sections of a presentation of the restriction of `M` to the slice over `W`, as
sections of `M` over `W`. -/
private noncomputable def generatorSections (k : p.generators.I) : ToType (M.val.obj (op W)) :=
  (p.generators.s k).eval (op (Over.mk (𝟙 W)))

/-- The morphism from the free sheaf to the restriction of `M`, given by the generating sections. -/
private lemma generators_π_eq : p.generators.π = freeToOver M (generatorSections M W p) :=
  freeHomEquiv_symm_eq_freeToOver M p.generators.s

variable [DecidableEq p.generators.I]

/-- The coefficient of the generator `k` in the relation `l` of a presentation. -/
private noncomputable def relationCoeff (l : p.relations.I) (k : p.generators.I) :
    ToType (R.obj.obj (op W)) :=
  coordsOver (Over.mk (𝟙 W)) ((kernel.ι p.generators.π).val.app (op (Over.mk (𝟙 W)))
    ((p.relations.s l).val (op (Over.mk (𝟙 W))))) k

/-- The coordinates over `X` of the relation `l` of a presentation are the restrictions of its
coefficients. -/
private lemma coordsOver_relation (l : p.relations.I) (X : Over W) (k : p.generators.I) :
    coordsOver X ((kernel.ι p.generators.π).val.app (op X) ((p.relations.s l).val (op X))) k =
      resR R X.hom (relationCoeff M W p l k) := by
  rw [← (p.relations.s l).property (Over.homMk X.hom (by simp) : X ⟶ Over.mk (𝟙 W)).op]
  exact coordsOver_app_map _ _ _ k

variable [Fintype p.generators.I]

omit [DecidableEq p.generators.I] in
/-- The value of the morphism from the free sheaf on the section with coordinates `a`. -/
private lemma generators_π_app_ofCoordsOver (X : Over W)
    (a : p.generators.I → ToType (R.obj.obj (op X.left))) :
    p.generators.π.val.app (op X) (ofCoordsOver X a) =
      ∑ k, a k • res M X.hom (generatorSections M W p k) := by
  rw [generators_π_eq]
  exact freeToOver_app_ofCoordsOver M _ X a

/-- The generating sections of a presentation satisfy its relations. -/
private lemma sum_relationCoeff_smul (l : p.relations.I) :
    ∑ k, relationCoeff M W p l k • generatorSections M W p k = 0 := by
  have h : p.generators.π.val.app (op (Over.mk (𝟙 W)))
      ((kernel.ι p.generators.π).val.app (op (Over.mk (𝟙 W)))
        ((p.relations.s l).val (op (Over.mk (𝟙 W))))) = 0 :=
    (congrArg (fun φ : kernel p.generators.π ⟶ M.over W => φ.val.app (op (Over.mk (𝟙 W)))
      ((p.relations.s l).val (op (Over.mk (𝟙 W))))) (kernel.condition _)).trans (zero_app_apply _ _)
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
    ((generators_π_app_ofCoordsOver M W p (Over.mk (𝟙 W)) (relationCoeff M W p l)).symm.trans
      ((congrArg _ (ofCoordsOver_coordsOver (Over.mk (𝟙 W)) _)).trans h))
  exact congrArg (relationCoeff M W p l k • ·) (res_id M (generatorSections M W p k)).symm

/-- A relation between the generating sections of a presentation is locally a combination of the
relations of the presentation. -/
private lemma exists_combination_relationCoeff {m : ℕ}
    (er : p.relations.I ≃ Fin m) {V : C} (f : V ⟶ W)
    (a : p.generators.I → ToType (R.obj.obj (op V)))
    (ha : ∑ k, a k • res M f (generatorSections M W p k) = 0) :
    ∃ S ∈ J V, ∀ ⦃V' : C⦄ (g : V' ⟶ V), S g → ∃ b : Fin m → ToType (R.obj.obj (op V')),
      ∀ k, ∑ j, b j * R.obj.map g.op (R.obj.map f.op (relationCoeff M W p (er.symm j) k)) =
        R.obj.map g.op (a k) := by
  obtain ⟨x, hx⟩ := exists_kernel_section p.generators.π (op (Over.mk f))
    (ofCoordsOver (Over.mk f) a) ((generators_π_app_ofCoordsOver M W p (Over.mk f) a).trans ha)
  have hspan := generatingSections_locally_span (kernel p.generators.π) p.relations m er
    (Over.mk f) x
  rw [GrothendieckTopology.mem_over_iff] at hspan
  refine ⟨_, hspan, fun V' g hg => ?_⟩
  rw [Sieve.overEquiv_iff] at hg
  obtain ⟨b, hb⟩ := hg
  refine ⟨b, fun k => ?_⟩
  have h := congrArg (fun y => coordsOver (Over.mk (g ≫ f))
    ((kernel.ι p.generators.π).val.app (op (Over.mk (g ≫ f))) y) k) hb
  refine Eq.trans ?_ (h.trans
    ((coordsOver_app_map _ (Over.homMk g : Over.mk (g ≫ f) ⟶ Over.mk f) x k).trans
    (congrArg (R.obj.map g.op) ?_)))
  · refine Eq.trans (Finset.sum_congr rfl fun j _ => congrArg (b j * ·) ?_)
      (coordsOver_app_sum_smul _ (Over.mk (g ≫ f)) Finset.univ b _ k).symm
    exact ((coordsOver_app_map _ (Over.homMk g : Over.mk (g ≫ f) ⟶ Over.mk f) _ k).trans
      (congrArg (R.obj.map g.op) (coordsOver_relation M W p (er.symm j) (Over.mk f) k))).symm
  · exact (congrArg (fun z => coordsOver (Over.mk f) z k) hx).trans
      (congrFun (coordsOver_ofCoordsOver (Over.mk f) a) k)

end Presentation

/-- A finite presentation of `F.over W` is presentation data for `F` over `W` on sections. -/
theorem exists_isPresentationData_of_presentation (M : SheafOfModules.{w} R) (W : C)
    [HasWeakSheafify (J.over W) AddCommGrpCat.{w}]
    [(J.over W).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (p : (M.over W).Presentation) [p.IsFinite] :
    ∃ (n m : ℕ) (s : Fin n → M.val.obj (op W)) (t : Fin m → Fin n → R.obj.obj (op W)),
      IsPresentationData M s t := by
  classical
  let _ : HasSheafify (J.over W) AddCommGrpCat.{w} :=
    AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  let _ : Fintype p.generators.I := Fintype.ofFinite _
  let _ : Fintype p.relations.I := Fintype.ofFinite _
  let eg := Fintype.equivFin p.generators.I
  let er := Fintype.equivFin p.relations.I
  refine ⟨_, _, fun i => generatorSections M W p (eg.symm i),
    fun j i => relationCoeff M W p (er.symm j) (eg.symm i), fun j => ?_,
    locallySpans_of_generatingSections_over M p.generators _ eg, fun V f a ha => ?_⟩
  · exact (Fintype.sum_equiv eg.symm _ _ fun i => rfl).trans
      (sum_relationCoeff_smul M W p (er.symm j))
  · obtain ⟨S, hS, hb⟩ := exists_combination_relationCoeff M W p er f (fun k => a (eg k))
      ((Fintype.sum_equiv eg _ _ fun k => congrArg (fun j ↦ a (eg k) •
        res M f (generatorSections M W p j)) (eg.symm_apply_apply k).symm).trans ha)
    refine J.superset_covering (fun V' g hg => ?_) hS
    obtain ⟨b, hb⟩ := hb g hg
    exact ⟨b, fun i => (hb (eg.symm i)).trans
      (congrArg (fun i => R.obj.map g.op (a i)) (eg.apply_symm_apply i))⟩

variable [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Every object is covered by objects over which `n` sections and `m` relations present a given
sheaf of modules of finite presentation, for some `n` and `m`. -/
theorem jointlyLocallyInhabited_presDataSheaf (M : SheafOfModules.{w} R)
    [M.IsFinitePresentation] :
    DCAG.Topos.JointlyLocallyInhabited J (fun q : ℕ × ℕ => presDataSheaf M q.1 q.2) := by
  obtain ⟨q, hq⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData M
  intro U
  refine J.superset_covering ?_ (q.coversTop U)
  rintro V g ⟨i, ⟨h⟩⟩
  let _ := hq.isFinite_presentation i
  obtain ⟨n, m, s, t, hd⟩ :=
    exists_isPresentationData_of_presentation M (q.X i) (q.presentation i)
  exact ⟨(n, m), ⟨(presDataSheaf M n m).obj.map h.op (presDataMk M hd)⟩⟩

end DCAG.Sheaves.LocalGeneration

end
