/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DevissageNoetherian/Support.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.Devissage
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType

/-!
# The support of a sheaf of modules of finite type

The support of a sheaf of modules of finite type over a sheaf of commutative rings is closed, and a
module on a scheme with empty support is zero.

## Main results

* `DCAG.AlgebraicGeometry.DevissageNoetherian.isClosed_supp`: the support is closed.
* `DCAG.AlgebraicGeometry.DevissageNoetherian.isZero_of_supp_eq_empty`: a module with empty support
  is zero.

## References

* [Stacks Project, Tag 056J](https://stacks.math.columbia.edu/tag/056J)
* [Stacks Project, Tag 01YF](https://stacks.math.columbia.edu/tag/01YF)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace DCAG.AlgebraicGeometry.DevissageNoetherian

/-! ### The germs of generating sections span the stalk -/

/-- A point at which every generating section has vanishing germ is outside the support. -/
lemma notMem_supp_of_germ_eq_zero {X : TopCat.{u}} (R : TopCat.Sheaf CommRingCat.{u} X)
    (F : SheafOfModules.{u}
      ((sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj R))
    (y : X) (V : Opens X) (hyV : y ∈ V) (gs : (F.over V).GeneratingSections)
    [Finite gs.I]
    (h : ∀ j : gs.I, TopCat.Presheaf.germ F.val.presheaf V y hyV
      ((gs.s j).val (op (Over.mk (𝟙 V)))) = 0) :
    y ∉ SheafOfModules.supp F := by
  let : Module ↑(TopCat.Presheaf.stalk R.obj y)
      ↑(TopCat.Presheaf.stalk F.val.presheaf y) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier F.val y
  have htop := SheafOfModules.span_germ_generators_eq_top R F y V hyV gs
  have hbot : Submodule.span ↑(TopCat.Presheaf.stalk R.obj y)
      (Set.range (fun j : gs.I => TopCat.Presheaf.germ F.val.presheaf V y hyV
        ((gs.s j).val (op (Over.mk (𝟙 V)))))) = ⊥ :=
    Submodule.span_eq_bot.mpr (by rintro z ⟨j, rfl⟩; exact h j)
  rintro ⟨a, ha⟩
  exact ha (Submodule.mem_bot _ |>.mp (hbot ▸ htop ▸ Submodule.mem_top (x := a)))

/-- Sections with the same germ at `x` agree on a smaller neighbourhood of `x`. -/
private theorem exists_map_eq_of_germ_eq {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    {V : Opens X} {x : X} (hxV : x ∈ V) (s t : F.obj (op V))
    (h : F.germ V x hxV s = F.germ V x hxV t) :
    ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧ F.map (homOfLE hWV).op s = F.map (homOfLE hWV).op t := by
  obtain ⟨W, hxW, iU, iV, he⟩ := F.germ_eq x hxV hxV s t h
  exact ⟨W, leOfHom iU, hxW, by
    rw [Subsingleton.elim (homOfLE (leOfHom iU)) iU, he, Subsingleton.elim iV iU]⟩

/-- A finite family of sections with vanishing germs at `x` has vanishing germs at every point of a
neighbourhood of `x`. -/
lemma exists_isOpen_forall_map_eq_zero {X : TopCat.{u}}
    (F : TopCat.Presheaf AddCommGrpCat.{u} X) {ι : Type u} [Finite ι]
    (V : Opens X) {x : X} (hxV : x ∈ V) (t : ι → F.obj (op V))
    (h : ∀ j, F.germ V x hxV (t j) = 0) :
    ∃ T : Set X, IsOpen T ∧ x ∈ T ∧ T ⊆ (V : Set X) ∧
      ∀ (j : ι) (y : X) (hyV : y ∈ V), y ∈ T → F.germ V y hyV (t j) = 0 := by
  have key : ∀ j : ι, ∃ W : Opens X, x ∈ W ∧ ∃ hWV : W ≤ V,
      F.map (homOfLE hWV).op (t j) = 0 := by
    intro j
    obtain ⟨W, hWV, hxW, he⟩ := exists_map_eq_of_germ_eq F hxV (t j) 0 (by rw [h j, map_zero])
    exact ⟨W, hxW, hWV, by rw [he, map_zero]⟩
  choose W hxW hWV hWz using key
  refine ⟨(V : Set X) ∩ ⋂ j, (W j : Set X),
    V.2.inter (isOpen_iInter_of_finite fun j => (W j).2),
    ⟨hxV, Set.mem_iInter.mpr hxW⟩, Set.inter_subset_left, fun j y hyV hy => ?_⟩
  have hyW : y ∈ W j := Set.mem_iInter.mp hy.2 j
  rw [← TopCat.Presheaf.germ_res_apply F (homOfLE (hWV j)) y hyW (t j), hWz j]
  exact map_zero _

/-- **Stacks 056J.** The support of a sheaf of modules of finite type is closed. -/
theorem isClosed_supp {X : TopCat.{u}} (R : TopCat.Sheaf CommRingCat.{u} X)
    (F : SheafOfModules.{u}
      ((sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj R)) [F.IsFiniteType] :
    IsClosed (SheafOfModules.supp F) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨σ, hσ⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData F
  obtain ⟨U₀, -, ⟨i, ⟨g₀⟩⟩, hxU₀⟩ := σ.coversTop ⊤ x (by trivial)
  have hxV : x ∈ σ.X i := (leOfHom g₀) hxU₀
  have hfin : Finite (σ.generators i).I := (hσ.isFiniteType i).finite
  have hsub : Subsingleton ↑(TopCat.Presheaf.stalk F.val.presheaf x) :=
    not_nontrivial_iff_subsingleton.mp fun hnt =>
      hx ((SheafOfModules.mem_supp_iff_nontrivial_stalk F x).mpr hnt)
  obtain ⟨T, hTopen, hxT, hTV, hTz⟩ := exists_isOpen_forall_map_eq_zero F.val.presheaf (σ.X i) hxV
    (fun j : (σ.generators i).I => ((σ.generators i).s j).val (op (Over.mk (𝟙 (σ.X i)))))
    (fun _ => Subsingleton.elim _ _)
  exact ⟨T, fun y hy => notMem_supp_of_germ_eq_zero R F y (σ.X i) (hTV hy) (σ.generators i)
    (fun j => hTz j y (hTV hy) hy), hTopen, hxT⟩

/-! ### Empty support means zero -/

/-- A sheaf of modules on a scheme with empty support is zero. -/
theorem isZero_of_supp_eq_empty {X : Scheme.{u}} (F : X.Modules)
    (h : SheafOfModules.supp F = ∅) : IsZero F := by
  have hst : ∀ x : X, Subsingleton ↑(TopCat.Presheaf.stalk F.presheaf x) := fun x =>
    not_nontrivial_iff_subsingleton.mp fun hnt => by
      simpa [h] using (SheafOfModules.mem_supp_iff_nontrivial_stalk F x).mpr hnt
  have hsec : ∀ U : X.Opens, Subsingleton ↑(Γ(F, U)) := by
    intro U
    refine ⟨fun s t => ?_⟩
    refine TopCat.Presheaf.IsSheaf.section_ext (Scheme.Modules.isSheaf F) (U := op U)
      fun x hx => ?_
    have := hst x
    exact exists_map_eq_of_germ_eq F.presheaf hx s t (Subsingleton.elim _ _)
  rw [IsZero.iff_id_eq_zero]
  refine Scheme.Modules.hom_ext _ _ fun U => ?_
  have := hsec U
  rw [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app]
  exact ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim _ _



/-- The support of a coherent module on a scheme is closed. -/
theorem isClosed_supp_of_isCoherent {X : Scheme.{u}} (F : X.Modules) (hF : F.IsCoherent) :
    IsClosed (SheafOfModules.supp F) :=
  have := hF
  have := SheafOfModules.IsCoherent.isFiniteType (M := F)
  isClosed_supp X.sheaf F

end DCAG.AlgebraicGeometry.DevissageNoetherian

end

end
