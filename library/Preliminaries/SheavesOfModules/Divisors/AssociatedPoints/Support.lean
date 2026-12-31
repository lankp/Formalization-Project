/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/AssociatedPoints/Support.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomStalk
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.SheavesOfModules.Support

/-!
# The support of a sheaf of modules of finite type is closed

## Main results

* `SheafOfModules.supp_eq_moduleSheaf_supp`: the support of a sheaf of modules on a ringed space is
  that of `AlgebraicGeometry.RingedSpace.ModuleSheaf`.
* `SheafOfModules.isClosed_supp`: the support of a sheaf of modules of finite type is closed.

## References

* [Stacks Project, Tag 01BA](https://stacks.math.columbia.edu/tag/01BA)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace SheafOfModules

/-- The support of a sheaf of modules on a ringed space is that of
`AlgebraicGeometry.RingedSpace.ModuleSheaf`. -/
lemma supp_eq_moduleSheaf_supp {X : AlgebraicGeometry.RingedSpace.{u, u}}
    (F : SheafOfModules.{u}
      ((sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u})).obj X.sheaf)) :
    (AlgebraicGeometry.SheafOfModules.moduleSheafOfModules F).supp = supp F :=
  rfl

section Auxiliary

variable {X : TopCat.{u}}
  {R : CategoryTheory.Sheaf (Opens.grothendieckTopology (X : Type u)) RingCat.{u}}

/-- A section that is zero on `W` is zero on every open subset of `W`. -/
private lemma res_eq_zero_of_res_eq_zero (F : SheafOfModules.{u} R) {V W W' : Opens X}
    {g : W ⟶ V} {m : ToType (F.val.obj (op V))} (hm : DCAG.SheafOfModules.res F g m = 0)
    (f : W' ⟶ W) (h : W' ⟶ V) : DCAG.SheafOfModules.res F h m = 0 := by
  rw [Subsingleton.elim h (f ≫ g), ← DCAG.SheafOfModules.res_res, hm,
    DCAG.SheafOfModules.res_zero]

/-- If generators of `F` over `V` are zero on `W ⊆ V`, then the stalks of `F` at the points of `W`
are zero. -/
private lemma eq_zero_of_res_generators_eq_zero (F : SheafOfModules.{u} R)
    {V W : Opens X} (hWV : W ⟶ V) {ι : Type u} [Finite ι]
    (u : ι → ToType (F.val.obj (op V)))
    [Epi (DCAG.SheafOfModules.freeToOver F u)]
    (hu : ∀ k : ι, DCAG.SheafOfModules.res F hWV (u k) = 0)
    {y : X} (hy : y ∈ W) (a : TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y) :
    a = 0 := by
  have : Fintype ι := Fintype.ofFinite _
  obtain ⟨U, hyU, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.val.presheaf a
  have hyUW : y ∈ U ⊓ W := ⟨hyU, hy⟩
  obtain ⟨W', h', hyW', c, hc⟩ := DCAG.SheafOfModules.generates_of_epi F u
    (homOfLE (inf_le_right : U ⊓ W ≤ W) ≫ hWV)
    (DCAG.SheafOfModules.res F (homOfLE (inf_le_left : U ⊓ W ≤ U)) m) y hyUW
  have hcomb (k : ι) : DCAG.SheafOfModules.res F
      (h' ≫ homOfLE (inf_le_right : U ⊓ W ≤ W) ≫ hWV) (u k) = 0 :=
    res_eq_zero_of_res_eq_zero F (hu k) (h' ≫ homOfLE (inf_le_right : U ⊓ W ≤ W)) _
  rw [Finset.sum_congr rfl fun k _ ↦ by rw [hcomb k, smul_zero], Finset.sum_const_zero] at hc
  calc TopCat.Presheaf.germ F.val.presheaf U y hyU m
      = DCAG.SheafOfModules.germ F y hyUW
          (DCAG.SheafOfModules.res F (homOfLE (inf_le_left : U ⊓ W ≤ U)) m) :=
        (DCAG.SheafOfModules.germ_res y _ hyUW m).symm
    _ = DCAG.SheafOfModules.germ F y hyW' (DCAG.SheafOfModules.res F h'
          (DCAG.SheafOfModules.res F (homOfLE (inf_le_left : U ⊓ W ≤ U)) m)) :=
        (DCAG.SheafOfModules.germ_res y h' hyW' _).symm
    _ = 0 := by rw [hc]; exact DCAG.SheafOfModules.germ_zero y hyW'

/-- Finitely many sections whose germs at `x` are zero are zero on a neighbourhood of `x`. -/
private lemma exists_nbhd_forall_res_eq_zero (F : SheafOfModules.{u} R) {V : Opens X}
    {x : X} (hxV : x ∈ V) {ι : Type u} [Finite ι] (u : ι → ToType (F.val.obj (op V)))
    (hx : ∀ j : ι, DCAG.SheafOfModules.germ F x hxV (u j) = 0) :
    ∃ (W : Opens X) (hWV : W ⟶ V), x ∈ W ∧
      ∀ j : ι, DCAG.SheafOfModules.res F hWV (u j) = 0 := by
  classical
  have hzero (j : ι) : ∃ (W : Opens X) (h : W ⟶ V), x ∈ W ∧
      DCAG.SheafOfModules.res F h (u j) = 0 := by
    obtain ⟨W, h, hxW, hres⟩ := DCAG.SheafOfModules.exists_res_eq x hxV (u j) 0
      ((hx j).trans (DCAG.SheafOfModules.germ_zero x hxV).symm)
    exact ⟨W, h, hxW, hres.trans (DCAG.SheafOfModules.res_zero F h)⟩
  choose W hWV hxW hres using hzero
  obtain ⟨W₀, hW₀V, hxW₀, hW₀⟩ := DCAG.SheafOfModules.exists_nbhd_le' x V hxV W hxW
  refine ⟨W₀, hW₀V, hxW₀, fun j ↦ ?_⟩
  exact res_eq_zero_of_res_eq_zero F (hres j) (homOfLE (hW₀ j)) hW₀V

/-- If the stalk at `x` of a sheaf of modules of finite type is zero, then so are the stalks at the
points of a neighbourhood. -/
private lemma eventually_stalk_eq_zero (F : SheafOfModules.{u} R) [F.IsFiniteType] {x : X}
    (hx : ∀ a : TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x, a = 0) :
    ∀ᶠ y in nhds x, ∀ a : TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y, a = 0 := by
  obtain ⟨σ, hσ⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData F
  obtain ⟨U₀, -, ⟨i, ⟨g₀⟩⟩, hxU₀⟩ := σ.coversTop ⊤ x (by trivial)
  have hxV : x ∈ σ.X i := (leOfHom g₀) hxU₀
  have hfin : Finite (σ.generators i).I := (hσ.isFiniteType i).finite
  have hepi := DCAG.SheafOfModules.epi_freeToOver_genGens F (σ.generators i)
  obtain ⟨W₀, hW₀V, hxW₀, hu⟩ := exists_nbhd_forall_res_eq_zero F hxV
    (DCAG.SheafOfModules.genGens F (σ.generators i)) fun j ↦ hx _
  refine Filter.mem_of_superset (W₀.2.mem_nhds hxW₀) fun y hy ↦ ?_
  exact eq_zero_of_res_generators_eq_zero F hW₀V _ hu hy

end Auxiliary

/-- The support of a sheaf of modules of finite type is closed. -/
@[stacks 01BA, stacks 056J "closed_support"]
lemma isClosed_supp {X : TopCat.{u}} {R : TopCat.Sheaf RingCat.{u} X}
    (F : SheafOfModules.{u} R) [F.IsFiniteType] :
    IsClosed (supp F) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hx0 : ∀ a : TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x, a = 0 := by
    simpa only [supp, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_not] using hx
  refine (eventually_stalk_eq_zero F hx0).mono fun y hy ↦ ?_
  simpa only [Set.mem_compl_iff, supp, Set.mem_ofPred_eq, not_exists, not_not] using hy

end SheafOfModules
