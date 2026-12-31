/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LiftInvertible/Basic.lean and
StacksFrontier/AlgebraicGeometry/LiftInvertible/DisjointGenerator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; two files in one, reduced to the
declarations that this library needs; proofs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.NormInvertible.Generators
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic

/-!
# Invertible sheaves on disjoint open covers

Sections of a sheaf over the members of a pairwise disjoint open cover glue, since two members
meet in the empty set. So a sheaf of modules that has a generator over each member of such a cover
has one over the union, and an invertible sheaf on a discrete scheme is trivial.

## Main results

* `DCAG.SheafOfModules.nonempty_generatorSections_of_pairwise_disjoint`: generators over the members
  of a pairwise disjoint open cover glue.
* `DCAG.SheafOfModules.nonempty_iso_unit_of_discreteTopology`: an invertible sheaf on a scheme with
  discrete underlying space is trivial.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

/-- Sections of a sheaf over the members of a pairwise disjoint open cover of `W` are the
restrictions of a section over `W`. -/
theorem TopCat.Sheaf.exists_map_eq_of_pairwise_disjoint {C : Type*} [Category.{u} C]
    {FC : C → C → Type*} {CC : C → Type u} [∀ A B, FunLike (FC A B) (CC A) (CC B)]
    [ConcreteCategory C FC] [Limits.HasLimitsOfSize.{u, u} C]
    [(CategoryTheory.forget C).ReflectsIsomorphisms]
    [Limits.PreservesLimitsOfSize.{u, u} (CategoryTheory.forget C)]
    {T : TopCat.{u}} (F : TopCat.Sheaf C T) {ι : Type*} (U : ι → Opens T) (W : Opens T)
    (hUW : ∀ i, U i ≤ W) (hcover : W ≤ ⨆ i, U i)
    (hdisj : Pairwise (Function.onFun Disjoint U))
    (a : ∀ i, ToType (F.1.obj (op (U i)))) :
    ∃ s : ToType (F.1.obj (op W)), ∀ i, (F.1.map (homOfLE (hUW i)).op) s = a i := by
  refine (F.existsUnique_gluing' U W (fun i ↦ homOfLE (hUW i)) hcover a fun i j ↦ ?_).exists
  by_cases h : i = j
  · subst h
    rfl
  · exact F.eq_of_locally_eq' (fun _ : Empty ↦ (⊥ : Opens T)) (U i ⊓ U j)
      (fun e ↦ e.elim) ((hdisj h).le_bot.trans bot_le) _ _ (fun e ↦ e.elim)

namespace DCAG.SheafOfModules

section RingedSpace

variable {X : AlgebraicGeometry.RingedSpace.{u, u}}
  (L : _root_.SheafOfModules.{u} (_root_.structureSheaf X.sheaf))

/-- Restriction to `P` of a multiple of a restricted section. -/
private theorem restrictₛₗ_smul_restrictₛₗ {P V W : Opens X.carrier} (hPV : P ≤ V) (hVW : V ≤ W)
    (s : L.val.obj (op W)) (r : (_root_.structureSheaf X.sheaf).obj.obj (op V)) :
    L.val.restrictₛₗ (homOfLE hPV).op (r • L.val.restrictₛₗ (homOfLE hVW).op s) =
      ((_root_.structureSheaf X.sheaf).obj.map (homOfLE hPV).op r) •
        L.val.restrictₛₗ (homOfLE (hPV.trans hVW)).op s :=
  (map_smul_restrict L hPV r _).trans (congrArg _ (map_restrict_comp L hPV hVW s))

/-- If `V` is covered by pairwise disjoint opens, and multiplication by a section `s` is bijective
over each of them, then it is bijective over `V`. -/
private theorem bijective_smul_restrictₛₗ_of_pairwise_disjoint {ι : Type*} {V W : Opens X.carrier}
    (hVW : V ≤ W) (s : L.val.obj (op W)) (P : ι → Opens X.carrier) (hPV : ∀ i, P i ≤ V)
    (hcover : V ≤ ⨆ i, P i) (hdisj : Pairwise (Function.onFun Disjoint P))
    (hs : ∀ i, Function.Bijective fun r : (_root_.structureSheaf X.sheaf).obj.obj (op (P i)) ↦
      r • L.val.restrictₛₗ (homOfLE ((hPV i).trans hVW)).op s) :
    Function.Bijective fun r : (_root_.structureSheaf X.sheaf).obj.obj (op V) ↦
      r • L.val.restrictₛₗ (homOfLE hVW).op s := by
  let FL : TopCat.Sheaf AddCommGrpCat.{u} X.carrier :=
    ⟨L.val.presheaf, _root_.SheafOfModules.isSheaf L⟩
  let FR : TopCat.Sheaf RingCat.{u} X.carrier := _root_.structureSheaf X.sheaf
  have hmul := fun i ↦ restrictₛₗ_smul_restrictₛₗ L (hPV i) hVW s
  refine ⟨fun r r' h ↦ ?_, fun m ↦ ?_⟩
  · refine FR.eq_of_locally_eq' P V (fun i ↦ homOfLE (hPV i)) hcover r r'
      fun i ↦ (hs i).injective ?_
    exact (hmul i r).symm.trans ((congrArg (L.val.restrictₛₗ (homOfLE (hPV i)).op) h).trans
      (hmul i r'))
  · choose c hc using fun i ↦ (hs i).surjective (L.val.restrictₛₗ (homOfLE (hPV i)).op m)
    obtain ⟨r, hr⟩ := TopCat.Sheaf.exists_map_eq_of_pairwise_disjoint FR P V hPV hcover hdisj c
    refine ⟨r, FL.eq_of_locally_eq' P V (fun i ↦ homOfLE (hPV i)) hcover _ m fun i ↦ ?_⟩
    refine (hmul i r).trans (Eq.trans ?_ (hc i))
    exact congrArg (· • L.val.restrictₛₗ (homOfLE ((hPV i).trans hVW)).op s) (hr i)

/-- If a sheaf of modules has a generator over each member of a pairwise disjoint open cover of `W`,
then it has a generator over `W`. -/
theorem nonempty_generatorSections_of_pairwise_disjoint {ι : Type*} (U : ι → Opens X.carrier)
    (W : Opens X.carrier) (hUW : ∀ i, U i ≤ W) (hcover : W ≤ ⨆ i, U i)
    (hdisj : Pairwise (Function.onFun Disjoint U)) (g : ∀ i, GeneratorSections X L (U i)) :
    Nonempty (GeneratorSections X L W) := by
  let FL : TopCat.Sheaf AddCommGrpCat.{u} X.carrier :=
    ⟨L.val.presheaf, _root_.SheafOfModules.isSheaf L⟩
  obtain ⟨s, hs⟩ := TopCat.Sheaf.exists_map_eq_of_pairwise_disjoint FL U W hUW hcover hdisj
    fun i ↦ (g i).val
  refine ⟨⟨s, fun V hV ↦ ?_⟩⟩
  refine bijective_smul_restrictₛₗ_of_pairwise_disjoint L hV s (fun i ↦ V ⊓ U i)
    (fun _ ↦ inf_le_left) (fun x hx ↦ ?_)
    (fun i j h ↦ (hdisj h).mono inf_le_right inf_le_right) fun i ↦ ?_
  · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcover (hV hx))
    exact Opens.mem_iSup.2 ⟨i, hx, hi⟩
  · have h : L.val.restrictₛₗ (homOfLE (inf_le_left.trans hV)).op s =
        L.val.restrictₛₗ (homOfLE inf_le_right).op (g i).val :=
      (map_restrict_comp L inf_le_right (hUW i) s).symm.trans (congrArg _ (hs i))
    rw [h]
    exact (g i).property _ inf_le_right

/-- A sheaf of modules with a generator over the whole space is trivial. -/
theorem nonempty_iso_unit_of_generatorSections (g : GeneratorSections X L ⊤) :
    Nonempty (L ≅ _root_.SheafOfModules.unit (_root_.structureSheaf X.sheaf)) := by
  let s : L.val.sections := PresheafOfModules.sectionsMk
    (fun A ↦ L.val.map (homOfLE (le_top (a := A.unop))).op g.val) fun A B f ↦ by
      rw [← L.val.map_comp_apply]
      exact L.val.congr_map_apply (Subsingleton.elim _ _) g.val
  exact nonempty_iso_unit_of_bijective_smul_on_cover L s (fun _ : Unit ↦ ⊤)
    (iSup_const (ι := Unit)) fun _ V hV ↦ g.property V hV

end RingedSpace

/-- An invertible sheaf on a scheme whose underlying space is discrete is trivial. -/
theorem nonempty_iso_unit_of_discreteTopology (Z : Scheme.{u}) [DiscreteTopology (Z : Type u)]
    (M : _root_.SheafOfModules.{u} (structureSheafRing Z.toRingedSpace))
    [IsInvertible Z.presheaf (structureSheafRing Z.toRingedSpace).property M] :
    Nonempty (M ≅ _root_.SheafOfModules.unit (structureSheafRing Z.toRingedSpace)) := by
  have (z : Z.toRingedSpace.carrier) :
      IsLocalRing (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk Z.toRingedSpace z) :=
    Z.isLocalRing z
  choose W hzW aW haW using fun z : Z.toRingedSpace.carrier ↦
    exists_bijective_smul_of_isInvertible (X := Z.toRingedSpace) M z
  let U (z : Z.toRingedSpace.carrier) : Opens Z.toRingedSpace.carrier := ⟨{z}, isOpen_discrete _⟩
  have hUW (z) : U z ≤ W z := fun y (hy : y = z) ↦ hy ▸ hzW z
  obtain ⟨g⟩ := nonempty_generatorSections_of_pairwise_disjoint (X := Z.toRingedSpace) M U ⊤
    (fun _ ↦ le_top) (fun x _ ↦ Opens.mem_iSup.mpr ⟨x, rfl⟩)
    (fun z z' h ↦ Opens.coe_disjoint.1 (Set.disjoint_singleton.2 h))
    fun z ↦ generatorRestrict (X := Z.toRingedSpace) M (hUW z) ⟨aW z, haW z⟩
  exact nonempty_iso_unit_of_generatorSections (X := Z.toRingedSpace) M g

end DCAG.SheafOfModules
