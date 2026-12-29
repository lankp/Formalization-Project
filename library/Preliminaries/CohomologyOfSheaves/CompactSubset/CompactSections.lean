/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/CompactSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Topology.Compactness.Compact

/-!
# Sections of a sheaf along a quasi-compact subset

Let `X` be a topological space, let `F` be a sheaf on `X` with values in a concrete category, and
let `K ⊆ X` be quasi-compact. This file proves the two statements which say that the sections of
`F` along `K` are the sections of `F` on the open neighbourhoods of `K`:

* sections of `F` which agree *near* every point of a subset agree on an open neighbourhood of
  that subset — no compactness needed;
* local sections on an open cover of `K` which agree near every point of `K` can be *shrunk* to a
  cover whose members they agree on outright, hence glued to a single section on an open
  neighbourhood of `K`.

Equivalently, writing `i : K → X` for the inclusion, the canonical map

`colim_{U ⊇ K open} F(U) ⟶ Γ(K, i^{-1}F)`

is injective by the first statement and surjective by the second.

## Main results

* `DCAG.Topology.exists_opens_restrict_eq_of_locallyEqOn`: two sections agreeing near every
  point of a subset agree on an open neighbourhood of it.
* `DCAG.Topology.exists_opens_restrict_eq_of_germ_eqOn` and
  `DCAG.Topology.exists_opens_germ_eq_of_isCompact`: the same two statements phrased with germs
  and stalks.

## References

* [Stacks Project, Tag 0CY5](https://stacks.math.columbia.edu/tag/0CY5)
* [Stacks Project, Tag 0DCU](https://stacks.math.columbia.edu/tag/0DCU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopologicalSpace.Opens Opposite

namespace DCAG.Topology

universe v u w

section StalkFree

variable {C : Type u} [Category.{w} C] {FC : C → C → Type*} {CC : C → Type*}
variable [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
variable {X : TopCat.{v}}

/-- Restricting a section twice along inclusions of opens is restricting it once. -/
theorem map_op_comp_apply (F : TopCat.Presheaf C X) {U V W : Opens X}
    (f : U ⟶ V) (g : V ⟶ W) (h : U ⟶ W) (s : ToType (F.obj (op W))) :
    F.map f.op (F.map g.op s) = F.map h.op s := by
  rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp, Subsingleton.elim (f ≫ g) h]

variable [HasLimitsOfSize.{v, v} C] [(forget C).ReflectsIsomorphisms]
  [PreservesLimitsOfSize.{v, v} (forget C)]

/-- Two sections of a sheaf which agree on some open neighbourhood of each point of a subset `T`
agree on a single open neighbourhood of `T`. -/
theorem exists_opens_restrict_eq_of_locallyEqOn
    (F : TopCat.Sheaf C X) {U V : Opens X} (s : ToType (F.presheaf.obj (op U)))
    (t : ToType (F.presheaf.obj (op V))) {T : Set X}
    (h : ∀ x ∈ T, ∃ (N : Opens X) (_ : x ∈ N) (iNU : N ⟶ U) (iNV : N ⟶ V),
      F.presheaf.map iNU.op s = F.presheaf.map iNV.op t) :
    ∃ (A : Opens X) (_ : T ⊆ A.1) (iAU : A ⟶ U) (iAV : A ⟶ V),
      F.presheaf.map iAU.op s = F.presheaf.map iAV.op t := by
  choose N hxN iNU iNV heq using fun x : T => h x x.2
  have hAU : (⨆ x : T, N x) ≤ U := iSup_le fun x => (iNU x).le
  have hAV : (⨆ x : T, N x) ≤ V := iSup_le fun x => (iNV x).le
  refine ⟨⨆ x : T, N x, fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, hxN ⟨y, hy⟩⟩,
    homOfLE hAU, homOfLE hAV, ?_⟩
  refine F.eq_of_locally_eq' N _ (fun x => Opens.leSupr N x) le_rfl _ _ fun x => ?_
  rw [map_op_comp_apply F.presheaf (Opens.leSupr N x) (homOfLE hAU) (iNU x),
    map_op_comp_apply F.presheaf (Opens.leSupr N x) (homOfLE hAV) (iNV x)]
  exact heq x

end StalkFree

section Germs

variable {C : Type u} [Category.{v} C] {FC : C → C → Type w} {CC : C → Type v}
variable [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{v} C FC]
variable {X : TopCat.{v}}
variable [HasColimits C] [PreservesFilteredColimits (forget C)]
variable [HasLimits C] [PreservesLimits (forget C)] [(forget C).ReflectsIsomorphisms]

/-- Two sections of a sheaf whose germs agree at every point of a subset `T` already agree on an
open neighbourhood of `T`. This is the germ form of
`DCAG.Topology.exists_opens_restrict_eq_of_locallyEqOn`. -/
theorem exists_opens_restrict_eq_of_germ_eqOn
    (F : TopCat.Sheaf C X) {U V : Opens X} (s : ToType (F.presheaf.obj (op U)))
    (t : ToType (F.presheaf.obj (op V))) {T : Set X} (hTU : T ⊆ U.1) (hTV : T ⊆ V.1)
    (h : ∀ x, ∀ hx : x ∈ T, F.presheaf.germ U x (hTU hx) s = F.presheaf.germ V x (hTV hx) t) :
    ∃ (A : Opens X) (_ : T ⊆ A.1) (iAU : A ⟶ U) (iAV : A ⟶ V),
      F.presheaf.map iAU.op s = F.presheaf.map iAV.op t :=
  exists_opens_restrict_eq_of_locallyEqOn F s t fun x hx =>
    F.presheaf.germ_eq x (hTU hx) (hTV hx) s t (h x hx)

end Germs

end DCAG.Topology

end
