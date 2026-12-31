/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HigherDirectImageAffine/BasisVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Sheafification of a presheaf that vanishes on a basis

Let $P$ be a presheaf of modules on a topological space whose sections over the members of a basis
of open sets are zero.  Then the associated sheaf is zero.

## Main results

* `DCAG.Topology.BasisVanishing.eq_zero_of_isZero_on_basis`: every morphism from a presheaf that
  vanishes on a basis to a sheaf is zero.
* `DCAG.Topology.BasisVanishing.isZero_sheafification_of_isZero_on_basis`: the sheaf associated with
  a presheaf of modules that vanishes on a basis is zero.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

/-- Let $L \dashv G$ be an adjunction of preadditive categories such that $G$ preserves zero
morphisms.  If the unit $P \to GLP$ is zero, then $LP$ is a zero object. -/
theorem CategoryTheory.Adjunction.isZero_obj_of_unit_app_eq_zero {C D : Type*} [Category* C]
    [Category* D] [Preadditive C] [Preadditive D] {L : C ⥤ D} {G : D ⥤ C} (adj : L ⊣ G)
    [G.PreservesZeroMorphisms] (P : C) (h : adj.unit.app P = 0) : IsZero (L.obj P) := by
  rw [IsZero.iff_id_eq_zero]
  apply (adj.homEquiv P (L.obj P)).injective
  simp [Adjunction.homEquiv_unit, h]

namespace DCAG.Topology.BasisVanishing

variable {X : TopCat.{u}}

/-- Let $P$ be a presheaf of abelian groups with $P(V) = 0$ for every $V$ in a basis of open sets.
Then every morphism from $P$ to a sheaf is zero. -/
theorem eq_zero_of_isZero_on_basis {P Q : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}}
    (hQ : TopCat.Presheaf.IsSheaf Q) (φ : P ⟶ Q) {B : Set (Opens X)} (hB : Opens.IsBasis B)
    (hP : ∀ V ∈ B, IsZero (P.obj (op V))) : φ = 0 := by
  apply NatTrans.ext
  funext W
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  obtain ⟨Us, hUs, hW⟩ := Opens.isBasis_iff_cover.mp hB W.unop
  have hle : ∀ i : Us, (i : Opens X) ≤ W.unop := fun i ↦ hW ▸ le_sSup i.2
  refine TopCat.Sheaf.eq_of_locally_eq' (F := ⟨Q, hQ⟩)
      (fun i : Us ↦ (i : Opens X)) W.unop (fun i ↦ homOfLE (hle i))
      (by rw [hW, sSup_eq_iSup']) _ _ fun i ↦ ?_
  have h0 : P.map (homOfLE (hle i)).op = 0 := (hP _ (hUs i.2)).eq_zero_of_tgt _
  rw [← NatTrans.naturality_apply (F := P) φ (homOfLE (hle i)).op x, h0]
  simp

variable {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Let $P$ be a presheaf of modules with $P(V) = 0$ for every $V$ in a basis of open sets.  Then
the sheaf of modules associated with $P$ is zero. -/
theorem isZero_sheafification_of_isZero_on_basis (P : PresheafOfModules.{u} R.obj)
    {B : Set (Opens X)} (hB : Opens.IsBasis B)
    (hP : ∀ V ∈ B, IsZero (P.presheaf.obj (op V))) :
    IsZero ((PresheafOfModules.sheafification (𝟙 R.obj)).obj P) := by
  refine (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).isZero_obj_of_unit_app_eq_zero P ?_
  refine (PresheafOfModules.toPresheaf R.obj).map_injective ?_
  rw [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app, Functor.map_zero]
  exact eq_zero_of_isZero_on_basis
    ((CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X)
      AddCommGrpCat.{u}).obj P.presheaf).2 _ hB hP

end DCAG.Topology.BasisVanishing

end
