/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorRightScalar.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.RingTheory.Flat.Basic
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Sheaf.GlobalSectionSmul
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.Tags.StacksAttribute

/-!
# Endomorphisms of the identity functor and adjunctions

## References

* [Stacks Project, Tag 03ER](https://stacks.math.columbia.edu/tag/03ER)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct IsMulCommutative

universe v u w m

namespace CategoryTheory.Adjunction

/-- Let `L ⊣ U`, and let `a` and `b` be endomorphisms of the identity functors with `U(b) = a` on
every `U(N)`. Then `L(a) = b` on every `L(X)`. -/
theorem map_endOfId {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {U : D ⥤ C}
    (adj : L ⊣ U) {a : End (𝟭 C)} {b : End (𝟭 D)}
    (h : ∀ N : D, U.map (b.asHom.app N) = a.asHom.app (U.obj N)) (X : C) :
    L.map (a.asHom.app X) = b.asHom.app (L.obj X) := by
  apply (adj.homEquiv X (L.obj X)).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, h]
  have h1 := adj.unit.naturality (a.asHom.app X)
  have h2 := a.asHom.naturality (adj.unit.app X)
  simp only [Functor.id_obj, Functor.id_map, Functor.comp_map] at h1 h2
  rw [← h1]
  exact (h2).symm

end CategoryTheory.Adjunction

namespace DCAG

section Presheaf

variable {C : Type u} [Category.{v} C] (R₀ : Cᵒᵖ ⥤ RingCat.{w})
  [∀ U, IsMulCommutative (R₀.obj U)]

/-- The rings of a presheaf of commutative rings are commutative. -/
instance ringPresheaf_isMulCommutative (O : Cᵒᵖ ⥤ CommRingCat.{w}) (U : Cᵒᵖ) :
    IsMulCommutative ((ringPresheaf O).obj U) :=
  ⟨⟨mul_comm⟩⟩

end Presheaf

end DCAG
