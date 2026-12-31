/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Acyclicity/TotallyAcyclicDirectImage.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/Acyclicity/TotallyAcyclicSheaves.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/Acyclicity/TotallyAcyclicShortExactLargeSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; three files joined; reduced to the
declarations that this library needs; names, proofs and docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.Hypercoverings.Sites.FreeAbelianSheaf
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.ModuleTransport
import Preliminaries.Tags.StacksAttribute

/-!
# Totally acyclic abelian sheaves

An abelian sheaf on a site is totally acyclic if its cohomology over every sheaf of sets is zero in
positive degrees.

## Main definitions

* `DCAG.Cohomology.IsTotallyAcyclic`: the property.

## Main results

* `DCAG.Cohomology.isTotallyAcyclic_of_shortExact`: a quotient of totally acyclic sheaves by a
  totally acyclic subsheaf is totally acyclic.
* `DCAG.Cohomology.splitEpi_moduleSheafFunctor`: a quotient of sheaves of modules by a totally
  acyclic subsheaf has a section as a morphism of sheaves of sets.

## References

* [Stacks Project, Tag 072Y](https://stacks.math.columbia.edu/tag/072Y)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian

universe w' w v u

namespace DCAG.Cohomology

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- The cohomology `Hᵖ(K, F)` of an abelian sheaf `F` over a sheaf of sets `K`: the group `Extᵖ`
from the free abelian sheaf on `K` to `F`. -/
abbrev cohomologyOverSheaf [HasSheafify J AddCommGrpCat.{w}]
    [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})] (K : Sheaf J (Type w))
    (F : Sheaf J AddCommGrpCat.{w}) (p : ℕ) : Type w' :=
  Ext ((Presheaf.freeAbelianSheaf J).obj K.obj) F p

/-- An abelian sheaf is totally acyclic if its cohomology over every sheaf of sets is zero in
positive degrees. -/
@[stacks 072Y, sga "4 V 4.1" "flasque case"]
def IsTotallyAcyclic [HasSheafify J AddCommGrpCat.{w}]
    [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})] (F : Sheaf J AddCommGrpCat.{w}) : Prop :=
  ∀ (K : Sheaf J (Type w)) (p : ℕ), 1 ≤ p → Subsingleton (cohomologyOverSheaf J K F p)

/-- If the first two sheaves of a short exact sequence are totally acyclic, then so is the third. -/
theorem isTotallyAcyclic_of_shortExact [HasSheafify J AddCommGrpCat.{w}]
    [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})] {S : ShortComplex (Sheaf J AddCommGrpCat.{w})}
    (hS : S.ShortExact) (h₁ : IsTotallyAcyclic J S.X₁) (h₂ : IsTotallyAcyclic J S.X₂) :
    IsTotallyAcyclic J S.X₃ := fun K p hp ↦ subsingleton_of_forall_eq 0 fun e ↦ by
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ hS e rfl ((h₁ K (p + 1) (by lia)).elim _ _)
  rw [← hy, (h₂ K p hp).elim y 0, Ext.zero_comp]

/-- A short exact sequence of sheaves of modules has a section on the underlying sheaves of sets if
the abelian sheaf of its first term is totally acyclic. -/
lemma splitEpi_moduleSheafFunctor [HasSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]
    [J.HasSheafCompose (forget AddCommGrpCat.{w})]
    (R : Sheaf J RingCat.{w}) (S : ShortComplex (SheafOfModules.{w} R)) (hS : S.ShortExact)
    (h₁ : IsTotallyAcyclic J ((SheafOfModules.toSheaf R).obj S.X₁)) :
    Nonempty (SplitEpi ((Sheaf.moduleSheafFunctor R).map S.g)) := by
  let G := SheafOfModules.toSheaf.{w} R
  let K : Sheaf J (Type w) := (sheafCompose J (forget AddCommGrpCat.{w})).obj (G.obj S.X₃)
  let adj := Presheaf.freeAbelianSheafAdj.{w} J
  let a : (Presheaf.freeAbelianSheaf J).obj K.obj ⟶ G.obj S.X₃ :=
    (adj.homEquiv K.obj (G.obj S.X₃)).symm (𝟙 K.obj)
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ (hS.map_of_exact G) (Ext.mk₀ a) (zero_add 1)
    ((h₁ K 1 le_rfl).elim _ _)
  obtain ⟨b, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
  have hb : b ≫ G.map S.g = a :=
    (Ext.mk₀_bijective _ _).1 ((Ext.mk₀_comp_mk₀ _ _).symm.trans hy)
  refine ⟨⟨⟨adj.homEquiv K.obj (G.obj S.X₂) b⟩, Sheaf.hom_ext ?_⟩⟩
  exact (adj.homEquiv_naturality_right b (G.map S.g)).symm.trans
    ((congrArg (adj.homEquiv _ _) hb).trans (Equiv.apply_symm_apply _ _))

end DCAG.Cohomology

end
