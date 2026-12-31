/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/CechNerveHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Localization
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Preliminaries.Tags.StacksAttribute

/-!
# The free abelian sheaf on a presheaf of sets

Let `(C, J)` be a site. The free abelian presheaf functor `ℱ ↦ ℤ_ℱ` and the free abelian sheaf
functor `ℱ ↦ ℤ_ℱ^♯` are left adjoint to the forgetful functors to presheaves of sets.

## Main definitions

* `CategoryTheory.Presheaf.freeAbelian`, `CategoryTheory.Presheaf.freeAbelianSheaf`: the free
  abelian presheaf and the free abelian sheaf
* `CategoryTheory.Presheaf.forgetAbelian`: the underlying presheaf of sets
* `CategoryTheory.Presheaf.freeAbelianAdj`, `CategoryTheory.Presheaf.freeAbelianSheafAdj`: the
  adjunctions

## Main results

* `CategoryTheory.Presheaf.isIso_freeAbelianSheaf_map_of_W`: the free abelian sheaf functor inverts
  the morphisms that become isomorphisms after sheafification

## References

* [Stacks Project, Tag 01GB](https://stacks.math.columbia.edu/tag/01GB)
-/

@[expose] public section

open CategoryTheory

universe w v u

namespace CategoryTheory.Presheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- The free abelian presheaf functor `ℱ ↦ ℤ_ℱ`. -/
noncomputable abbrev freeAbelian : (Cᵒᵖ ⥤ Type w) ⥤ (Cᵒᵖ ⥤ AddCommGrpCat.{w}) :=
  (Functor.whiskeringRight Cᵒᵖ (Type w) AddCommGrpCat.{w}).obj AddCommGrpCat.free

/-- The underlying presheaf of sets of a presheaf of abelian groups. -/
@[sga "4 I 5.8.0" "special case"]
noncomputable abbrev forgetAbelian : (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ (Cᵒᵖ ⥤ Type w) :=
  (Functor.whiskeringRight Cᵒᵖ AddCommGrpCat.{w} (Type w)).obj (forget AddCommGrpCat.{w})

/-- The free abelian presheaf functor is left adjoint to the underlying-presheaf-of-sets
functor. -/
@[sga "4 I 5.8.2" "special case"]
noncomputable def freeAbelianAdj :
    (freeAbelian : (Cᵒᵖ ⥤ Type w) ⥤ (Cᵒᵖ ⥤ AddCommGrpCat.{w})) ⊣ forgetAbelian :=
  AddCommGrpCat.adj.whiskerRight Cᵒᵖ

variable [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The free abelian sheaf functor `ℱ ↦ ℤ_ℱ^♯`. -/
noncomputable def freeAbelianSheaf : (Cᵒᵖ ⥤ Type w) ⥤ Sheaf J AddCommGrpCat.{w} :=
  freeAbelian ⋙ presheafToSheaf J AddCommGrpCat.{w}

/-- The free abelian sheaf functor is left adjoint to the functor taking a sheaf of abelian
groups to its underlying presheaf of sets. -/
noncomputable def freeAbelianSheafAdj :
    freeAbelianSheaf.{w} J ⊣ sheafToPresheaf J AddCommGrpCat.{w} ⋙ forgetAbelian :=
  freeAbelianAdj.comp (sheafificationAdjunction J AddCommGrpCat.{w})

/-- The free abelian sheaf functor inverts the morphisms of presheaves of sets which become
isomorphisms after sheafification. -/
lemma isIso_freeAbelianSheaf_map_of_W {F G : Cᵒᵖ ⥤ Type w} (f : F ⟶ G) (hf : J.W f) :
    IsIso ((freeAbelianSheaf J).map f) := by
  refine isIso_of_coyoneda_map_bijective _ (fun S ↦ ?_)
  have hS : IsSheaf J ((sheafToPresheaf J AddCommGrpCat.{w} ⋙ forgetAbelian).obj S) :=
    ((sheafCompose J (forget AddCommGrpCat.{w})).obj S).property
  have key : (fun (g : (freeAbelianSheaf J).obj G ⟶ S) ↦ (freeAbelianSheaf J).map f ≫ g) =
      ((freeAbelianSheafAdj J).homEquiv F S).symm ∘ (fun h ↦ f ≫ h) ∘
        ((freeAbelianSheafAdj J).homEquiv G S) := by
    funext g
    simp only [Function.comp_apply, ← (freeAbelianSheafAdj J).homEquiv_naturality_left,
      Equiv.symm_apply_apply]
  rw [key]
  exact ((freeAbelianSheafAdj J).homEquiv F S).symm.bijective.comp
    ((hf _ hS).comp ((freeAbelianSheafAdj J).homEquiv G S).bijective)

end CategoryTheory.Presheaf
