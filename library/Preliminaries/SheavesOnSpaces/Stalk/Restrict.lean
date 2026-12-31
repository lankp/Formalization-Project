/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Stalk/Restrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Geometry.RingedSpace.Stalks

/-!
# Stalks of the restriction of a presheaf to an open subspace

Let `U` be an open subset of `X` with inclusion `j`, and `P` a presheaf on `X`. The restriction of
`P` to `U` is `W ↦ P(j(W))`.

## Main definitions

* `TopCat.Presheaf.stalkRestrictIso`: `(P|_U)_u ≅ P_{j(u)}`.

## Main results

* `TopCat.Presheaf.stalkRestrictIso_germ`, `TopCat.Presheaf.stalkRestrictIso_naturality`: the
  isomorphism preserves germs and is natural in `P`.
* `TopCat.Presheaf.isIso_stalkFunctor_map_whiskerLeft_iff`: a morphism of presheaves is an
  isomorphism on the stalks at `j(u)` if and only if its restriction to `U` is one on the stalks
  at `u`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe v u

namespace TopCat.Presheaf

variable {X : TopCat.{v}} (U : Opens X)

/-- The functor `Opens U ⥤ Opens X` that sends an open subset of `U` to its image in `X`. It is an
abbreviation, so that the instances for open embeddings apply. -/
noncomputable abbrev imF : Opens ((Opens.toTopCat X).obj U) ⥤ Opens X :=
  U.isOpenEmbedding.functor

variable {C : Type u} [Category.{v} C] [HasColimits C]

/-- The isomorphism `(P|_U)_u ≅ P_{j(u)}`. -/
noncomputable def stalkRestrictIso (P : TopCat.Presheaf C X) (u : (Opens.toTopCat X).obj U) :
    TopCat.Presheaf.stalk (X := (Opens.toTopCat X).obj U) ((imF U).op ⋙ P) u ≅
      P.stalk (U.inclusion' u) :=
  (⟨X, P⟩ : AlgebraicGeometry.PresheafedSpace C).restrictStalkIso
    (f := U.inclusion') U.isOpenEmbedding u

/-- The isomorphism `(P|_U)_u ≅ P_{j(u)}` sends the germ of a section over `V ⊆ U` to the germ of
the same section over `j(V)`. -/
lemma stalkRestrictIso_germ (P : TopCat.Presheaf C X)
    (V : Opens ((Opens.toTopCat X).obj U)) (u : (Opens.toTopCat X).obj U) (hV : u ∈ V) :
    TopCat.Presheaf.germ ((imF U).op ⋙ P) V u hV ≫ (stalkRestrictIso U P u).hom =
      P.germ ((imF U).obj V) (U.inclusion' u) ⟨u, hV, rfl⟩ :=
  AlgebraicGeometry.PresheafedSpace.restrictStalkIso_hom_eq_germ
    (⟨X, P⟩ : AlgebraicGeometry.PresheafedSpace C) U.isOpenEmbedding V u hV

/-- The isomorphism `(P|_U)_u ≅ P_{j(u)}` is natural in `P`. -/
lemma stalkRestrictIso_naturality (P Q : TopCat.Presheaf C X) (φ : P ⟶ Q)
    (u : (Opens.toTopCat X).obj U) :
    (TopCat.Presheaf.stalkFunctor C u).map (Functor.whiskerLeft (imF U).op φ) ≫
        (stalkRestrictIso U Q u).hom =
      (stalkRestrictIso U P u).hom ≫
        (TopCat.Presheaf.stalkFunctor C (U.inclusion' u)).map φ := by
  refine TopCat.Presheaf.stalk_hom_ext ((imF U).op ⋙ P) fun V hV ↦ ?_
  have h₁ := TopCat.Presheaf.stalkFunctor_map_germ (C := C) V u hV
    (Functor.whiskerLeft (imF U).op φ)
  have h₂ := TopCat.Presheaf.stalkFunctor_map_germ (C := C) ((imF U).obj V) (U.inclusion' u)
    ⟨u, hV, rfl⟩ φ
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (stalkRestrictIso_germ U Q V u hV)).trans ?_)
  refine h₂.symm.trans ?_
  exact (congrArg (· ≫ _) (stalkRestrictIso_germ U P V u hV).symm).trans (Category.assoc _ _ _)

/-- A morphism of presheaves on `X` is an isomorphism on the stalks at `j(u)` if and only if its
restriction to `U` is one on the stalks at `u`. -/
lemma isIso_stalkFunctor_map_whiskerLeft_iff (P Q : TopCat.Presheaf C X) (φ : P ⟶ Q)
    (u : (Opens.toTopCat X).obj U) :
    IsIso ((TopCat.Presheaf.stalkFunctor C u).map (Functor.whiskerLeft (imF U).op φ)) ↔
      IsIso ((TopCat.Presheaf.stalkFunctor C (U.inclusion' u)).map φ) := by
  have h : (TopCat.Presheaf.stalkFunctor C u).map (Functor.whiskerLeft (imF U).op φ) =
      (stalkRestrictIso U P u).hom ≫ (TopCat.Presheaf.stalkFunctor C (U.inclusion' u)).map φ ≫
        (stalkRestrictIso U Q u).inv :=
    ((Iso.eq_comp_inv _).mpr (stalkRestrictIso_naturality U P Q φ u)).trans (Category.assoc _ _ _)
  have h₁ := isIso_comp_left_iff (stalkRestrictIso U P u).hom
    ((TopCat.Presheaf.stalkFunctor C (U.inclusion' u)).map φ ≫ (stalkRestrictIso U Q u).inv)
  let e : (TopCat.Presheaf.stalkFunctor C (U.inclusion' u)).obj Q ≅
      (TopCat.Presheaf.stalkFunctor C u).obj ((imF U).op ⋙ Q) := (stalkRestrictIso U Q u).symm
  have h₂ := isIso_comp_right_iff ((TopCat.Presheaf.stalkFunctor C (U.inclusion' u)).map φ) e.hom
  exact (iff_of_eq (congrArg IsIso h)).trans (h₁.trans h₂)

end TopCat.Presheaf
