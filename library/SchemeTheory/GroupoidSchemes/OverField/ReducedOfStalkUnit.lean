/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/OverField/ReducedOfStalkUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
/-
Copyright (c) 2026 AxiomMath. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.GroupoidSchemes.OverField.Irreducible
public import SchemeTheory.MorphismsOfSchemes.Flat.ClosedSubscheme
public import SchemeTheory.Varieties.Pullback.StalkTensor
public import Mathlib.AlgebraicGeometry.Group.Smooth
public import Preliminaries.CommutativeAlgebra.Category.Ring.FinitePresentation
public import Mathlib.AlgebraicGeometry.Group.Affine
public import SchemeTheory.LimitsOfSchemes.ClosedImmersionFinitePresentationLimit
public import Preliminaries.CommutativeAlgebra.Separable.PerfectField

/-!
# Reducing the reducedness of group schemes in characteristic zero to the unit of a nice group

Let `G` be a group scheme over a field `k` of characteristic zero. This file reduces the
statement "`G` is reduced" to the local ring at the unit of a group scheme `H` over an
algebraically closed field `Ω` of characteristic zero which is irreducible, Jacobson, and whose
closed points are `Ω`-rational:

* every local ring of `G` maps by a flat local homomorphism to the local ring at the unit of a
  group scheme over a field extension of `k`
  (`AlgebraicGeometry.exists_flat_localHom_stalk_identity`), and reducedness descends along flat
  local homomorphisms (they are faithfully flat, hence injective);
* the local ring at the unit of a group scheme `H` over `K` maps by a flat local homomorphism to
  that of its base change to a large algebraically closed field `Ω`, which is Jacobson with
  rational closed points ([Stacks, Tag 0479]);
* the local ring at the unit is that of the identity component ([Stacks, Tag 0B7R]), which is
  connected, hence irreducible ([Stacks, Tag 0B7Q]); closed points of the identity component are
  closed points of the ambient group, and rational points lift along the closed immersion since
  `Spec Ω` is reduced.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry

universe u

/-- A morphism from a reduced scheme whose image lies in the image of a closed immersion factors
through it. -/
lemma exists_lift_of_isClosedImmersion {X Y T : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
    [IsReduced T] (f : T ⟶ Y) (hf : Set.range f ⊆ Set.range i) : ∃ g : T ⟶ X, g ≫ i = f := by
  obtain ⟨g, hg⟩ := (Scheme.IdealSheafData.exists_lift_subschemeι_iff_range_subset_support
    i.ker f).2 (by
      rw [Scheme.Hom.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq]
      exact hf)
  refine ⟨g ≫ inv i.toImage, ?_⟩
  calc (g ≫ inv i.toImage) ≫ i = (g ≫ inv i.toImage) ≫ (i.toImage ≫ i.imageι) :=
        congrArg ((g ≫ inv i.toImage) ≫ ·) i.toImage_imageι.symm
    _ = g ≫ i.imageι := by simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    _ = f := hg

end AlgebraicGeometry

end
