/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/ResidueFieldSpreading.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# The maps on sections of equal morphisms
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

universe u

namespace AlgebraicGeometry

/-- Equal morphisms have equal `appLE` maps. -/
lemma Scheme.Hom.appLE_eq_of_eq {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) {U : Y.Opens}
    {V : X.Opens} (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ g ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V e' := by
  subst h; rfl

namespace ResidueFieldSpreading

variable {I : Type u} [Preorder I] (D : Iᵒᵖ ⥤ Scheme.{u}) (c : Cone D) {i₀ : I}
  (U₀ : (D.obj (op i₀)).Opens) (y : c.pt) (hy : c.π.app (op i₀) y ∈ U₀)

/-- There is at most one morphism between two stages over `i₀`. -/
instance {k k' : Over (op i₀)} : Subsingleton (k' ⟶ k) :=
  ⟨fun _ _ ↦ Over.OverMorphism.ext (Subsingleton.elim _ _)⟩

end ResidueFieldSpreading

end AlgebraicGeometry
