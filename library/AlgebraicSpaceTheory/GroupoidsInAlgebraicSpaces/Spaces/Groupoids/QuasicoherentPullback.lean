/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/QuasicoherentPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentModules
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.ChangeBigSiteGroupoid
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.EquivariantQuasicoherentPullback.NamedFlattening
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.EquivariantQuasicoherentPullback.Reindexing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams

/-!
# Reindexing morphisms between inverse images of modules

Let `a, b : W ⟶ U` be morphisms of algebraic spaces and `M` a module on `U`.  A morphism `a^*M ⟶
b^*M` has an inverse image along `f : V ⟶ W`, a morphism `(a ∘ f)^*M ⟶ (b ∘ f)^*M`.  Here this
operation is compared with composition, for the inverse image of a quasi-coherent module on a
groupoid ([Stacks, Tag 0442]).

## Main results

* `AlgebraicGeometry.Space.modulePullbackFlatten_reindex_unflatten`
* `AlgebraicGeometry.Space.pullbackTransport_comp₃`
* `AlgebraicGeometry.Space.modulePullbackReindex_comp₃`

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0442
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

open DCAG.AlgebraicGeometry.EquivariantQuasicoherentPullback

universe u

namespace AlgebraicGeometry

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace Space

variable (B S hS)

/-- A morphism between inverse images along composites with `g` can be read as one between inverse
images of `g^*M`; this is compatible with the inverse image along `w`. -/
theorem modulePullbackFlatten_reindex_unflatten {U U' V' W : AlgebraicSpaces B S hS}
    (g : U' ⟶ U) {a b : V' ⟶ U'} {M : Modules.{u, u} B S hS U.1 U.2}
    (X : (modulePullback B S hS (a ≫ g)).obj M ⟶ (modulePullback B S hS (b ≫ g)).obj M)
    (w : W ⟶ V') :
    modulePullbackFlatten g (modulePullbackReindex w (modulePullbackUnflatten g X)) =
      modulePullbackReindex w X :=
  (modulePullbackFlatten_reindex B S hS w g _).trans
    (congrArg (fun x ↦ modulePullbackReindex w x) (modulePullbackFlatten_unflatten g X))

/-- The isomorphisms of inverse images along equal morphisms are compatible with composition, for
three of them. -/
theorem pullbackTransport_comp₃ {T X : AlgebraicSpaces B S hS}
    (M : Modules.{u, u} B S hS X.1 X.2) {f g h k : T ⟶ X} (h₁ : f = g) (h₂ : g = h)
    (h₃ : h = k) (h₄ : f = k) :
    pullbackTransport M h₁ ≫ pullbackTransport M h₂ ≫ pullbackTransport M h₃ =
      pullbackTransport M h₄ :=
  (congrArg (fun x ↦ pullbackTransport M h₁ ≫ x)
      (pullbackTransport_comp M h₂ h₃ (h₂.trans h₃))).trans
    (pullbackTransport_comp M h₁ (h₂.trans h₃) h₄)

/-- The inverse image of a composite of three morphisms is the composite of the inverse images. -/
theorem modulePullbackReindex_comp₃ {V W Y : AlgebraicSpaces B S hS} (f : V ⟶ W)
    {a b c d : W ⟶ Y} {M : Modules.{u, u} B S hS Y.1 Y.2}
    (t₁ : (modulePullback B S hS a).obj M ⟶ (modulePullback B S hS b).obj M)
    (R : (modulePullback B S hS b).obj M ⟶ (modulePullback B S hS c).obj M)
    (t₂ : (modulePullback B S hS c).obj M ⟶ (modulePullback B S hS d).obj M) :
    modulePullbackReindex f (t₁ ≫ R ≫ t₂) =
      modulePullbackReindex f t₁ ≫ modulePullbackReindex f R ≫ modulePullbackReindex f t₂ := by
  simp only [modulePullbackReindex_comp_morphism]

end Space

end AlgebraicGeometry

end
