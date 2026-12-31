/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/QuasicoherentFromSpaceBaseFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.QuasicoherentModuleHomMk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Groupoids.PulledBackModule

/-!
# The functor from the modules on an algebraic space to those on a groupoid

Let $(U, R, s, t, c)$ be a groupoid in algebraic spaces and $\varphi \colon U \to X$ a morphism with
$\varphi \circ t = \varphi \circ s$. The pullback along $\varphi$ is a functor from the
quasi-coherent modules on $X$ to those on the groupoid.

## Main definitions

* `AlgebraicGeometry.Space.quasicoherentFromSpaceBase`: this functor.

## References

* [Stacks Project, Tag 03M3](https://stacks.math.columbia.edu/tag/03M3)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {A : AlgebraicSpaces B S hS} (G : GroupoidInAlgebraicSpaces B S hS A)
  {X : AlgebraicSpaces B S hS} (φ : G.objects ⟶ X)
  (hφ : G.target ≫ φ = G.source ≫ φ)

/-- The quasi-coherent module on the groupoid defined by the pullback $\varphi^*M$ of a
quasi-coherent module $M$ on $X$. -/
def spaceBaseObj (M : QuasicoherentSheaves.{u, u} B S hS X.obj X.property) :
    QuasicoherentModule B S hS G :=
  quasicoherentModuleOfSpaceBase B S hS G φ hφ M.obj M.property

/-- The descent datum of `spaceBaseObj` is the canonical one. -/
@[simp]
theorem spaceBaseObj_alpha (M : QuasicoherentSheaves.{u, u} B S hS X.obj X.property) :
    (spaceBaseObj B S hS G φ hφ M).alpha = spaceBaseDescent B S hS G φ hφ M.obj := by
  unfold spaceBaseObj
  exact quasicoherentModuleOfSpaceBase_alpha B S hS G φ hφ M.obj M.property

/-- The pullback along $\varphi$ of a morphism of quasi-coherent modules on $X$ is compatible with
the canonical descent data. -/
private theorem compatible_modulePullback_map
    {M N : QuasicoherentSheaves.{u, u} B S hS X.obj X.property} (ψ : M ⟶ N) :
    QuasicoherentModule.Compatible (M := spaceBaseObj B S hS G φ hφ M)
      (N := spaceBaseObj B S hS G φ hφ N) ((modulePullback B S hS φ).map ψ.hom) := by
  unfold QuasicoherentModule.Compatible
  rw [spaceBaseObj_alpha, spaceBaseObj_alpha]
  exact spaceBaseDescent_naturality B S hS G φ hφ (M := M.obj) (N := N.obj) ψ.hom

/-- The morphism on the groupoid defined by a morphism $M \to N$ of quasi-coherent modules on $X$.
-/
def spaceBaseHom {M N : QuasicoherentSheaves.{u, u} B S hS X.obj X.property} (ψ : M ⟶ N) :
    spaceBaseObj B S hS G φ hφ M ⟶ spaceBaseObj B S hS G φ hφ N :=
  QuasicoherentModule.homMk (M := spaceBaseObj B S hS G φ hφ M)
    (N := spaceBaseObj B S hS G φ hφ N) ((modulePullback B S hS φ).map ψ.hom)
    (by exact compatible_modulePullback_map B S hS G φ hφ ψ)

/-- The morphism of modules which underlies `spaceBaseHom` is the pullback along $\varphi$. -/
@[simp]
theorem spaceBaseHom_hom
    {M N : QuasicoherentSheaves.{u, u} B S hS X.obj X.property} (ψ : M ⟶ N) :
    (spaceBaseHom B S hS G φ hφ ψ).hom = (modulePullback B S hS φ).map ψ.hom :=
  rfl

/-- The functor $M \mapsto \varphi^*M$ from the quasi-coherent modules on $X$ to those on the
groupoid ([Stacks, Tag 03M3]). -/
@[stacks 03M3 "the functor, for a target which is an algebraic space"]
def quasicoherentFromSpaceBase :
    QuasicoherentSheaves.{u, u} B S hS X.obj X.property ⥤ QuasicoherentModule B S hS G where
  obj M := spaceBaseObj B S hS G φ hφ M
  map ψ := spaceBaseHom B S hS G φ hφ ψ
  map_id M := QuasicoherentModule.Hom.ext ((modulePullback B S hS φ).map_id M.obj)
  map_comp ψ χ := QuasicoherentModule.Hom.ext ((modulePullback B S hS φ).map_comp ψ.hom χ.hom)

/-- The value of the functor at an object. -/
@[simp]
theorem quasicoherentFromSpaceBase_obj
    (M : QuasicoherentSheaves.{u, u} B S hS X.obj X.property) :
    (quasicoherentFromSpaceBase B S hS G φ hφ).obj M = spaceBaseObj B S hS G φ hφ M :=
  rfl

/-- The value of the functor at a morphism. -/
@[simp]
theorem quasicoherentFromSpaceBase_map
    {M N : QuasicoherentSheaves.{u, u} B S hS X.obj X.property} (ψ : M ⟶ N) :
    (quasicoherentFromSpaceBase B S hS G φ hφ).map ψ = spaceBaseHom B S hS G φ hφ ψ :=
  rfl

end AlgebraicGeometry.Space
