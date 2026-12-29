/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/StrictlyPerfectRestriction/PullbackOverASite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Geometry.RingedSpace.Basic
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModuleFunctors

@[expose] public section

/-
# Problem Description

Stacks Tag 09U6, Lemma 20.46.4 (Section 20.46 "Strictly perfect complexes",
Chapter 20 "Cohomology of Sheaves").

Let $f : (X, \mathcal{O}_X) \to (Y, \mathcal{O}_Y)$ be a morphism of ringed spaces,
with associated pullback functor
$$ f^* : \mathrm{Mod}(\mathcal{O}_Y) \to \mathrm{Mod}(\mathcal{O}_X), \qquad
   f^* \mathcal{G} = f^{-1}\mathcal{G} \otimes_{f^{-1}\mathcal{O}_Y} \mathcal{O}_X, $$
extended termwise to complexes. The pullback functor is additive and right exact.

Main definitions:
* (Finite free) An $\mathcal{O}_X$-module $\mathcal{E}$ is *finite free* if
  $\mathcal{E} \cong \mathcal{O}_X^{\oplus n}$ for some $n \geq 0$.
* (Direct summand) $\mathcal{E}$ is a *direct summand* of $\mathcal{M}$ if there are
  morphisms $i : \mathcal{E} \to \mathcal{M}$, $p : \mathcal{M} \to \mathcal{E}$ with
  $p \circ i = \mathrm{id}_{\mathcal{E}}$ (a retract).
* (Strictly perfect, Def 20.46.1 / tag 08C4) A complex $\mathcal{E}^\bullet$ of
  $\mathcal{O}_X$-modules is *strictly perfect* if $\mathcal{E}^i = 0$ for all but
  finitely many $i$, and each $\mathcal{E}^i$ is a direct summand of a finite free
  $\mathcal{O}_X$-module.

Main statement: if $\mathcal{F}^\bullet$ is a strictly perfect complex of
$\mathcal{O}_Y$-modules, then $f^* \mathcal{F}^\bullet$ is a strictly perfect complex
of $\mathcal{O}_X$-modules.

## Modeling notes

We use Mathlib's actual notions of ringed spaces and sheaves of modules:

* `AlgebraicGeometry.RingedSpace` is `SheafedSpace CommRingCat`. The category
  `Mod(O_X)` of $\mathcal{O}_X$-modules is `SheafOfModules X.ringCatSheaf`, where
  `X.ringCatSheaf` is the structure sheaf of `X` regarded as a `RingCat`-valued
  sheaf (via `forget₂ CommRingCat RingCat`). This matches Mathlib's
  `AlgebraicGeometry.Scheme.Modules`.
* The pullback functor `f^* : Mod(O_Y) ⥤ Mod(O_X)` is the genuine
  `SheafOfModules.pullback` associated to the comparison ring morphism
  `O_Y ⟶ f_* O_X` extracted from `f.c`. This mirrors `Scheme.Modules.pullback`,
  but for an arbitrary morphism of ringed spaces.
* The structure sheaf `O_X` itself is the unit module `SheafOfModules.unit`, and
  the finite free module `O_X^{⊕ n}` is `SheafOfModules.free (Fin n)`.
* A complex of $\mathcal{O}_X$-modules is a `HomologicalComplex` for the cochain
  complex shape `ComplexShape.up ℤ`, and the termwise pullback is
  `(pullback f).mapHomologicalComplex _`.
-/

open CategoryTheory TopologicalSpace Limits

noncomputable section

namespace DCAG.Cohomology.StrictlyPerfectPullback

/-- The pushforward of sheaves of modules along a morphism of ringed spaces is a
right adjoint, with `pullbackPushforwardAdjunction` as the adjunction. Instance
search does not find this through the `Opens.map`/`sheafPushforwardContinuous`
layers of `ringCatSheaf`, so the adjunction supplies it here. -/
noncomputable instance pushforwardIsRightAdjoint
    {X Y : AlgebraicGeometry.RingedSpace.{0, 0}} (f : X ⟶ Y) :
    (SheafOfModules.pushforward.{0} (toRingCatSheafHom f)).IsRightAdjoint :=
  (pullbackPushforwardAdjunction f).isRightAdjoint

/-- The pullback functor `f^* : Mod(O_Y) ⥤ Mod(O_X)` is a left adjoint, by the same
adjunction; this is what makes it preserve zero morphisms, hence extend termwise to
complexes via `Functor.mapHomologicalComplex`. -/
noncomputable instance pullback_isLeftAdjoint
    {X Y : AlgebraicGeometry.RingedSpace.{0, 0}} (f : X ⟶ Y) :
    (_root_.pullback f).IsLeftAdjoint :=
  (pullbackPushforwardAdjunction f).isLeftAdjoint

/-- For any continuous map `g`, the inverse-image functor on opens `Opens.map g` is
final: each comma category `StructuredArrow U (Opens.map g)` is cofiltered (it is the
poset of opens `V` of the source with `U ≤ g⁻¹ V`, closed under binary meets and
containing the whole space), hence connected. -/
instance opensMap_final {X Y : TopCat} (g : X ⟶ Y) : (Opens.map g).Final := by
  constructor
  intro U
  have : Nonempty (StructuredArrow U (Opens.map g)) :=
    ⟨StructuredArrow.mk (Y := ⊤) (homOfLE le_top)⟩
  have : IsCofilteredOrEmpty (StructuredArrow U (Opens.map g)) :=
    ⟨fun A B => ⟨StructuredArrow.mk (Y := A.right ⊓ B.right) (homOfLE (le_inf A.hom.le B.hom.le)),
        StructuredArrow.homMk (homOfLE inf_le_left), StructuredArrow.homMk (homOfLE inf_le_right),
        trivial⟩,
      fun A _ _ _ => ⟨A, 𝟙 A, by
        congr 1; exact StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩⟩
  have : IsCofiltered (StructuredArrow U (Opens.map g)) := IsCofiltered.mk
  exact IsCofiltered.isConnected _

-- Main Definition(s)

-- Main Statement(s)

end DCAG.Cohomology.StrictlyPerfectPullback
end
