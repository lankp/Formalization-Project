/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/InternalHomFreeBaseCase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomVariance
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsKernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomRestriction
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The internal Hom out of a finite free `𝒪_F`-module on an algebraic space

Clause (6) of Stacks 03M1 asserts that the internal Hom `𝓗om_{𝒪_F}(G, G')` of two quasi-coherent
`𝒪_F`-modules on an algebraic space `F` is quasi-coherent when `G` is of finite presentation.
`StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentInternalHom` supplies the **inductive step**
of the source proof: the base change criterion of Descent, Proposition 03DX(2) for
`𝓗om_{𝒪_F}(G, G')` follows, unconditionally, from the criterion for the internal Homs out of the
two modules of a presentation `Q ⟶ P ⟶ G ⟶ 0`.

This file supplies the **base case**, which is what that reduction leaves open: the internal Hom
out of a *finite* coproduct of copies of the structure sheaf is cartesian on affine charts as
soon as the second variable is.  The proof is the composite of three steps:

* `𝓗om_{𝒪_F}(𝒪_F, N) ≅ N` — the internal Hom out of one copy of the structure sheaf is the module
  itself (`AlgebraicGeometry.Space.smallEtaleUnitCoevalIso`);
* `𝓗om_{𝒪_F}(∐_{i ∈ Fin n} 𝒪_F, N)` is a product of `n` copies of `𝓗om_{𝒪_F}(𝒪_F, N)` on the
  sections over every étale chart
  (`AlgebraicGeometry.Space.bijective_smallEtaleInternalHomMapLeft_pi_app`), because restriction to
  a slice of the small étale site preserves the coproduct (Stacks 03EJ);
* a module which is, on sections over every chart, a *finite* product of copies of a module
  cartesian on affine charts is itself cartesian on affine charts
  (`AlgebraicGeometry.Space.isCartesianOnAffineCharts_of_bijective_pi`).

**Where the finite-presentation hypothesis of the source enters, and it enters only here:** base
change along a flat ring map commutes with a *finite* product unconditionally, by Mathlib's
`TensorProduct.piRight`, but with an infinite one only under further hypotheses.  The third step
above is false for an arbitrary index type and is stated for finite index types only.

## Main definitions

* `DCAG.SheafOfModules.sectionsOverEquivFreeUniverse`: the global sections of the restriction of
  a sheaf of modules to a slice of the site are its sections over the object restricted to, at a
  free module universe.
* `DCAG.SheafOfModules.uliftUnitHomEquiv`: morphisms out of the universe lift of the free module
  of rank one are the global sections, `(uliftForPresentation (unit R) ⟶ M) ≃ M.sections`, at an
  arbitrary site and any module universe containing that of the coefficient rings.

## Implementation notes

**No `@[stacks 03M1]` attribute is carried, and clause (6) is not closed by this file even
together with the inductive step.**  Stacks 03M1 has six parts and none of them is proved in
either tree; what is now available for clause (6) is the implication "`N` cartesian on affine
charts ⟹ `𝓗om_{𝒪_F}(G, N)` cartesian on affine charts for `G` with a *global* presentation by
finite free modules", whereas the finite-presentation hypothesis of the source is *local*.
Closing the gap needs the whole reduction transplanted to the slice sites, and quasi-coherence
itself needs Descent, Proposition 03DX(2), which is carried as the hypothesis `h03DX` in
`AlgebraicGeometry.Space.isQuasicoherentOnSite_smallEtaleInternalHom_of_isCartesian`.  The same
convention — a reduction carries no tag — is used by
`StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentInternalHom`.

Two facts about module universes.

* `DCAG.SheafOfModules.sectionsOverEquivFreeUniverse` and
  `AlgebraicGeometry.Space.isCartesianOnAffineCharts_of_bijective_pi` are at a **free** module
  universe, and the latter at a free index universe too; nothing in them needs sheafification, a
  colimit or a limit.  `DCAG.SheafOfModules.uliftUnitHomEquiv` and
  `DCAG.SheafOfModules.uliftUnitOverHomEquiv` are at `max t r`, that is at any module universe
  containing the universe of the coefficient rings, which is forced by the universe lift itself
  and is not an artifact.
* The statements about the internal Hom are at the module universe `max (u + 1) m`, as in
  `StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentInternalHom`.  For
  `AlgebraicGeometry.Space.bijective_smallEtaleInternalHomMapLeft_pi_app` the binding declaration
  is again `DCAG.SheafOfModules.overFunctor_preservesColimits` (Stacks 03EJ), which is stated
  only at module universes of the shape `max u v w t`, that is `max (u + 1) t` at the small étale
  ringed site; relaxing that one universe would move those statements to a free `m` too.  For
  `AlgebraicGeometry.Space.smallEtaleUnitCoeval` the pin is **intrinsic and not an artifact**: the
  universe lift `SheafOfModules.uliftForPresentation` to `t` of the free module of rank one lands
  in module universe `max t u`, while the internal Hom out of it lands in `max (u + 1) t`, so the
  two are the same module category only when `t` already contains `u + 1`.

`DCAG.SheafOfModules.uliftUnitOverHomEquiv` is built from
`DCAG.SheafOfModules.uliftUnitHomEquiv` at the slice site together with
`DCAG.SheafOfModules.sectionsOverEquivFreeUniverse`, a copy of
`DCAG.SheafOfModules.FiniteTypeKernel.sectionsOverEquiv` of
`Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel`, whose statement and proof are
universe-free but whose binder pins the module universe to the universe of the coefficient rings.
The copy carries a different name in a different namespace, so the two cannot clash, and it
should be deleted as soon as that universe is relaxed in place.

The three section-level computations are driven by
`DCAG.SheafOfModules.uliftUnitOverHomEquiv_symm_app`, which holds by `rfl`: the morphism
attached to a section `x` sends a local section `y` of the structure sheaf to `y · x`.  Scalar
multiplication on the internal Hom is postcomposition with multiplication on the target
(Stacks 03EM), so linearity of that assignment is the commutativity of the structure sheaf,
`DCAG.PresheafOfModules.InternalHom.multEndo_smul_comm`, and naturality is the restriction law
of `N` — `CategoryTheory.Over.map` does not move the left leg of a slice object, which is why no
transport appears.

## References

* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03EJ](https://stacks.math.columbia.edu/tag/03EJ)
* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
* [Stacks Project, Tag 0GMY](https://stacks.math.columbia.edu/tag/0GMY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.PresheafOfModules.InternalHom

universe w u v r t m

namespace DCAG.SheafOfModules

open _root_.SheafOfModules

section UliftUnit

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- Global sections of the restriction of `M` to the slice site over `V` are the sections of `M`
over `V`.

This is `DCAG.SheafOfModules.FiniteTypeKernel.sectionsOverEquiv` of
`Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel`, whose statement and proof are
the same token for token, with the module universe of its binder — which is pinned there to the
universe of the coefficient rings — left free.  It carries a different name in a different
namespace, so the two cannot clash, and it should be deleted as soon as that universe is relaxed
in place.  It is not `private`, although nothing outside this file uses it, because the module
system forbids an exposed definition from mentioning a private one. -/
noncomputable def sectionsOverEquivFreeUniverse (M : _root_.SheafOfModules.{m} R)
    (V : C) : (M.over V).sections ≃ M.val.obj (op V) where
  toFun s := s.val (op (Over.mk (𝟙 V)))
  invFun x := PresheafOfModules.sectionsMk (M := (M.over V).val)
    (fun Z => M.val.map (Z.unop.hom.op) x) fun {Z Z'} g => by
      change M.val.map (g.unop.left.op) (M.val.map (Z.unop.hom.op) x) = _
      rw [← PresheafOfModules.map_comp_apply, ← op_comp, Over.w]
  left_inv s := by
    ext Z
    change M.val.map (Z.unop.hom.op) (s.val (op (Over.mk (𝟙 V)))) = _
    exact s.property ((Over.homMk Z.unop.hom (by simp) : Z.unop ⟶ Over.mk (𝟙 V))).op
  right_inv x := by
    change M.val.map ((𝟙 V).op) x = x
    rw [op_id, M.val.map_id]
    rfl

/-- **Morphisms out of the universe lift of the free module of rank one are the global
sections.**  For a sheaf of rings `R` on a site and a sheaf of `R`-modules `M` whose module
universe is a universe lift of that of `R`,

`(SheafOfModules.uliftForPresentation (SheafOfModules.unit R) ⟶ M) ≃ M.sections`.

A morphism out of the lift is determined by the image of the lift of `1`, because the sections
of the lift over an object `X` are the free `R(X)`-module on the lift of `1`, and the
compatibility of that image with restriction is exactly the condition for a global section.

This is `SheafOfModules.unitHomEquiv` of Mathlib with the universe lift inserted.  That
declaration cannot be used where a presentation is taken: it pins the module universe of `M` to
the universe of the coefficient rings, whereas `SheafOfModules.HasGlobalPresentation` lifts the
free modules into the common universe `max u v r m` first.  The equivalence is stated for
morphisms of the underlying *presheaves* of modules, which is the form in which the sections of
the internal Hom presheaf of Stacks 03EM appear; no sheaf condition is used. -/
noncomputable def uliftUnitHomEquiv (M : _root_.SheafOfModules.{max t r} R) :
    ((uliftForPresentation.{u, v, r, r, t} (unit R)).val ⟶ M.val) ≃ M.sections where
  toFun φ := PresheafOfModules.sectionsMk
    (fun X => φ.app X (ULift.up (1 : (R.obj.obj X : Type r))))
    (fun {X Y} f => by
      rw [← PresheafOfModules.naturality_apply φ f
        (ULift.up (1 : (R.obj.obj X : Type r)))]
      congr 1
      exact ULift.ext ((R.obj.map f).hom.map_one))
  invFun s := PresheafOfModules.Hom.mk
    (fun X => ModuleCat.ofHom
      { toFun := fun y => (ULift.down y : (R.obj.obj X : Type r)) • s.eval X
        map_add' := fun y y' => add_smul (ULift.down y : (R.obj.obj X : Type r))
          (ULift.down y' : (R.obj.obj X : Type r)) (s.eval X)
        map_smul' := fun a y => mul_smul a (ULift.down y : (R.obj.obj X : Type r)) (s.eval X) })
    (fun {X Y} f => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      change ((R.obj.map f).hom (ULift.down y : (R.obj.obj X : Type r))) • s.eval Y =
        M.val.map f ((ULift.down y : (R.obj.obj X : Type r)) • s.eval X)
      rw [PresheafOfModules.map_smul, PresheafOfModules.sections_property]
      rfl)
  left_inv φ := by
    apply PresheafOfModules.hom_ext
    intro X
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    change (ULift.down y : (R.obj.obj X : Type r)) •
        φ.app X (ULift.up (1 : (R.obj.obj X : Type r))) = φ.app X y
    have hy : (ULift.down y : (R.obj.obj X : Type r)) •
        (ULift.up (1 : (R.obj.obj X : Type r)) :
          ((uliftForPresentation.{u, v, r, r, t} (unit R)).val.obj X : Type (max t r))) = y :=
      ULift.ext (mul_one (ULift.down y : (R.obj.obj X : Type r)))
    exact (((φ.app X).hom.map_smul _ _).symm).trans (congrArg (fun z => φ.app X z) hy)
  right_inv s := by
    apply PresheafOfModules.sections_ext
    intro X
    change (1 : (R.obj.obj X : Type r)) • s.eval X = s.eval X
    exact one_smul _ _

end UliftUnit

end DCAG.SheafOfModules

end
