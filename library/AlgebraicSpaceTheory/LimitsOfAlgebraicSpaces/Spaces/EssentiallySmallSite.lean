/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteTypeQuasicoherentSubobjects.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: split in two; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Whiskering
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Modules on an essentially small site
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace SheafOfModules

/-- The sheaves of modules over a sheaf of rings on an essentially small site form a
Grothendieck abelian category at the universe of the small model.

Mathlib's instance is stated for a site which is small on the nose; this transports it along
the equivalence with the small model, which carries the topology to its induced topology and
the sheaves of modules to the sheaves of modules over the pushforward ring sheaf.

The three universes are independent: `C` lives in `Type v` with `Category.{w} C`, while the
ring sheaf, the modules and the Grothendieck axioms are all at the small model's universe `u`.
That is what makes this usable at the small étale site of an algebraic space, whose objects
live in `Type (u + 1)` while its structure sheaf is `CommRingCat.{u}`-valued.

This is the `SheafOfModules` analogue of, and not to be confused with, Mathlib's
`CategoryTheory.Sheaf.isGrothendieckAbelian_of_essentiallySmall`, which is about `Sheaf J A`
for an abelian coefficient category `A`.  The two share a bare name. -/
@[sga "4 II 6.7" "special case"]
theorem isGrothendieckAbelian_of_essentiallySmall {C : Type v} [Category.{w} C]
    [EssentiallySmall.{u} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] :
    IsGrothendieckAbelian.{u} (SheafOfModules.{u} R) := by
  let e := (equivSmallModel.{u} C).symm
  let K := e.functor.inducedTopology J
  have : e.inverse.IsDenseSubsite J K :=
    inferInstanceAs (e.symm.functor.IsDenseSubsite J (e.symm.inverse.inducedTopology J))
  let T := (e.functor.sheafPushforwardContinuous RingCat.{u} K J).obj R
  let φ : T ⟶ (e.functor.sheafPushforwardContinuous RingCat.{u} K J).obj R := 𝟙 T
  let ψ : R ⟶ (e.inverse.sheafPushforwardContinuous RingCat.{u} J K).obj T :=
    ⟨Functor.whiskerRight (NatTrans.op e.counit) R.obj⟩
  let E := SheafOfModules.pushforwardPushforwardEquivalence.{u} e φ ψ
    (by
      change _ = _ ≫ 𝟙 _
      exact (Category.comp_id _).symm) (by
      ext U : 2
      dsimp [φ, ψ, T]
      simp only [Category.id_comp]
      change R.obj.map (e.counit.app (e.functor.obj U.unop)).op ≫
        R.obj.map (e.functor.map (e.unit.app U.unop)).op = 𝟙 _
      rw [← R.obj.map_comp, ← op_comp]
      exact (congrArg (fun f => R.obj.map f.op)
        (e.functor_unit_comp U.unop)).trans (R.obj.map_id _))
  exact IsGrothendieckAbelian.of_equivalence E.symm

end SheafOfModules

end
