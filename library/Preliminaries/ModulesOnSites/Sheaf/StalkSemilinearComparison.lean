/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/StalkSemilinearComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.FlatStalk

/-!
# Semilinear comparison of the fibre of a presheaf of modules with a module stalk

Let `(C, J)` be a site, `Φ` a point of it, `O` a sheaf of commutative rings on `C` and `M` a
sheaf of `O`-modules. Let `R` be a commutative ring identified with the stalk `O_Φ` by a ring
isomorphism `e`, let `P` be a presheaf of `R`-modules, and let `τ : P ⟶ M` be a morphism of
presheaves of abelian groups which is semilinear over a family of ring maps `R → O(U)` whose
germs are `e`, and which the fibre functor at `Φ` inverts. This file identifies the fibre of `P`
at `Φ` with the stalk of `M` at `Φ`, as `R`-modules after restriction of scalars along `e`.

The identification is pinned down by its effect on germs: a section of `P` over a neighbourhood
of `Φ` goes to the germ of its image under `τ`. That formula is what makes the identification
natural in the triple `(P, M, τ)`, and naturality is what upgrades it from a comparison of
objects to a comparison of functors at use sites.

## Main results

* `DCAG.moduleStalkGerm_naturality` : the germ maps into a module stalk are natural in the
  sheaf of modules.

## Implementation notes

The fibre of `P` is taken in `ModuleCat R` by Mathlib's `presheafFiber`, not by
`DCAG.presheafModuleFiber`: the ring `R` is constant, so no module structure over a filtered
colimit of rings is involved on that side. On the other side the module stalk is
`DCAG.moduleStalk`, whose underlying abelian group is the fibre of the underlying presheaf of
abelian groups on the nose, by `DCAG.presheafModuleFiberCompForget₂`. The only comparison that
has to be constructed is therefore the one expressing that the forgetful functor
`ModuleCat R ⥤ AddCommGrpCat` commutes with the colimit defining the fibre.

## References

* [Stacks Project, Tag 04EQ](https://stacks.math.columbia.edu/tag/04EQ)
* [Stacks Project, Tag 05VB](https://stacks.math.columbia.edu/tag/05VB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe z v u rr

namespace DCAG

variable {C : Type u} [Category.{v} C] [LocallySmall.{z} C]
  {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{z} RingCat.{z})]
  (Φ : J.Point.{z}) (O : Sheaf J CommRingCat.{z})

/-! ### The fibre and sheafification functors preserve zero morphisms -/

section ZeroMorphisms

universe uA vA

/-- The fibre functor at a point of a site preserves zero morphisms: each leg of the colimit
cocone defining the fibre composes to zero with the induced map. -/
instance presheafFiber_preservesZeroMorphisms (Φ : J.Point.{z}) {A : Type uA} [Category.{vA} A]
    [HasZeroMorphisms A] [HasColimitsOfSize.{z, z} A] :
    (Φ.presheafFiber (A := A)).PreservesZeroMorphisms where
  map_zero P Q := by
    apply Φ.presheafFiber_hom_ext
    intro U x
    rw [Φ.toPresheafFiber_naturality]
    simp

variable {R₀ : Cᵒᵖ ⥤ RingCat.{z}} {R : Sheaf J RingCat.{z}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{z}] [HasWeakSheafify J AddCommGrpCat.{z}]

/-- Sheafification of presheaves of modules along `α`, followed by passage to the underlying
presheaf of abelian groups, preserves zero morphisms. -/
instance sheafificationCompForgetCompToPresheaf_preservesZeroMorphisms :
    (PresheafOfModules.sheafification.{z} α ⋙ SheafOfModules.forget R ⋙
      PresheafOfModules.toPresheaf R.obj).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_iso
    (PresheafOfModules.sheafificationCompForgetCompToPresheaf α).symm

/-- Sheafification of presheaves of modules along a locally bijective morphism of presheaves of
rings preserves zero morphisms: it does so on underlying presheaves of abelian groups, where it
is sheafification of presheaves. -/
instance sheafification_preservesZeroMorphisms :
    (PresheafOfModules.sheafification.{z} α).PreservesZeroMorphisms where
  map_zero M N :=
    (SheafOfModules.forget R ⋙ PresheafOfModules.toPresheaf R.obj).map_injective
      (((PresheafOfModules.sheafification.{z} α ⋙ SheafOfModules.forget R ⋙
          PresheafOfModules.toPresheaf R.obj).map_zero M N).trans
        ((SheafOfModules.forget R ⋙ PresheafOfModules.toPresheaf R.obj).map_zero _ _).symm)

end ZeroMorphisms

/-! ### Naturality of the germ maps -/

/-- The germ maps into the stalk of a sheaf of modules are natural in the sheaf of modules. -/
lemma moduleStalkGerm_naturality
    {M M' : SheafOfModules.{z} (commRingSheafToRingSheaf O)} (g : M ⟶ M')
    (U : C) (x : Φ.fiber.obj U) (m : M.val.obj (op U)) :
    (sheafModuleFiberOfCommRing Φ O).map g (moduleStalkGerm Φ O M U x m) =
      moduleStalkGerm Φ O M' U x (g.val.app (op U) m) :=
  toPresheafModuleFiber_naturality Φ g.val U x m

end DCAG

end
