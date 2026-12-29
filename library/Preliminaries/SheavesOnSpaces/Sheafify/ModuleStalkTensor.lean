/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Sheafify/ModuleStalkTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.Sheafify
public import Preliminaries.Tags.StacksAttribute

/-!
# Stalks of a change-of-rings tensor product

Let `X` be a topological space, `α : O ⟶ O'` a morphism of presheaves (resp. sheaves) of
commutative rings on `X`, and `F` a presheaf (resp. sheaf) of `O`-modules.

The stalk at `x` of the change-of-rings tensor product presheaf `F ⊗_{p,O} O'` (Stacks Tag 006P)
is `F_x ⊗_{O_x} O'_x` (Stacks Tag 007K, Lemma 6.20.2); no sheaf condition is needed. For `O, O'`
sheaves of commutative rings and `F` a sheaf of `O`-modules, the same holds for the tensor product
sheaf `F ⊗_O O'`, the sheafification of `F ⊗_{p,O} O'`, a sheaf of `O'`-modules (Stacks Tag 0089):
`F_x ⊗_{O_x} O'_x ≅ (F ⊗_O O')_x` (Stacks Tag 008B, Lemma 6.20.3).

## Implementation notes

The Stacks Project writes `=` for these canonical identifications, which are formalized here as
`O'_x`-linear equivalences `≃ₗ`. The tags write `F ⊗_O O'` with the algebra on the right, whereas
Mathlib's canonical module structure is on `A ⊗[R] M` with the algebra on the left; so
`rightTensorModule` supplies the `A`-module structure on `M ⊗[R] A` given by
`a • (m ⊗ b) = m ⊗ (a * b)`, while the tensor presheaf itself is built in the equivalent
orientation `U ↦ O'(U) ⊗_{O(U)} F(U)`. The resulting use of `TensorProduct.comm` is absorbed into
the comparison isomorphisms, whose stated orientation is the tags'.

**Universes.** Outside the `RightModule` section (which is plain algebra and is polymorphic
in three independent universes) everything is stated at a single universe `u` carrying the
space, the rings and the module sections together.  That single universe is forced, not
chosen: Mathlib's module structure on a stalk (`PresheafOfModules.germ_smul`,
`PresheafOfModules.germ_ringCat_smul`) is stated for
`{X : TopCat.{u}} {R : X.Presheaf RingCat.{u}} (M : PresheafOfModules.{u} R)`, the filtered
colimit computing the stalk being indexed by the opens of `X` and taken in `Ab.{u}`.  The
`CommRingCat`, `RingCat`, `Ab`, `PresheafOfModules` and `SheafOfModules` arguments must be
written `.{u}`: left implicit they default to `0` and silently collapse every universe in the
statement.  This includes the `forget₂ CommRingCat.{u} RingCat.{u}` in `ringPresheaf` and
`ringSheaf`, where the bare spelling pins the whole file at `0`.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory TopCat TensorProduct

universe u

namespace DCAG.Sheafify.ModuleStalkTensor

/-! ## The right-factor module structure on `M ⊗[R] A`

Mathlib only provides a canonical `A`-module structure on `A ⊗[R] M` (algebra on the left).
Here `A` acts on `M ⊗[R] A` through the right factor, by `a • (m ⊗ b) = m ⊗ (a * b)`. -/

section RightModule

variable (R A M : Type*) [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]

/-- The right-factor scalar multiplication of `A` on `M ⊗[R] A`:
`a • x = (id_M ⊗ (· * a)) x`. -/
@[reducible] noncomputable def rSMul : SMul A (TensorProduct R M A) where
  smul a x := LinearMap.lTensor M (LinearMap.mulLeft R a) x

end RightModule

/-- The presheaf of (not necessarily commutative) rings (`RingCat`-valued) underlying a presheaf
of commutative rings, obtained by composing with the forgetful functor `CommRingCat ⥤ RingCat`. -/
abbrev ringPresheaf {X : TopCat.{u}} (O : TopCat.Presheaf CommRingCat.{u} X) :
    (TopologicalSpace.Opens X)ᵒᵖ ⥤ RingCat.{u} :=
  O ⋙ forget₂ CommRingCat.{u} RingCat.{u}

section Statements

variable {X : TopCat.{u}}
variable (O O' : TopCat.Presheaf CommRingCat.{u} X) (α : O ⟶ O')
  (F : PresheafOfModules.{u} (ringPresheaf O)) (x : X)

/-! ### The presheaf comparison isomorphism (Stacks Tag 007K)

The `O'_x`-linear equivalence `F_x ⊗_{O_x} O'_x ≃ₗ (F ⊗_{p,O} O')_x`: filtered colimits commute
with tensor products of modules. -/

/-- A morphism `φ : M ⟶ N` of presheaves of `O'`-modules induces an `O'.stalk x`-linear map on
the `Ab`-stalks of the underlying presheaves, with underlying additive map
`(stalkFunctor Ab.{u} x).map φ.presheaf`. -/
@[ega "0 3.1.6" "special case"]
noncomputable def stalkLinearMapOfHom
    {M N : PresheafOfModules.{u} (ringPresheaf O')}
    (φ : M ⟶ N) :
    (TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x)
      →ₗ[O'.stalk x] (TopCat.Presheaf.stalk (C := Ab.{u}) N.presheaf x) where
  toFun := (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map
    ((PresheafOfModules.toPresheaf _).map φ)))
  map_add' a b := map_add _ a b
  map_smul' r m := by
    obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.presheaf m
    obtain ⟨V, hV, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq O' r
    simp only [RingHom.id_apply]
    set W : TopologicalSpace.Opens X := U ⊓ V with hWdef
    have hW : x ∈ W := ⟨hU, hV⟩
    set iU : W ⟶ U := homOfLE inf_le_left with hiU
    set iV : W ⟶ V := homOfLE inf_le_right with hiV
    rw [← TopCat.Presheaf.germ_res_apply M.presheaf iU x hW s,
        ← TopCat.Presheaf.germ_res_apply O' iV x hW t]
    rw [← PresheafOfModules.germ_smul (R := O') M x W hW
          (O'.map iV.op t) (M.presheaf.map iU.op s)]
    erw [TopCat.Presheaf.stalkFunctor_map_germ_apply W x hW
          ((PresheafOfModules.toPresheaf _).map φ)]
    erw [TopCat.Presheaf.stalkFunctor_map_germ_apply W x hW
          ((PresheafOfModules.toPresheaf _).map φ) (M.presheaf.map iU.op s)]
    erw [PresheafOfModules.toPresheaf_map_app_apply φ (Opposite.op W),
        PresheafOfModules.toPresheaf_map_app_apply φ (Opposite.op W),
        map_smul (φ.app (Opposite.op W)).hom ((ringPresheaf O').map iV.op t)
          (M.presheaf.map iU.op s)]
    erw [PresheafOfModules.germ_smul (R := O') N x W hW
          (O'.map iV.op t)
          ((φ.app (Opposite.op W)).hom (M.presheaf.map iU.op s))]
    rw [TopCat.Presheaf.germ_res_apply O' iV x hW t]
    rfl

end Statements

/-! ## Specialisation to sheaves (Stacks Tag 008B)

Here `O, O'` are sheaves of commutative rings and `F` is a sheaf of `O`-modules, and the presheaf
constructions are applied to the underlying presheaf data. -/

end DCAG.Sheafify.ModuleStalkTensor
