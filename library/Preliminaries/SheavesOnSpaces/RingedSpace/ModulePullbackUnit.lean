/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/RingedSpace/ModulePullbackUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Preliminaries.SheavesOfModules.ClosedImmersion.Defs
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The pullback of the structure sheaf, and the adjunction unit at the structure sheaf

Let `f : X ⟶ Y` be a morphism of ringed spaces. The transpose
`RingedSpaceModuleAdjunction.modulePullbackUnitToUnit f : f^* 𝒪_Y ⟶ 𝒪_X` of the
structure-sheaf map is *always* an isomorphism, for every morphism of ringed spaces and in
every universe. This file proves that and draws the consequence for the unit of `f^* ⊣ f_*` at
the structure sheaf:

`𝒪_Y ⟶ f_* f^* 𝒪_Y` **is** the structure-sheaf map `f^♯ : 𝒪_Y ⟶ f_* 𝒪_X`,

read through the isomorphism. This is the tensor description
`f_* f^* M ≅ M ⊗_{𝒪_Y} f_* 𝒪_X` of [Stacks Project, Tag 01R3] part (1) in the one case
`M = 𝒪_Y`, where the tensor product is the right-hand factor and the comparison is pinned on
generators: the unit sends a section `a` of `𝒪_Y` to `f^♯(a)`, that is, to `a ⊗ 1`.

Only `AlgebraicGeometry.RingedSpace.isIso_modulePullbackUnitToUnit_ofRestrict` — the same
statement for the open immersion `ι_U : X|_U ⟶ X` — was available before, and it was proved
there from the explicit description of restriction. The proof here is independent of that and
applies to every `f`: Mathlib's `CategoryTheory.SheafOfModules.pullbackObjUnitToUnit` is an
isomorphism as soon as the functor of sites is final, and `TopologicalSpace.Opens.map g` is
final for a trivial reason — the top open is a terminal object of every structured-arrow
category over it.

## Main results

* `TopologicalSpace.Opens.map_final`: `TopologicalSpace.Opens.map g` is a final functor.
* `RingedSpaceModuleAdjunction.isIso_modulePullbackUnitToUnit`: `f^* 𝒪_Y ≅ 𝒪_X` for
  every morphism of ringed spaces, as an instance.
* `RingedSpaceModuleAdjunction.modulePullbackUnitIso` is that isomorphism, pinned by
  `RingedSpaceModuleAdjunction.modulePullbackUnitIso_hom` and, through the hom-set
  bijection, by
  `RingedSpaceModuleAdjunction.homEquiv_modulePullbackUnitToUnit`.
* `RingedSpaceModuleAdjunction.unit_app_unit`: **the generator formula.** The unit of
  `f^* ⊣ f_*` at `𝒪_Y` is the structure-sheaf map followed by `f_*` of the inverse of
  `modulePullbackUnitIso`. Equivalently
  `RingedSpaceModuleAdjunction.unit_app_unit_comp_modulePushforward_map`, which has no
  inverse in it.

## Implementation notes

The finality of `TopologicalSpace.Opens.map g` is *not* an instance of
`CategoryTheory.Functor.final_of_isRightAdjoint`: `TopologicalSpace.Opens.map g` has a right
adjoint, not a left one, so that route would prove it initial. What makes it final is that
`V = ⊤` is a terminal object of `CategoryTheory.StructuredArrow U (Opens.map g)`, since
`U ≤ g⁻¹ ⊤` always and the morphisms of a poset are unique.

No tensor product of sheaves of modules is used, or needed, for the case `M = 𝒪_Y`: the
right-hand side of the tensor formula is then `𝒪_Y ⊗_{𝒪_Y} f_* 𝒪_X = f_* 𝒪_X`, and the
content is the identification of the unit with `f^♯`.

## References

* [Stacks Project, Tag 0096](https://stacks.math.columbia.edu/tag/0096)
* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace TopologicalSpace.Opens

/-- **The inverse-image functor on opens is final.** For a continuous map `g : X ⟶ Y` and an
open `U` of `X`, the category of opens `V` of `Y` with `U ≤ g⁻¹ V` has the terminal object
`V = ⊤`, so it is connected. -/
instance map_final {X Y : TopCat.{u}} (g : X ⟶ Y) : (Opens.map g).Final where
  out U := by
    let t : StructuredArrow U (Opens.map g) := StructuredArrow.mk (Y := ⊤) (homOfLE le_top)
    have h : ∀ A : StructuredArrow U (Opens.map g), A ⟶ t := fun _ =>
      StructuredArrow.homMk (homOfLE le_top) (Subsingleton.elim _ _)
    have : Nonempty (StructuredArrow U (Opens.map g)) := ⟨t⟩
    exact zigzag_isConnected fun A B => (Zigzag.of_hom (h A)).trans (Zigzag.of_inv (h B))

end TopologicalSpace.Opens

namespace RingedSpaceModuleAdjunction

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- **`f^* 𝒪_Y ≅ 𝒪_X` for every morphism of ringed spaces.** The transpose of the
structure-sheaf map is an isomorphism.

This generalises `AlgebraicGeometry.RingedSpace.isIso_modulePullbackUnitToUnit_ofRestrict`,
which is the case of the open immersion `ι_U`, to an arbitrary morphism; the proof is
different, and uses no description of the sections of a pullback. By
`CategoryTheory.SheafOfModules.pullbackObjUnitToUnit` it suffices that the functor of sites
`TopologicalSpace.Opens.map f.hom.base` be final, which is
`TopologicalSpace.Opens.map_final`. -/
@[sga "4 IV 13.4" "special case"]
instance isIso_modulePullbackUnitToUnit : IsIso (modulePullbackUnitToUnit f) :=
  inferInstanceAs (IsIso (SheafOfModules.pullbackObjUnitToUnit (structureSheafHom f)))

/-- **`f^* 𝒪_Y ≅ 𝒪_X`**, as an isomorphism. Pinned by
`RingedSpaceModuleAdjunction.modulePullbackUnitIso_hom`, and through the hom-set
bijection of `f^* ⊣ f_*` by
`RingedSpaceModuleAdjunction.homEquiv_modulePullbackUnitToUnit`: its transpose is the
structure-sheaf map. -/
noncomputable def modulePullbackUnitIso :
    (modulePullback f).obj (SheafOfModules.unit (structureSheafRing Y)) ≅
      SheafOfModules.unit (structureSheafRing X) :=
  asIso (modulePullbackUnitToUnit f)

/-- The forward direction of `RingedSpaceModuleAdjunction.modulePullbackUnitIso` is the
transpose of the structure-sheaf map. -/
@[simp]
theorem modulePullbackUnitIso_hom :
    (modulePullbackUnitIso f).hom = modulePullbackUnitToUnit f :=
  rfl

/-- **The generator formula for the unit at the structure sheaf, without an inverse.** The unit
of `f^* ⊣ f_*` at `𝒪_Y`, followed by `f_*` of the identification `f^* 𝒪_Y ≅ 𝒪_X`, is the
structure-sheaf map `f^♯`.

On sections this says that the unit sends `a ∈ 𝒪_Y(V)` to `f^♯(a)`, which is the image of
`a ⊗ 1` under the tensor description `f_* f^* 𝒪_Y ≅ 𝒪_Y ⊗_{𝒪_Y} f_* 𝒪_X = f_* 𝒪_X`. It is
`RingedSpaceModuleAdjunction.homEquiv_modulePullbackUnitToUnit` with the hom-set
bijection written out. -/
theorem unit_app_unit_comp_modulePushforward_map :
    (modulePullbackPushforwardAdjunction f).unit.app (SheafOfModules.unit (structureSheafRing Y)) ≫
        (modulePushforward f).map (modulePullbackUnitToUnit f) =
      structureSheafModuleHom f :=
  homEquiv_modulePullbackUnitToUnit f

/-- **The generator formula for the unit at the structure sheaf.** The unit of `f^* ⊣ f_*` at
`𝒪_Y` is the structure-sheaf map read through `f_*` of the inverse of
`RingedSpaceModuleAdjunction.modulePullbackUnitIso`. -/
theorem unit_app_unit :
    (modulePullbackPushforwardAdjunction f).unit.app (SheafOfModules.unit (structureSheafRing Y)) =
      structureSheafModuleHom f ≫
        (modulePushforward f).map (modulePullbackUnitIso f).inv := by
  rw [← unit_app_unit_comp_modulePushforward_map f, Category.assoc, ← Functor.map_comp,
    modulePullbackUnitIso, asIso_inv, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).symm

end RingedSpaceModuleAdjunction

end
