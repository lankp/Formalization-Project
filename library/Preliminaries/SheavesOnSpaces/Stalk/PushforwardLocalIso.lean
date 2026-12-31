/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Stalk/PushforwardLocalIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.Stalks
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The stalk of a direct image at a point

Let `f : X ⟶ Y` be a continuous map and `x` a point of `X` such that every open neighbourhood of
`x` contains the preimage of an open neighbourhood of `f(x)`.

## Main results

* `TopCat.Presheaf.initial_openNhds_map`: the functor `V ↦ f⁻¹(V)` from the open neighbourhoods of
  `f(x)` to those of `x` is initial.
* `TopCat.Presheaf.isIso_stalkPushforward_of_exists_preimage_le`: the canonical morphism
  `(f_* F)_{f(x)} ⟶ F_x` is an isomorphism for every presheaf `F`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open TopologicalSpace Opposite

universe v u

variable {C : Type u} [Category.{v} C] [HasColimits.{v} C]
variable {X Y : TopCat.{v}}

namespace TopCat.Presheaf

/-- The largest open subset of `Y` with preimage in `W`. -/
def preimageLeSup (f : X ⟶ Y) (W : Opens X) : Opens Y :=
  sSup {V : Opens Y | (Opens.map f).obj V ≤ W}

/-- The preimage of `preimageLeSup f W` is contained in `W`. -/
theorem preimage_preimageLeSup_le (f : X ⟶ Y) (W : Opens X) :
    (Opens.map f).obj (preimageLeSup f W) ≤ W := by
  intro a ha
  obtain ⟨V, hV, haV⟩ := Opens.mem_sSup.1 ha
  exact hV haV

/-- An open subset of `Y` with preimage in `W` is contained in `preimageLeSup f W`. -/
theorem le_preimageLeSup (f : X ⟶ Y) {V : Opens Y} {W : Opens X}
    (h : (Opens.map f).obj V ≤ W) : V ≤ preimageLeSup f W :=
  le_sSup h

/-- The open subset `preimageLeSup f W` is monotone in `W`. -/
theorem preimageLeSup_mono (f : X ⟶ Y) {W W' : Opens X} (h : W ≤ W') :
    preimageLeSup f W ≤ preimageLeSup f W' :=
  sSup_le_sSup fun _ hV ↦ hV.trans h

/-- The functor `W ↦ preimageLeSup f W` from the open neighbourhoods of `x` to those of `f(x)`. -/
def openNhdsMapRightAdjoint (f : X ⟶ Y) (x : X)
    (h : ∀ W : Opens X, x ∈ W → ∃ V : Opens Y, f x ∈ V ∧ (Opens.map f).obj V ≤ W) :
    OpenNhds x ⥤ OpenNhds (f x) where
  obj W := ⟨preimageLeSup f W.1, by
    obtain ⟨V, hV, hVW⟩ := h W.1 W.2
    exact le_preimageLeSup f hVW hV⟩
  map {W W'} i := homOfLE (preimageLeSup_mono f (leOfHom i))

/-- The functor `V ↦ f⁻¹(V)` from the open neighbourhoods of `f(x)` to those of `x` is left adjoint
to `W ↦ preimageLeSup f W`. -/
def openNhdsMapAdjunction (f : X ⟶ Y) (x : X)
    (h : ∀ W : Opens X, x ∈ W → ∃ V : Opens Y, f x ∈ V ∧ (Opens.map f).obj V ≤ W) :
    OpenNhds.map f x ⊣ openNhdsMapRightAdjoint f x h where
  unit := { app := fun V ↦ homOfLE (le_preimageLeSup f le_rfl) }
  counit := { app := fun W ↦ homOfLE (preimage_preimageLeSup_le f W.1) }

/-- If every open neighbourhood of `x` contains the preimage of an open neighbourhood of `f(x)`,
then the functor `V ↦ f⁻¹(V)` from the open neighbourhoods of `f(x)` to those of `x` is initial. -/
theorem initial_openNhds_map (f : X ⟶ Y) (x : X)
    (h : ∀ W : Opens X, x ∈ W → ∃ V : Opens Y, f x ∈ V ∧ (Opens.map f).obj V ≤ W) :
    (OpenNhds.map f x).Initial :=
  initial_of_adjunction (openNhdsMapAdjunction f x h)

/-- If every open neighbourhood of `x` contains the preimage of an open neighbourhood of `f(x)`,
then `(f_* F)_{f(x)} ⟶ F_x` is an isomorphism for every presheaf `F`. -/
@[ega "0 3.4.5" "more general"]
theorem isIso_stalkPushforward_of_exists_preimage_le (f : X ⟶ Y) (F : X.Presheaf C) (x : X)
    (h : ∀ W : Opens X, x ∈ W → ∃ V : Opens Y, f x ∈ V ∧ (Opens.map f).obj V ≤ W) :
    IsIso (F.stalkPushforward C f x) := by
  have := initial_openNhds_map f x h
  convert!
    (Functor.Final.colimitIso (OpenNhds.map f x).op ((OpenNhds.inclusion x).op ⋙ F)).isIso_hom
  refine stalk_hom_ext _ fun U hU ↦ (stalkPushforward_germ _ f F _ x hU).trans ?_
  symm
  exact colimit.ι_pre ((OpenNhds.inclusion x).op ⋙ F) (OpenNhds.map f x).op _

end TopCat.Presheaf
