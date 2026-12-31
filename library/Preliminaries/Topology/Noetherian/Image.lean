/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Noetherian/Image.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.DimensionFunctionCatenary
import Preliminaries.Tags.StacksAttribute

/-!
# Images of locally Noetherian spaces

The image of a locally Noetherian space under a continuous open map is locally Noetherian.

## Main results

* `TopologicalSpace.IsLocallyNoetherianSpace.range_of_isOpenMap`: the image is locally Noetherian.
* `TopologicalSpace.IsLocallyNoetherianSpace.of_isOpenMap_surjective`: the case of a surjection.

## References

* [Stacks Project, Tag 04Z8](https://stacks.math.columbia.edu/tag/04Z8)
-/

@[expose] public section

namespace TopologicalSpace

/-- The image of a locally Noetherian space under a continuous open map is locally Noetherian. -/
@[stacks 04Z8 "(2)"]
theorem IsLocallyNoetherianSpace.range_of_isOpenMap {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (hX : IsLocallyNoetherianSpace X)
    (f : X → Y) (hf : Continuous f) (hopen : IsOpenMap f) :
    IsLocallyNoetherianSpace (Set.range f) := by
  intro y
  obtain ⟨x, hx⟩ := y.2
  obtain ⟨U, hU_open, hx_U, hU_noeth⟩ := hX x
  set g : ↥U → ↥(Set.range f) := fun z ↦ ⟨f z.val, z.val, rfl⟩
  have hg_cont : Continuous g := (hf.comp continuous_subtype_val).subtype_mk _
  have hg_range : Set.range g = Subtype.val ⁻¹' (f '' U) := by
    ext w
    refine ⟨fun ⟨z, hz⟩ ↦ ⟨z.val, z.property, by rw [← hz]⟩, ?_⟩
    rintro ⟨x, hxU, hfx⟩
    exact ⟨⟨x, hxU⟩, Subtype.ext hfx⟩
  refine ⟨Set.range g, ?_, ⟨⟨x, hx_U⟩, Subtype.ext hx⟩, NoetherianSpace.range _ hg_cont⟩
  rw [hg_range]
  exact (hopen U hU_open).preimage continuous_subtype_val

/-- A space homeomorphic to a locally Noetherian space is locally Noetherian. -/
theorem IsLocallyNoetherianSpace.of_homeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (hX : IsLocallyNoetherianSpace X) (e : X ≃ₜ Y) :
    IsLocallyNoetherianSpace Y := fun y ↦
  have h := hX (e.symm y)
  ⟨e '' h.choose, e.isOpenMap _ h.choose_spec.1,
    ⟨e.symm y, h.choose_spec.2.1, e.apply_symm_apply y⟩,
    (noetherianSpace_iff_of_homeomorph (e.image h.choose)).mp h.choose_spec.2.2⟩

/-- The target of a continuous open surjection from a locally Noetherian space is locally
Noetherian. -/
theorem IsLocallyNoetherianSpace.of_isOpenMap_surjective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (hX : IsLocallyNoetherianSpace X) (f : X → Y)
    (hf : Continuous f) (hopen : IsOpenMap f) (hsurj : Function.Surjective f) :
    IsLocallyNoetherianSpace Y :=
  (hX.range_of_isOpenMap f hf hopen).of_homeomorph
    ((Homeomorph.setCongr hsurj.range_eq).trans (Homeomorph.Set.univ Y))

end TopologicalSpace
