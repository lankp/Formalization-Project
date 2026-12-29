/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteTrivialize/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import SchemeTheory.ConstructionsOfSchemes.ProjInvertibleLocus.Restriction
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic

/-!
# An invertible module is trivial over the preimage of a small enough open

Let `π : X ⟶ Y` be a finite morphism of schemes, let `L` be an invertible `𝒪_X`-module and let
`y ∈ Y`. [Stacks, Tag 0BUT] asserts that some open neighbourhood `V ∋ y` has `L` trivial on
`π^{-1}(V)`.

The Stacks proof has two steps. First, because `π` is finite the fibre `π^{-1}(y)` is a *finite*
set of points, and on an affine scheme an invertible module has a global section `s` vanishing at
none of them — that is [Stacks, Tag 0F20], or the direct argument from exactness of global
sections on quasi-coherent modules ([Stacks, Tag 01IB]). Second, the nonvanishing locus `X_s` is
then an open neighbourhood of the whole fibre, and since a finite morphism is closed, some
neighbourhood of `y` has its preimage inside `X_s`, where `L` is trivialized by `s`.

**This file proves the second step, in full and unconditionally**, taking the section `s` of the
first step as a hypothesis. So what Tag 0BUT still owes is exactly Tag 0F20 for an affine
scheme, and nothing else;
`library/SchemeTheory/PropertiesOfSchemes/QuasiAffineNonvanishing/Basic.lean`
has the two inclusions of Tag 0F20 for a quasi-affine scheme modulo global generation of `L`,
which is where the remaining work is.

## Main results

* `DCAG.SheafOfModules.exists_isOpen_mem_preimage_subset`: the tube lemma for a closed map. An
  open set containing a whole fibre contains the preimage of a neighbourhood of the point.

## Implementation notes

The tube lemma is `V = Y ∖ π(X ∖ U)`: the complement is closed because `π` is a closed map, `y`
is in it because every point of `X` over `y` lies in `U`, and its preimage is inside `U` by
construction. A finite morphism of schemes is closed by `AlgebraicGeometry.Scheme.Hom.isClosedMap`,
so no separate properness input is needed. It is stated for a bare closed map and specialized,
because the hypothesis really is only closedness together with the fibre being inside the open —
nothing about finiteness of the fibre is used in this half.

The trivialization itself is not re-derived. `bijective_smul_eval_of_le_nonvanishingOpen` of
`library/Preliminaries/SheavesOfModules/NonvanishingTrivialization/Basic.lean` already says that
`c ↦ c • s|_W` is bijective for *every* open `W` inside `X_s`, which is precisely the hypothesis
`DCAG.SheafOfModules.isoUnitOver` takes, and the restriction of a global section to a smaller
open is again its own evaluation there (`PresheafOfModules.sections_property`). So the whole
step is: find `V`, then read off the isomorphism on the localized site, then move it to the open
subscheme with
`DCAG.AlgebraicGeometry.ProjInvertibleLocus.restrictIsoUnitOfOverIsoUnit`.

That last restriction equality is rewritten in **term mode**, with `▸`, and not with `rw`. With
`rw` it fails as "the target expression is not type-correct under the `implicit` transparency
level", because `L : X.Modules` has to be read as a `SheafOfModules (structureSheafRing
X.toRingedSpace)` for `L.val` to elaborate and the two are not interchangeable at that
transparency. This is the same failure `StacksDraft/AlgebraicGeometry/F3b/
NonvanishingTrivialization/Basic.lean` records for its own germ computations, with the same fix,
and it is why no transparency attribute is needed here.

**Which `IsInvertible`.** `DCAG.SheafOfModules.IsInvertible` of
`library/Preliminaries/SheavesOfModules/Category/ModuleCat/Sheaf/TensorInvertible.lean`, the class
the Tag 01CY
nonvanishing-locus API is stated in. A statement with its hypothesis in the other copy,
`AlgebraicGeometry.SheafOfModules.IsInvertible`, reaches this one through
`DCAG.InvertibleBridge.stacksIsInvertible_of_algebraicGeometryIsInvertible` of
`library/Preliminaries/SheavesOfModules/InvertibleBridge/Basic.lean`.

## References

* [Stacks Project, Tag 0BUT](https://stacks.math.columbia.edu/tag/0BUT)
* [Stacks Project, Tag 0F20](https://stacks.math.columbia.edu/tag/0F20)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 0C0T](https://stacks.math.columbia.edu/tag/0C0T)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

namespace DCAG.SheafOfModules

/-- **The tube lemma for a closed map.** If `f` is closed and the open set `U` contains the whole
fibre of `f` over `y`, then `y` has a neighbourhood whose preimage is contained in `U`. -/
theorem exists_isOpen_mem_preimage_subset {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hf : IsClosedMap f) {U : Set α} (hU : IsOpen U) {y : β}
    (hy : f ⁻¹' {y} ⊆ U) :
    ∃ V : Set β, IsOpen V ∧ y ∈ V ∧ f ⁻¹' V ⊆ U := by
  refine ⟨(f '' Uᶜ)ᶜ, (hf _ hU.isClosed_compl).isOpen_compl, ?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx (hy rfl)
  · intro x hx
    by_contra h
    exact hx ⟨x, h, rfl⟩

end DCAG.SheafOfModules

end
