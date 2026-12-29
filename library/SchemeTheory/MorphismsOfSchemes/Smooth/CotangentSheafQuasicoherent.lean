/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Smooth/CotangentSheafQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.Smooth.CotangentQuasicoherent
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentLocal

/-!
# The sheaf of relative differentials is quasi-coherent

Let `f : X ⟶ S` be an arbitrary morphism of schemes. This file proves that the sheaf of
relative differentials `Ω_{X/S}` is a quasi-coherent sheaf of `𝒪_X`-modules, together with two
consequences for its pullback `a^*Ω_{X/S}` along a morphism `a : T ⟶ X`.

## Main results

* `DCAG.Smooth.isQuasicoherent_cotangentSheaf`: `Ω_{X/S}` is quasi-coherent.

## References

* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
* [Stacks Project, Tag 01BQ](https://stacks.math.columbia.edu/tag/01BQ)
* [Stacks Project, Tag 01LA](https://stacks.math.columbia.edu/tag/01LA)
* [Stacks Project, Tag 01UM](https://stacks.math.columbia.edu/tag/01UM)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace DCAG.Smooth

variable {X S T : Scheme.{u}} (f : X ⟶ S) (a : T ⟶ X)

/-- For an arbitrary morphism of schemes `f : X ⟶ S`, the sheaf of relative differentials
`Ω_{X/S}` is a quasi-coherent sheaf of `𝒪_X`-modules. -/
theorem isQuasicoherent_cotangentSheaf : (cotangentSheaf f).IsQuasicoherent := by
  have key : ∀ x : X, ∃ W : X.Opens, x ∈ W ∧
      ((cotangentSheaf f).restrict W.ι).IsQuasicoherent := by
    intro x
    obtain ⟨V, hV, hxV, -⟩ :=
      exists_isAffineOpen_mem_and_subset (Opens.mem_top (f.base x))
    obtain ⟨W, hW, hxW, hWV⟩ :=
      exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ V) (x := x) hxV
    exact ⟨W, hxW, isQuasicoherent_restrict_cotangentSheaf f hV hW hWV⟩
  choose W hxW hqc using key
  exact DCAG.Modules.isQuasicoherent_of_restrict _ W
    (eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxW x⟩) hqc

end DCAG.Smooth

end
