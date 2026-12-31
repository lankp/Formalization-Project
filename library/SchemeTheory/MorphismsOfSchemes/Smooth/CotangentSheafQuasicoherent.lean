/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Smooth/CotangentSheafQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import SchemeTheory.MoreOnMorphisms.Smooth.CotangentQuasicoherent
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentLocal

/-!
# The sheaf of relative differentials is quasi-coherent

* `DCAG.Smooth.isQuasicoherent_cotangentSheaf`: the sheaf of relative differentials of a morphism of
  schemes is quasi-coherent.

## References

* [Stacks Project, Tag 01UQ](https://stacks.math.columbia.edu/tag/01UQ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace DCAG.Smooth

variable {X S T : Scheme.{u}} (f : X ⟶ S) (a : T ⟶ X)

/-- The sheaf of relative differentials `Ω_{X/S}` of a morphism of schemes `X ⟶ S` is
quasi-coherent. -/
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

/-- For morphisms of schemes `f : X ⟶ S` and `a : T ⟶ X`, the pullback `a^*Ω_{X/S}` is
quasi-coherent. -/
theorem isQuasicoherent_pullbackCotangentSheaf' :
    (pullbackCotangentSheaf f a).IsQuasicoherent :=
  DCAG.Modules.isQuasicoherent_pullback a _ (isQuasicoherent_cotangentSheaf f)

/-- For a morphism of schemes `a : T ⟶ X` with `T` affine and a global section `g` of `T`, the
restriction map

`Γ(a^*Ω_{X/S}, ⊤) → Γ(a^*Ω_{X/S}, T.basicOpen g)`

exhibits its target as the localization of its source away from `g`. -/
theorem isLocalizedModule_restrictₗ_pullbackCotangentSheaf' [IsAffine T] (g : Γ(T, ⊤)) :
    letI := moduleOfLE (pullbackCotangentSheaf f a) (le_top : T.basicOpen g ≤ ⊤)
    IsLocalizedModule.Away g (restrictₗ (pullbackCotangentSheaf f a)
      (le_top : T.basicOpen g ≤ ⊤)) :=
  have := isQuasicoherent_pullbackCotangentSheaf' f a
  isLocalizedModule_restrictₗ _ (isAffineOpen_top T) g rfl le_top

end DCAG.Smooth

end
