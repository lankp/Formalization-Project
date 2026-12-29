/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FiniteLocallyFree/FreeOnAffineOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.BaseChange
public import SchemeTheory.Schemes.QuasiCoherent.AffineLocalFree

/-!
# A finite locally free morphism is finite free over a small enough affine open

A finite locally free morphism `f : Z ⟶ S` is, by definition, affine with `f_* 𝒪_Z` a finite
locally free `𝒪_S`-module. Over an affine open `V` of `S` small enough for `f_* 𝒪_Z` to be
trivialised, the sections of `𝒪_Z` over `f ⁻¹ᵁ V` therefore form a *finite free* module over
`Γ(V, 𝒪_S)`. This is the input that the Stacks Tag 05Y6 representability statement
`AlgebraicGeometry.relativeHom_representableBy_affine` asks for, and which finite local freeness
alone — being only a local condition — does not supply.

## Main results

* `DCAG.Modules.module_free_of_iso_free`: on an affine scheme, a quasi-coherent module
  isomorphic to a free module has free global sections.
* `DCAG.Morphisms.module_finite_and_free_of_pushforwardStructureSheaf_iso_free`: a finite
  morphism onto an affine scheme whose direct image of the structure sheaf is free has finite
  free global sections.

## Implementation notes

The freeness of the global sections is read off the trivialisation through the Stacks Tag 05JM
bridge `tilde_free_iff_module_free`, transported to the affine scheme at hand along
`DCAG.Modules.tildeIsoRestrictFromSpec` and `restrictFunctor_obj_free_iso`. No localisation is
involved, and in particular no transport of freeness across a ring isomorphism: the base ring is
`Γ(V, 𝒪_S)` throughout.

The statements are phrased for `CategoryTheory.Limits.pullback.fst V.ι f` rather than for the
restriction `f ∣_ V`, because that is the shape in which the representability argument for Stacks
Tag 0BL4 consumes them. The two are identified by
`AlgebraicGeometry.pullbackRestrictIsoRestrict`, and the identification is moved onto the direct
image of the structure sheaf by
`DCAG.Morphisms.pushforwardStructureSheafIsoOfSourceIso`, so that only a single module
structure — the one coming from `AlgebraicGeometry.Scheme.Hom.appTop` of the morphism in question
— ever appears.

`MorphismProperty.IsStableUnderBaseChange` for `DCAG.Morphisms.IsFiniteLocallyFree` is supplied
as a term: `@DCAG.Morphisms.IsFiniteLocallyFree` has implicit rather than strict implicit scheme
binders, so its coercion to a `CategoryTheory.MorphismProperty` has a discrimination-tree key that
instance search does not match; `AlgebraicGeometry.IsFinite` behaves the same way.

## References

* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA)
* [Stacks Project, Tag 05JM](https://stacks.math.columbia.edu/tag/05JM)
* [Stacks Project, Tag 05Y6](https://stacks.math.columbia.edu/tag/05Y6)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Modules

/-- **On an affine scheme, a quasi-coherent module isomorphic to a free module has free global
sections.** The trivialisation is carried to `Spec Γ(X, ⊤)` along
`AlgebraicGeometry.IsAffineOpen.fromSpec` of the whole space, where
`tilde_free_iff_module_free` reads it as freeness of the module of sections. -/
theorem module_free_of_iso_free {X : Scheme.{u}} [IsAffine X] (F : X.Modules)
    [F.IsQuasicoherent] (I : Type u) (e : F ≅ SheafOfModules.free.{u} I) :
    Module.Free Γ(X, ⊤) Γ(F, (⊤ : X.Opens)) := by
  have hXtop : IsAffineOpen (⊤ : X.Opens) := isAffineOpen_top X
  refine (tilde_free_iff_module_free Γ(X, ⊤) Γ(F, (⊤ : X.Opens))).mp ⟨I, ⟨?_⟩⟩
  exact tildeIsoRestrictFromSpec F hXtop ≪≫
    (Scheme.Modules.restrictFunctor hXtop.fromSpec).mapIso e ≪≫
      restrictFunctor_obj_free_iso hXtop.fromSpec I

end DCAG.Modules

namespace DCAG.Morphisms

/-- **A finite morphism onto an affine scheme whose direct image of the structure sheaf is free
has finite free global sections.** Finiteness of the module is finiteness of the morphism, and
freeness is `DCAG.Modules.module_free_of_iso_free`; the module structure is the one induced by
`AlgebraicGeometry.Scheme.Hom.appTop`, which is definitionally the module structure on the
sections of the direct image. -/
theorem module_finite_and_free_of_pushforwardStructureSheaf_iso_free {S Z : Scheme.{u}}
    [IsAffine S] (p : Z ⟶ S) [IsFinite p] (I : Type u)
    (e : pushforwardStructureSheaf p ≅ SheafOfModules.free.{u} I) :
    letI := p.appTop.hom.toAlgebra
    Module.Finite Γ(S, ⊤) Γ(Z, ⊤) ∧ Module.Free Γ(S, ⊤) Γ(Z, ⊤) := by
  let := p.appTop.hom.toAlgebra
  exact ⟨module_finite_pushforwardStructureSheaf p ⟨⊤, isAffineOpen_top S⟩,
    DCAG.Modules.module_free_of_iso_free (pushforwardStructureSheaf p) I e⟩

end DCAG.Morphisms

end
