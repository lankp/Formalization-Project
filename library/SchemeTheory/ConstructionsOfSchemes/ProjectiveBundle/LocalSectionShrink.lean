/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/LocalSectionShrink.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.LocalSectionRestrict
public import SchemeTheory.ConstructionsOfSchemes.SymmetricDehomogenize.Restriction

/-!
# The restriction of a local section of a projective bundle, by the map to the structure sheaf

Let `ℱ` be a quasi-coherent sheaf on a scheme `X`, `q : ℱ ⟶ ℒ` a morphism and `W ⊆ V` affine opens
over which `ℒ` is trivial. If the map `ℱ|_V ⟶ 𝒪_V` restricts to the map `ℱ|_W ⟶ 𝒪_W`, then the
section of `ℙ(ℱ)` over `V` restricts to the one over `W`.

## Main results

* `DCAG.RelativeProj.localDehomogenize_res`: the homomorphisms `Γ(V, Sym ℱ) ⟶ Γ(V, 𝒪)` and
  `Γ(W, Sym ℱ) ⟶ Γ(W, 𝒪)` commute with restriction.
* `DCAG.RelativeProj.homOfLE_comp_localSection_of_trivializedQuotientHom_res`: the section over `V`
  restricts to the section over `W`.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open DCAG.AlgebraicGeometry.ProjF1Dehomogenization
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.SymGraded
open DCAG.SymmetricDehomogenize

universe u

namespace DCAG.RelativeProj

variable {X : Scheme.{u}} {F L : X.Modules} [F.IsQuasicoherent]

/-- For opens `W ⊆ V` the identifications of the functions on the inverse image of `V` in `V` with
those on `V`, and likewise for `W`, commute with restriction from `V` to `W`. -/
theorem preimageSelfTop_comp_appTop {W V : X.Opens} (hWV : W ≤ V) :
    (V.toScheme.presheaf.map
        (homOfLE (by simp : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V)).op) ≫
      (X.homOfLE hWV).appTop =
    (X.homOfLE hWV).appLE (V.ι ⁻¹ᵁ V) (W.ι ⁻¹ᵁ W)
        (preimage_le_preimage_of_comp V.ι (X.homOfLE hWV) (X.homOfLE_ι hWV) hWV) ≫
      W.toScheme.presheaf.map
        (homOfLE (by simp : (⊤ : W.toScheme.Opens) ≤ W.ι ⁻¹ᵁ W)).op := by
  simp only [Scheme.homOfLE_app, Scheme.homOfLE_appLE, Scheme.Opens.toScheme_presheaf_map,
    Scheme.Opens.toScheme_presheaf_obj, TopologicalSpace.Opens.map_top, ← Functor.map_comp]
  exact congrArg X.presheaf.map (Subsingleton.elim _ _)

/-- If the map `ℱ|_V ⟶ 𝒪_V` restricts to the map `ℱ|_W ⟶ 𝒪_W`, then the homomorphisms
`Γ(V, Sym ℱ) ⟶ Γ(V, 𝒪)` and `Γ(W, Sym ℱ) ⟶ Γ(W, 𝒪)` commute with restriction. -/
theorem localDehomogenize_res {W V : X.Opens} (hWV : W ≤ V) (q : F ⟶ L)
    (e : L.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V))
    (e'' : L.over W ≅ SheafOfModules.unit (X.ringCatSheaf.over W))
    (hκ : trivializedQuotientHom V q e ≫
        pushforwardUnitRes V.ι (X.homOfLE hWV) (X.homOfLE_ι hWV) =
      trivializedQuotientHom W q e'') :
    (X.homOfLE hWV).appTop.hom.comp (localDehomogenize V q e) =
      (localDehomogenize W q e'').comp
        ((schemeSheafGradedAlgebra F
          (isQuasicoherentPieces_of_isQuasicoherent F)).resRingHom hWV) :=
  dehomogenize_comp_resRingHom V.ι (X.homOfLE hWV) (X.homOfLE_ι hWV) F
    (isQuasicoherentPieces_of_isQuasicoherent F) _ _ hκ hWV
    (preimageSelfTopRingHom V) (preimageSelfTopRingHom W) (X.homOfLE hWV).appTop.hom
    fun z ↦ congrArg (fun φ : Γ(V.toScheme, V.ι ⁻¹ᵁ V) ⟶ Γ(W.toScheme, ⊤) ↦ φ.hom z)
      (preimageSelfTop_comp_appTop hWV)

section Trivialization

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf

/-- If the map `ℱ|_V ⟶ 𝒪_V` restricts to the map `ℱ|_W ⟶ 𝒪_W` for some isomorphism of `ℒ|_W` with
the structure sheaf, then the section of `ℙ(ℱ)` over `V` restricts to the section over `W`, for any
such isomorphism. -/
theorem homOfLE_comp_localSection_of_trivializedQuotientHom_res {W V : X.Opens}
    (q : F ⟶ L) (e : L.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V))
    (e' : L.over W ≅ SheafOfModules.unit (X.ringCatSheaf.over W)) (hWV : W ≤ V)
    (hW : IsAffineOpen W) (hV : IsAffineOpen V)
    (hq : Function.Surjective (q.val.app (op V)))
    (hq' : Function.Surjective (q.val.app (op W)))
    (e'' : L.over W ≅ SheafOfModules.unit (X.ringCatSheaf.over W))
    (hκ : trivializedQuotientHom V q e ≫
        pushforwardUnitRes V.ι (X.homOfLE hWV) (X.homOfLE_ι hWV) =
      trivializedQuotientHom W q e'') :
    X.homOfLE hWV ≫ localSection V q e hV hq = localSection W q e' hW hq' :=
  homOfLE_comp_localSection W V q e e' hWV hW hV hq hq' e''
    (localDehomogenize_res hWV q e e'' hκ)

end Trivialization

end DCAG.RelativeProj

end
