/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/AffinePreimageGluing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Cover.Directed

/-!
# Gluing morphisms over the preimages of the affine opens of the target

Let `f : T ⟶ S` be a morphism of schemes.  Morphisms on the preimages `f⁻¹(U)` of the affine opens
of `S` that are compatible with the inclusions glue to a morphism on `T`; there is no condition on
intersections, since the affine opens are directed.

## Main definitions

* `AlgebraicGeometry.Scheme.glueOverAffinePullbacks`: gluing over the fibre products `T ×_S U`
* `AlgebraicGeometry.Scheme.glueOverAffinePreimages`: gluing over the preimages `f⁻¹(U)`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

variable {S T Y : Scheme.{u}}

/-! ### The preimage of an open as a fibre product -/

/-- The identification of the preimages with the fibre products carries the inclusion
`f⁻¹(U) ⟶ f⁻¹(V)` attached to `U ≤ V` to the canonical map of fibre products. -/
@[reassoc]
lemma map_comp_pullbackRestrictIsoRestrict_hom (f : T ⟶ S) {U V : S.Opens} (h : U ≤ V) :
    pullback.map f U.ι f V.ι (𝟙 T) (S.homOfLE h) (𝟙 S) (by simp) (by simp) ≫
        (pullbackRestrictIsoRestrict f V).hom =
      (pullbackRestrictIsoRestrict f U).hom ≫ T.homOfLE (f.preimage_mono h) := by
  apply (cancel_mono (f ⁻¹ᵁ V).ι).mp
  simp [pullback.map]

/-! ### Gluing over the fibre products -/

section

variable (f : T ⟶ S) (g : ∀ U : S.affineOpens, pullback f U.1.ι ⟶ Y)
  (hg : ∀ (U V : S.affineOpens) (h : U.1 ≤ V.1),
    pullback.map f U.1.ι f V.1.ι (𝟙 T) (S.homOfLE h) (𝟙 S) (by simp) (by simp) ≫ g V = g U)

include hg

/-- A morphism out of `T` assembled from morphisms on the fibre products `T ×_S U`, for `U` an
affine open of `S`, that are compatible with the canonical maps between them. -/
noncomputable def glueOverAffinePullbacks : T ⟶ Y :=
  Scheme.OpenCover.glueMorphismsOfLocallyDirected
    (S.directedAffineCover.pullback₁ f : T.OpenCover) g
    fun {i j} hij ↦ hg i j (leOfHom hij)

/-- The restriction of `glueOverAffinePullbacks f g hg` to the fibre product `T ×_S U` is
`g U`. -/
@[reassoc]
lemma fst_comp_glueOverAffinePullbacks (U : S.affineOpens) :
    pullback.fst f U.1.ι ≫ glueOverAffinePullbacks f g hg = g U :=
  Scheme.OpenCover.map_glueMorphismsOfLocallyDirected
    (S.directedAffineCover.pullback₁ f : T.OpenCover) g
    (fun {i j} hij ↦ hg i j (leOfHom hij)) U

end

/-! ### Gluing over the preimages -/

section

variable (f : T ⟶ S) (g : ∀ U : S.affineOpens, (f ⁻¹ᵁ U.1).toScheme ⟶ Y)
  (hg : ∀ (U V : S.affineOpens) (h : U.1 ≤ V.1), T.homOfLE (f.preimage_mono h) ≫ g V = g U)

include hg

/-- A morphism out of `T` assembled from morphisms on the preimages of the affine opens of `S`
that are compatible with the inclusions between those preimages. -/
noncomputable def glueOverAffinePreimages : T ⟶ Y :=
  glueOverAffinePullbacks f (fun U ↦ (pullbackRestrictIsoRestrict f U.1).hom ≫ g U) <| by
    intro U V h
    rw [← Category.assoc, map_comp_pullbackRestrictIsoRestrict_hom, Category.assoc, hg U V h]

/-- The restriction of `glueOverAffinePreimages f g hg` to the preimage `f⁻¹(U)` is `g U`. -/
@[reassoc]
lemma ι_glueOverAffinePreimages (U : S.affineOpens) :
    (f ⁻¹ᵁ U.1).ι ≫ glueOverAffinePreimages f g hg = g U := by
  rw [← pullbackRestrictIsoRestrict_inv_fst, Category.assoc, glueOverAffinePreimages,
    fst_comp_glueOverAffinePullbacks, Iso.inv_hom_id_assoc]

end

end AlgebraicGeometry.Scheme
