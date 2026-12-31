/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LimitApproxClose/OverlapBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.CompatibleOpens

/-!
# The overlap of two opens as an open of one of them

For opens `V` and `Y` of a scheme, `V ⊓ Y` is isomorphic to the open `V.ι ⁻¹ᵁ Y` of `V`. A limiting
cone over models of the second is carried to one with vertex the first.

## Main definitions

* `AlgebraicGeometry.Scheme.overlapIso`: the isomorphism `V ⊓ Y ≅ V.ι ⁻¹ᵁ Y`.
* `AlgebraicGeometry.overlapCone`: the cone over the overlap models with vertex `V ⊓ Y`.

## Main results

* `AlgebraicGeometry.isLimitOverlapCone`: this cone is limiting if the restricted cone is.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe v w u

namespace AlgebraicGeometry

/-! ### Changing the vertex of a cone -/

/-- The cone with vertex `Z` obtained from a cone by a morphism of `Z` into its vertex. -/
noncomputable def coneExtend {J : Type w} [Category.{v} J] {D : J ⥤ Scheme.{u}} (c : Cone D)
    {X : Scheme.{u}} (e : X ⟶ c.pt) : (Functor.const J).obj X ⟶ D where
  app j := e ≫ c.π.app j
  naturality {j k} u := by
    refine (Category.id_comp _).trans ?_
    refine (congrArg (fun m ↦ e ≫ m) (c.w u)).symm.trans ?_
    exact (Category.assoc _ _ _).symm

/-- The leg of the re-based cone `AlgebraicGeometry.coneExtend c e` at `j` is `e` followed by the
leg of `c` at `j`. -/
@[simp]
lemma coneExtend_app {J : Type w} [Category.{v} J] {D : J ⥤ Scheme.{u}} (c : Cone D)
    {X : Scheme.{u}} (e : X ⟶ c.pt) (j : J) : (coneExtend c e).app j = e ≫ c.π.app j := rfl

/-- A limiting cone stays limiting if its vertex is replaced along an isomorphism. -/
noncomputable def isLimitConeExtend {J : Type w} [Category.{v} J] {D : J ⥤ Scheme.{u}}
    {c : Cone D} (hc : IsLimit c) {X : Scheme.{u}} (e : X ≅ c.pt) :
    IsLimit (Cone.mk X (coneExtend c e.hom)) :=
  IsLimit.ofIsoLimit hc (Cone.ext e.symm fun _ ↦ (Iso.inv_hom_id_assoc e _).symm)

/-! ### The overlap -/

namespace Scheme

variable (S : Scheme.{u})

/-- The action of `AlgebraicGeometry.Scheme.homOfLE` on the underlying point. -/
lemma homOfLE_coe {U V : S.Opens} (e : U ≤ V) (x : (U : Scheme.{u})) :
    ((S.homOfLE e) x).1 = x.1 :=
  congrArg (fun k : (U : Scheme.{u}) ⟶ S ↦ k x) (S.homOfLE_ι e)

/-- The image of `S.homOfLE e` for `e : U ≤ V` is the inverse image of `Y` when `U ⊆ Y` and `U` is
exactly the part of `V` inside `Y`. -/
private lemma opensRange_homOfLE_eq_preimage {U V Y : S.Opens} (e : U ≤ V) (hY : U ≤ Y)
    (h : ∀ x ∈ V, x ∈ Y → x ∈ U) : (S.homOfLE e).opensRange = V.ι ⁻¹ᵁ Y := by
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨z, rfl⟩ := hx
    change ((S.homOfLE e) z).1 ∈ Y
    rw [S.homOfLE_coe]
    exact hY z.2
  · exact ⟨⟨x.1, h _ x.2 hx⟩, Subtype.ext (S.homOfLE_coe _ _)⟩

variable (V Y : S.Opens)

/-- The inclusion of `V ⊓ Y` into `V` has image the inverse image of `Y`. -/
lemma opensRange_homOfLE_inf_left :
    (S.homOfLE (inf_le_left : V ⊓ Y ≤ V)).opensRange = V.ι ⁻¹ᵁ Y :=
  opensRange_homOfLE_eq_preimage S _ inf_le_right fun _ hx hy ↦ ⟨hx, hy⟩

/-- The inclusion of `V ⊓ Y` into `Y` has image the inverse image of `V`. -/
lemma opensRange_homOfLE_inf_right :
    (S.homOfLE (inf_le_right : V ⊓ Y ≤ Y)).opensRange = Y.ι ⁻¹ᵁ V :=
  opensRange_homOfLE_eq_preimage S _ inf_le_left fun _ hx hy ↦ ⟨hy, hx⟩

/-- The intersection `V ⊓ Y` is isomorphic to the open `V.ι ⁻¹ᵁ Y` of the scheme `V`. -/
noncomputable def overlapIso :
    ((V ⊓ Y : S.Opens) : Scheme.{u}) ≅ ((V.ι ⁻¹ᵁ Y : (V : Scheme.{u}).Opens) : Scheme.{u}) :=
  (S.homOfLE (inf_le_left : V ⊓ Y ≤ V)).isoOpensRange ≪≫
    (V : Scheme.{u}).isoOfEq (opensRange_homOfLE_inf_left S V Y)

/-- The isomorphism `overlapIso` followed by the inclusion into `V` is the inclusion of `V ⊓ Y` into
`V`. -/
@[reassoc]
lemma overlapIso_hom_ι :
    (overlapIso S V Y).hom ≫ (V.ι ⁻¹ᵁ Y : (V : Scheme.{u}).Opens).ι =
      S.homOfLE (inf_le_left : V ⊓ Y ≤ V) := by
  rw [overlapIso, Iso.trans_hom, Category.assoc, Scheme.isoOfEq_hom_ι,
    Scheme.Hom.isoOpensRange_hom_ι]

end Scheme

/-! ### The overlap cone -/

section OverlapCone

variable {S : Scheme.{u}} (V Y : S.Opens) {J : Type w} [Category.{v} J] {D : J ⥤ Scheme.{u}}
  (p : (Functor.const J).obj ((V : Scheme.{u})) ⟶ D) (W : ∀ j, (D.obj j).Opens)
  (hW : ∀ ⦃j k : J⦄ (u : j ⟶ k), D.map u ⁻¹ᵁ W k = W j)
  (hT : ∀ j, (Cone.mk ((V : Scheme.{u})) p).π.app j ⁻¹ᵁ W j = V.ι ⁻¹ᵁ Y)

/-- The cone over the overlap models with vertex the overlap as an open of the ambient scheme. -/
noncomputable def overlapCone :
    (Functor.const J).obj ((V ⊓ Y : S.Opens) : Scheme.{u}) ⟶ compatibleOpensDiagram D W hW :=
  coneExtend (compatibleOpensCone D (Cone.mk ((V : Scheme.{u})) p) W hW _ hT)
    (Scheme.overlapIso S V Y).hom

/-- The cone `overlapCone` is limiting if the restricted cone is. -/
noncomputable def isLimitOverlapCone
    (hlim : IsLimit (compatibleOpensCone D (Cone.mk ((V : Scheme.{u})) p) W hW _ hT)) :
    IsLimit (Cone.mk (((V ⊓ Y : S.Opens) : Scheme.{u})) (overlapCone V Y p W hW hT)) :=
  isLimitConeExtend hlim (Scheme.overlapIso S V Y)

/-- The re-based overlap cone is compatible with the inclusion of the overlap into `V`. -/
lemma overlapCone_app_comp_ι (j : J) :
    (overlapCone V Y p W hW hT).app j ≫ (W j).ι =
      S.homOfLE (inf_le_left : V ⊓ Y ≤ V) ≫ p.app j := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun m ↦ (Scheme.overlapIso S V Y).hom ≫ m)
    (Scheme.Hom.resLE_comp_ι (p.app j) (hT j).ge)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (fun m ↦ m ≫ p.app j) (Scheme.overlapIso_hom_ι S V Y)

end OverlapCone

end AlgebraicGeometry
