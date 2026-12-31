/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LimitApproxClose/StepThreeCone.lean,
StacksFrontier/AlgebraicGeometry/LimitApproxClose/StepThreeLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.CutOut
public import SchemeTheory.LimitsOfSchemes.OpenCoverGlue

/-!
# The limit of the glued stages

Let `S` be covered by two opens `U₁` and `U₂`, with cones over diagrams `Dx` and `Dy`, and let a
diagram `Dw` map to both by open immersions, compatibly with the inclusion of `U₁ ⊓ U₂`. The two
cones glue to a cone with vertex `S` over the diagram of glued stages, which is limiting if the
cones from `U₁`, `U₂` and `U₁ ⊓ U₂` are.

## Main definitions

* `AlgebraicGeometry.gluePairFunctorCone`: the cone.
* `AlgebraicGeometry.isLimitGluePairFunctorCone`: the limit.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe v w u

namespace AlgebraicGeometry

/-- Two opens with the same inverse image along an isomorphism are equal. -/
lemma opens_eq_of_iso_preimage_eq {X Y : Scheme.{u}} (e : X ≅ Y) {A B : Y.Opens}
    (h : e.hom ⁻¹ᵁ A = e.hom ⁻¹ᵁ B) : A = B := by
  have h1 : ∀ C : Y.Opens, e.inv ⁻¹ᵁ (e.hom ⁻¹ᵁ C) = C := fun C ↦
    congrArg (· ⁻¹ᵁ C) e.inv_hom_id
  rw [← h1 A, h, h1 B]

section Cone

variable {J : Type w} [Category.{v} J] {Dw Dx Dy : J ⥤ Scheme.{u}} (α : Dw ⟶ Dx) (β : Dw ⟶ Dy)
  [∀ j, IsOpenImmersion (α.app j)] [∀ j, IsOpenImmersion (β.app j)]
  {S : Scheme.{u}} (U₁ U₂ : S.Opens)
  (pX : (Functor.const J).obj (U₁ : Scheme.{u}) ⟶ Dx)
  (pY : (Functor.const J).obj (U₂ : Scheme.{u}) ⟶ Dy)
  (pW : (Functor.const J).obj ((U₁ ⊓ U₂ : S.Opens) : Scheme.{u}) ⟶ Dw)
  (hXW : ∀ j, S.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ pX.app j = pW.app j ≫ α.app j)
  (hYW : ∀ j, S.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂) ≫ pY.app j = pW.app j ≫ β.app j)

/-- The leg of `gluePairFunctorCone` at one stage, on the glueing of the two opens. -/
noncomputable def gluePairOpensDescApp
    (pW : (Functor.const J).obj ((U₁ ⊓ U₂ : S.Opens) : Scheme.{u}) ⟶ Dw)
    (hXW : ∀ j, S.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ pX.app j = pW.app j ≫ α.app j)
    (hYW : ∀ j, S.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂) ≫ pY.app j = pW.app j ≫ β.app j)
    (j : J) :
    Scheme.gluePair (S.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))
        (S.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)) ⟶
      Scheme.gluePair (α.app j) (β.app j) :=
  Scheme.gluePairDesc _ _ (pX.app j ≫ Scheme.gluePairInl (α.app j) (β.app j))
    (pY.app j ≫ Scheme.gluePairInr (α.app j) (β.app j)) (by
      rw [← Category.assoc, ← Category.assoc, hXW j, hYW j, Category.assoc, Category.assoc,
        Scheme.gluePair_condition])

/-- The leg `AlgebraicGeometry.gluePairOpensDescApp` restricted to the first open of the glueing is
the first cone leg followed by the first leg of the target glueing. -/
@[simp]
lemma gluePairInl_gluePairOpensDescApp (j : J) :
    Scheme.gluePairInl (S.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))
          (S.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)) ≫
        gluePairOpensDescApp α β U₁ U₂ pX pY pW hXW hYW j =
      pX.app j ≫ Scheme.gluePairInl (α.app j) (β.app j) :=
  Scheme.gluePairInl_desc _ _ _ _ _

/-- The leg `AlgebraicGeometry.gluePairOpensDescApp` restricted to the second open of the glueing is
the second cone leg followed by the second leg of the target glueing. -/
@[simp]
lemma gluePairInr_gluePairOpensDescApp (j : J) :
    Scheme.gluePairInr (S.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))
          (S.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)) ≫
        gluePairOpensDescApp α β U₁ U₂ pX pY pW hXW hYW j =
      pY.app j ≫ Scheme.gluePairInr (α.app j) (β.app j) :=
  Scheme.gluePairInr_desc _ _ _ _ _

include hXW hYW in
/-- The legs `AlgebraicGeometry.gluePairOpensDescApp` are natural: the leg at `k` is the leg at `j`
followed by the transition morphism of the glued stages along `u : j ⟶ k`. -/
lemma gluePairOpensDescApp_naturality ⦃j k : J⦄ (u : j ⟶ k) :
    gluePairOpensDescApp α β U₁ U₂ pX pY pW hXW hYW k =
      gluePairOpensDescApp α β U₁ U₂ pX pY pW hXW hYW j ≫
        Scheme.gluePairMap (Dw.map u) (Dx.map u) (Dy.map u)
          (α.naturality u).symm (β.naturality u).symm := by
  have hX : pX.app k = pX.app j ≫ Dx.map u := by simpa using pX.naturality u
  have hY : pY.app k = pY.app j ≫ Dy.map u := by simpa using pY.naturality u
  refine Scheme.gluePair_hom_ext _ _ ?_ ?_
  · rw [gluePairInl_gluePairOpensDescApp, ← Category.assoc,
      gluePairInl_gluePairOpensDescApp, Category.assoc,
      Scheme.gluePairInl_gluePairMap, ← Category.assoc, hX]
  · rw [gluePairInr_gluePairOpensDescApp, ← Category.assoc,
      gluePairInr_gluePairOpensDescApp, Category.assoc,
      Scheme.gluePairInr_gluePairMap, ← Category.assoc, hY]

variable (hS : U₁ ⊔ U₂ = ⊤)

/-- The cone with vertex the ambient scheme over the diagram of glued stages. -/
noncomputable def gluePairFunctorCone :
    (Functor.const J).obj S ⟶ gluePairFunctor α β where
  app j := (Scheme.gluePairOpensIso S U₁ U₂ hS).inv ≫
    gluePairOpensDescApp α β U₁ U₂ pX pY pW hXW hYW j
  naturality {j k} u := by
    refine (Category.id_comp _).trans ?_
    exact (congrArg (fun m ↦ (Scheme.gluePairOpensIso S U₁ U₂ hS).inv ≫ m)
      (gluePairOpensDescApp_naturality α β U₁ U₂ pX pY pW hXW hYW u)).trans
      (Category.assoc _ _ _).symm

/-- Precomposed with the isomorphism identifying the glueing of the two opens with `S`, the cone
`AlgebraicGeometry.gluePairFunctorCone` is the leg `AlgebraicGeometry.gluePairOpensDescApp`. -/
lemma gluePairOpensIso_hom_gluePairFunctorCone_app (j : J) :
    (Scheme.gluePairOpensIso S U₁ U₂ hS).hom ≫
        (gluePairFunctorCone α β U₁ U₂ pX pY pW hXW hYW hS).app j =
      gluePairOpensDescApp α β U₁ U₂ pX pY pW hXW hYW j :=
  Iso.hom_inv_id_assoc _ _

include hS in
/-- The cone restricted to the first open is the first given cone. -/
lemma ι_gluePairFunctorCone_app_left (j : J) :
    U₁.ι ≫ (gluePairFunctorCone α β U₁ U₂ pX pY pW hXW hYW hS).app j =
      pX.app j ≫ Scheme.gluePairInl (α.app j) (β.app j) := by
  rw [← Scheme.gluePairInl_gluePairOpensHom S U₁ U₂, ← Scheme.gluePairOpensIso_hom S U₁ U₂ hS,
    Category.assoc, gluePairOpensIso_hom_gluePairFunctorCone_app]
  exact gluePairInl_gluePairOpensDescApp α β U₁ U₂ pX pY pW hXW hYW j

include hS in
/-- The cone restricted to the second open is the second given cone. -/
lemma ι_gluePairFunctorCone_app_right (j : J) :
    U₂.ι ≫ (gluePairFunctorCone α β U₁ U₂ pX pY pW hXW hYW hS).app j =
      pY.app j ≫ Scheme.gluePairInr (α.app j) (β.app j) := by
  rw [← Scheme.gluePairInr_gluePairOpensHom S U₁ U₂, ← Scheme.gluePairOpensIso_hom S U₁ U₂ hS,
    Category.assoc, gluePairOpensIso_hom_gluePairFunctorCone_app]
  exact gluePairInr_gluePairOpensDescApp α β U₁ U₂ pX pY pW hXW hYW j

/-- The leg `AlgebraicGeometry.gluePairOpensDescApp` on a point of the first open of the glueing. -/
private lemma gluePairOpensDescApp_inl_apply (j : J) (p : (U₁ : Scheme.{u})) :
    gluePairOpensDescApp α β U₁ U₂ pX pY pW hXW hYW j (Scheme.gluePairInl _ _ p) =
      Scheme.gluePairInl (α.app j) (β.app j) (pX.app j p) := by
  rw [← Scheme.Hom.comp_apply, gluePairInl_gluePairOpensDescApp, Scheme.Hom.comp_apply]

/-- The leg `AlgebraicGeometry.gluePairOpensDescApp` on a point of the second open of the
glueing. -/
private lemma gluePairOpensDescApp_inr_apply (j : J) (q : (U₂ : Scheme.{u})) :
    gluePairOpensDescApp α β U₁ U₂ pX pY pW hXW hYW j (Scheme.gluePairInr _ _ q) =
      Scheme.gluePairInr (α.app j) (β.app j) (pY.app j q) := by
  rw [← Scheme.Hom.comp_apply, gluePairInr_gluePairOpensDescApp, Scheme.Hom.comp_apply]

include hS in
/-- The first leg of the glued stages pulls back along the cone to the first open. -/
lemma preimage_opensRange_gluePairFunctorCone_left
    (hYr : ∀ j, pY.app j ⁻¹ᵁ (β.app j).opensRange = U₂.ι ⁻¹ᵁ U₁) (j : J) :
    (gluePairFunctorCone α β U₁ U₂ pX pY pW hXW hYW hS).app j ⁻¹ᵁ
        ((gluePairFunctorInl α β).app j).opensRange = U₁ := by
  refine opens_eq_of_iso_preimage_eq (Scheme.gluePairOpensIso S U₁ U₂ hS) ?_
  rw [← Scheme.Hom.comp_preimage, gluePairOpensIso_hom_gluePairFunctorCone_app,
    Scheme.gluePairOpensIso_hom, Scheme.preimage_gluePairOpensHom_left]
  refine le_antisymm (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · obtain ⟨p, rfl⟩ | ⟨q, rfl⟩ := Scheme.gluePair_jointly_surjective _ _ t
    · exact ⟨p, rfl⟩
    · have h3 : gluePairOpensDescApp α β U₁ U₂ pX pY pW hXW hYW j
          (Scheme.gluePairInr _ _ q) ∈
          (Scheme.gluePairInl (α.app j) (β.app j)).opensRange := ht
      rw [gluePairOpensDescApp_inr_apply] at h3
      have h4 : pY.app j q ∈ Scheme.gluePairInr (α.app j) (β.app j) ⁻¹ᵁ
        (Scheme.gluePairInl (α.app j) (β.app j)).opensRange := h3
      have hq : q.1 ∈ U₁ :=
        (hYr j).le ((Scheme.preimage_opensRange_gluePairInl (α.app j) (β.app j)).le h4)
      exact ⟨⟨q.1, hq⟩, Scheme.gluePairInl_eq_gluePairInr_of_val_eq S U₁ U₂ ⟨q.1, hq⟩ q rfl⟩
  · obtain ⟨p, rfl⟩ := ht
    change gluePairOpensDescApp α β U₁ U₂ pX pY pW hXW hYW j (Scheme.gluePairInl _ _ p) ∈
      (Scheme.gluePairInl (α.app j) (β.app j)).opensRange
    rw [gluePairOpensDescApp_inl_apply]
    exact ⟨pX.app j p, rfl⟩

include hS in
/-- The second leg of the glued stages pulls back along the cone to the second open. -/
lemma preimage_opensRange_gluePairFunctorCone_right
    (hXr : ∀ j, pX.app j ⁻¹ᵁ (α.app j).opensRange = U₁.ι ⁻¹ᵁ U₂) (j : J) :
    (gluePairFunctorCone α β U₁ U₂ pX pY pW hXW hYW hS).app j ⁻¹ᵁ
        ((gluePairFunctorInr α β).app j).opensRange = U₂ := by
  refine opens_eq_of_iso_preimage_eq (Scheme.gluePairOpensIso S U₁ U₂ hS) ?_
  rw [← Scheme.Hom.comp_preimage, gluePairOpensIso_hom_gluePairFunctorCone_app,
    Scheme.gluePairOpensIso_hom, Scheme.preimage_gluePairOpensHom_right]
  refine le_antisymm (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · obtain ⟨p, rfl⟩ | ⟨q, rfl⟩ := Scheme.gluePair_jointly_surjective _ _ t
    · have h3 : gluePairOpensDescApp α β U₁ U₂ pX pY pW hXW hYW j
          (Scheme.gluePairInl _ _ p) ∈
          (Scheme.gluePairInr (α.app j) (β.app j)).opensRange := ht
      rw [gluePairOpensDescApp_inl_apply] at h3
      have h4 : pX.app j p ∈ Scheme.gluePairInl (α.app j) (β.app j) ⁻¹ᵁ
        (Scheme.gluePairInr (α.app j) (β.app j)).opensRange := h3
      have hp : p.1 ∈ U₂ :=
        (hXr j).le ((Scheme.preimage_opensRange_gluePairInr (α.app j) (β.app j)).le h4)
      exact ⟨⟨p.1, hp⟩,
        (Scheme.gluePairInl_eq_gluePairInr_of_val_eq S U₁ U₂ p ⟨p.1, hp⟩ rfl).symm⟩
    · exact ⟨q, rfl⟩
  · obtain ⟨q, rfl⟩ := ht
    change gluePairOpensDescApp α β U₁ U₂ pX pY pW hXW hYW j (Scheme.gluePairInr _ _ q) ∈
      (Scheme.gluePairInr (α.app j) (β.app j)).opensRange
    rw [gluePairOpensDescApp_inr_apply]
    exact ⟨pY.app j q, rfl⟩

end Cone

end AlgebraicGeometry

namespace AlgebraicGeometry

/-- The restricted cone over the subdiagram cut out by the images of a natural transformation is
limiting if the corresponding cone over its source is. -/
noncomputable def isLimitCompatibleOpensConeOfIso {J : Type w} [Category.{v} J]
    {D E : J ⥤ Scheme.{u}} (ν : E ⟶ D) [∀ j, IsOpenImmersion (ν.app j)]
    (V : ∀ j, (D.obj j).Opens) (hV : ∀ ⦃j k : J⦄ (u : j ⟶ k), D.map u ⁻¹ᵁ V k = V j)
    (hνV : ∀ j, (ν.app j).opensRange = V j) {c : Cone D} (U : c.pt.Opens)
    (hU : ∀ j, c.π.app j ⁻¹ᵁ V j = U)
    (p : (Functor.const J).obj (U : Scheme.{u}) ⟶ E)
    (hp : ∀ j, U.ι ≫ c.π.app j = p.app j ≫ ν.app j)
    (hlim : IsLimit (Cone.mk (U : Scheme.{u}) p)) :
    IsLimit (compatibleOpensCone D c V hV U hU) :=
  IsLimit.ofIsoLimit
    ((IsLimit.postcomposeHomEquiv (compatibleOpensDiagramIso ν V hV hνV)
      (Cone.mk (U : Scheme.{u}) p)).symm hlim)
    (Cone.ext (Iso.refl _) fun j ↦ by
      change p.app j ≫ (compatibleOpensDiagramIso ν V hV hνV).hom.app j =
        𝟙 _ ≫ (c.π.app j).resLE (V j) U (hU j).ge
      rw [Category.id_comp]
      refine (cancel_mono (Scheme.Opens.ι (V j))).mp ?_
      rw [Category.assoc, Scheme.Hom.resLE_comp_ι, hp j]
      exact congrArg (fun m ↦ p.app j ≫ m)
        (compatibleOpensDiagramIso_hom_app_ι ν V hV hνV j))

section Limit

variable {J : Type w} [Category.{v} J] {Dw Dx Dy : J ⥤ Scheme.{u}} (α : Dw ⟶ Dx) (β : Dw ⟶ Dy)
  [∀ j, IsOpenImmersion (α.app j)] [∀ j, IsOpenImmersion (β.app j)]
  {S : Scheme.{u}} (U₁ U₂ : S.Opens)
  (pX : (Functor.const J).obj (U₁ : Scheme.{u}) ⟶ Dx)
  (pY : (Functor.const J).obj (U₂ : Scheme.{u}) ⟶ Dy)
  (pW : (Functor.const J).obj ((U₁ ⊓ U₂ : S.Opens) : Scheme.{u}) ⟶ Dw)
  (hXW : ∀ j, S.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ pX.app j = pW.app j ≫ α.app j)
  (hYW : ∀ j, S.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂) ≫ pY.app j = pW.app j ≫ β.app j)
  (hS : U₁ ⊔ U₂ = ⊤)
  (hα : ∀ ⦃j k : J⦄ (u : j ⟶ k), Dx.map u ⁻¹ᵁ (α.app k).opensRange = (α.app j).opensRange)
  (hβ : ∀ ⦃j k : J⦄ (u : j ⟶ k), Dy.map u ⁻¹ᵁ (β.app k).opensRange = (β.app j).opensRange)

include hXW hYW hS in
/-- The cone restricted to the intersection of the two opens is the first given cone restricted to
it. -/
lemma ι_gluePairFunctorCone_app_inter (j : J) :
    (U₁ ⊓ U₂ : S.Opens).ι ≫ (gluePairFunctorCone α β U₁ U₂ pX pY pW hXW hYW hS).app j =
      pW.app j ≫ α.app j ≫ Scheme.gluePairInl (α.app j) (β.app j) := by
  rw [← Scheme.homOfLE_ι_assoc S (inf_le_left : U₁ ⊓ U₂ ≤ U₁), ι_gluePairFunctorCone_app_left]
  exact (reassoc_of% (hXW j)) _

include hXW hYW hS hα hβ in
/-- The cone over the glued stages is limiting if the cones from the two opens and from their
intersection are. -/
noncomputable def isLimitGluePairFunctorCone [IsCofiltered J]
    (hXr : ∀ j, pX.app j ⁻¹ᵁ (α.app j).opensRange = U₁.ι ⁻¹ᵁ U₂)
    (hYr : ∀ j, pY.app j ⁻¹ᵁ (β.app j).opensRange = U₂.ι ⁻¹ᵁ U₁)
    (hX : IsLimit (Cone.mk (U₁ : Scheme.{u}) pX))
    (hY : IsLimit (Cone.mk (U₂ : Scheme.{u}) pY))
    (hW : IsLimit (Cone.mk ((U₁ ⊓ U₂ : S.Opens) : Scheme.{u}) pW)) :
    IsLimit (Cone.mk S (gluePairFunctorCone α β U₁ U₂ pX pY pW hXW hYW hS)) := by
  have j₀ : J := (IsCofiltered.nonempty (C := J)).some
  refine isLimitOfCompatibleOpensPair (compatibleOpens_gluePairFunctorInl α β hβ)
    (compatibleOpens_gluePairFunctorInr α β hα)
    (preimage_opensRange_gluePairFunctorCone_left α β U₁ U₂ pX pY pW hXW hYW hS hYr)
    (preimage_opensRange_gluePairFunctorCone_right α β U₁ U₂ pX pY pW hXW hYW hS hXr)
    j₀ (Scheme.gluePair_opensRange_sup (α.app j₀) (β.app j₀)) ?_ ?_ ?_
  · exact isLimitCompatibleOpensConeOfIso (gluePairFunctorInl α β) _
      (compatibleOpens_gluePairFunctorInl α β hβ) (fun _ ↦ rfl)
      (c := Cone.mk S (gluePairFunctorCone α β U₁ U₂ pX pY pW hXW hYW hS)) U₁
      (preimage_opensRange_gluePairFunctorCone_left α β U₁ U₂ pX pY pW hXW hYW hS hYr) pX
      (ι_gluePairFunctorCone_app_left α β U₁ U₂ pX pY pW hXW hYW hS) hX
  · exact isLimitCompatibleOpensConeOfIso (gluePairFunctorInr α β) _
      (compatibleOpens_gluePairFunctorInr α β hα) (fun _ ↦ rfl)
      (c := Cone.mk S (gluePairFunctorCone α β U₁ U₂ pX pY pW hXW hYW hS)) U₂
      (preimage_opensRange_gluePairFunctorCone_right α β U₁ U₂ pX pY pW hXW hYW hS hXr) pY
      (ι_gluePairFunctorCone_app_right α β U₁ U₂ pX pY pW hXW hYW hS) hY
  · exact isLimitCompatibleOpensConeOfIso (α ≫ gluePairFunctorInl α β) _
      (compatibleOpens_gluePairFunctorInter α β hα hβ)
      (fun j ↦ (Scheme.gluePair_opensRange_inf (α.app j) (β.app j)).symm)
      (c := Cone.mk S (gluePairFunctorCone α β U₁ U₂ pX pY pW hXW hYW hS)) (U₁ ⊓ U₂)
      (CompatibleOpensPair.preimage_inf_eq_of_preimage_eq
        (preimage_opensRange_gluePairFunctorCone_left α β U₁ U₂ pX pY pW hXW hYW hS hYr)
        (preimage_opensRange_gluePairFunctorCone_right α β U₁ U₂ pX pY pW hXW hYW hS hXr)) pW
      (ι_gluePairFunctorCone_app_inter α β U₁ U₂ pX pY pW hXW hYW hS) hW

end Limit

end AlgebraicGeometry
