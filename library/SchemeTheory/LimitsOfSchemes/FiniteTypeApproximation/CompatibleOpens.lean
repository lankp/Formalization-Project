/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/FiniteTypeApproximation/CompatibleOpens.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Detecting inverse limits of schemes along a compatible family of opens

Let `D : J ⥤ Scheme` be a diagram of schemes and let `V j ≤ D.obj j` be a family of opens which is
*compatible*, in the sense that `D.map f ⁻¹ᵁ V k = V j` for every `f : j ⟶ k`. Such a family cuts
out a subdiagram `compatibleOpensDiagram` of `D`, and any cone over `D` restricts to a cone
`compatibleOpensCone` over that subdiagram.

## Main results

* `AlgebraicGeometry.isLimitOfCompatibleOpensCover`: a cone over a cofiltered diagram of schemes is
  limiting as soon as there is a family of compatible families of opens which is closed under
  intersection, which covers `D.obj j₀` for some index `j₀`, and each of whose restricted cones is
  limiting.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe v w u

namespace AlgebraicGeometry

variable {J : Type w} [Category.{v} J] (D : J ⥤ Scheme.{u})

/-- The subdiagram of a diagram of schemes `D` cut out by a family of opens `V j ≤ D.obj j` which is
compatible, i.e. satisfies `D.map f ⁻¹ᵁ V k = V j` for all `f : j ⟶ k`. -/
@[reducible] noncomputable def compatibleOpensDiagram (V : ∀ j, (D.obj j).Opens)
    (hV : ∀ ⦃j k : J⦄ (f : j ⟶ k), D.map f ⁻¹ᵁ V k = V j) : J ⥤ Scheme.{u} where
  obj j := V j
  map {_ _} f := (D.map f).resLE _ _ (hV f).ge
  map_id j := by simp [← cancel_mono (Scheme.Opens.ι (V j))]
  map_comp {_ _ l} f g := by
    rw [← cancel_mono (Scheme.Opens.ι (V l)), Category.assoc,
      Scheme.Hom.resLE_comp_resLE_assoc, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι,
      Functor.map_comp]

/-- A cone over a diagram of schemes `D` restricts to a cone over the subdiagram cut out by a
compatible family of opens `V`. The vertex is any open `U` of the vertex of the cone such that
`c.π.app j ⁻¹ᵁ V j = U` for every `j`. -/
@[reducible] noncomputable def compatibleOpensCone (c : Cone D) (V : ∀ j, (D.obj j).Opens)
    (hV : ∀ ⦃j k : J⦄ (f : j ⟶ k), D.map f ⁻¹ᵁ V k = V j)
    (U : c.pt.Opens) (hU : ∀ j, c.π.app j ⁻¹ᵁ V j = U) :
    Cone (compatibleOpensDiagram D V hV) where
  pt := U
  π.app j := (c.π.app j).resLE _ _ (hU j).ge
  π.naturality {_ k} f := by
    refine (Category.id_comp _).trans ?_
    rw [← cancel_mono (Scheme.Opens.ι (V k)), Category.assoc,
      Scheme.Hom.resLE_comp_resLE_assoc, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι,
      c.w f]

variable {D}

section Cover

variable {c : Cone D} {ι : Type*} {V : ι → ∀ j, (D.obj j).Opens} {U : ι → c.pt.Opens}
  (hV : ∀ (a : ι) ⦃j k : J⦄ (f : j ⟶ k), D.map f ⁻¹ᵁ V a k = V a j)
  (hU : ∀ (a : ι) (j : J), c.π.app j ⁻¹ᵁ V a j = U a)

include hV in
/-- For a compatible family of opens, the preimage of `V a j` under the leg at `j` of any cone over
`D` does not depend on `j`. -/
lemma preimage_compatibleOpens_eq [IsCofiltered J] (s : Cone D) (a : ι) (j j' : J) :
    s.π.app j ⁻¹ᵁ V a j = s.π.app j' ⁻¹ᵁ V a j' := by
  obtain ⟨k, f, g, -⟩ := IsCofilteredOrEmpty.cone_objs j j'
  have e (l : J) (h : k ⟶ l) : s.π.app k ⁻¹ᵁ V a k = s.π.app l ⁻¹ᵁ V a l := by
    rw [← hV a h, ← Scheme.Hom.comp_preimage, s.w h]
  rw [← e j f, e j' g]

/-- Hom extensionality for a limiting restricted cone, phrased through `Scheme.Hom.resLE`. -/
lemma hom_ext_resLE (d : ι)
    (hlim : IsLimit (compatibleOpensCone D c (V d) (hV d) (U d) (hU d)))
    {Z : Scheme.{u}} (p q : Z ⟶ (U d).toScheme)
    (h : ∀ j : J, p ≫ (c.π.app j).resLE (V d j) (U d) (hU d j).ge =
      q ≫ (c.π.app j).resLE (V d j) (U d) (hU d j).ge) :
    p = q :=
  hlim.hom_ext h

/-- The lift supplied by a limiting restricted cone, phrased through `Scheme.Hom.resLE`. -/
lemma exists_hom_comp_resLE_eq (d : ι)
    (hlim : IsLimit (compatibleOpensCone D c (V d) (hV d) (U d) (hU d)))
    (s : Cone D) (W : s.pt.Opens) (hW : ∀ j, s.π.app j ⁻¹ᵁ V d j = W) :
    ∃ g : W.toScheme ⟶ (U d).toScheme, ∀ j : J,
      g ≫ (c.π.app j).resLE (V d j) (U d) (hU d j).ge =
        (s.π.app j).resLE (V d j) W (hW j).ge :=
  ⟨hlim.lift (compatibleOpensCone D s (V d) (hV d) W hW),
    hlim.fac (compatibleOpensCone D s (V d) (hV d) W hW)⟩

/-- Two morphisms from an open `W` of the vertex of a cone `s` into the vertex of `c` agree if both
induce the legs of `s` and `W` lies in the locus cut out by a member of the family whose restricted
cone is limiting. -/
lemma hom_ext_of_le_compatibleOpens [IsCofiltered J] {s : Cone D} (d : ι)
    (hlim : IsLimit (compatibleOpensCone D c (V d) (hV d) (U d) (hU d)))
    {W : s.pt.Opens} {j₁ : J} (hW : W ≤ s.π.app j₁ ⁻¹ᵁ V d j₁)
    (α β : W.toScheme ⟶ c.pt)
    (hα : ∀ j, α ≫ c.π.app j = W.ι ≫ s.π.app j)
    (hβ : ∀ j, β ≫ c.π.app j = W.ι ≫ s.π.app j) :
    α = β := by
  obtain ⟨j₀⟩ := IsCofiltered.nonempty (C := J)
  have hWj : W ≤ s.π.app j₀ ⁻¹ᵁ V d j₀ :=
    (preimage_compatibleOpens_eq hV s d j₁ j₀) ▸ hW
  have hrange : ∀ γ : W.toScheme ⟶ c.pt, (∀ j, γ ≫ c.π.app j = W.ι ≫ s.π.app j) →
      Set.range γ.base ⊆ Set.range (U d).ι.base := by
    rintro γ hγ _ ⟨x, rfl⟩
    refine ⟨⟨_, ?_⟩, rfl⟩
    rw [← hU d j₀]
    change (c.π.app j₀).base (γ.base x) ∈ V d j₀
    rw [← Scheme.Hom.comp_apply, hγ j₀, Scheme.Hom.comp_apply]
    exact hWj x.2
  have hfac : ∀ (γ : W.toScheme ⟶ c.pt) (hγ : ∀ j, γ ≫ c.π.app j = W.ι ≫ s.π.app j),
      IsOpenImmersion.lift (U d).ι γ (hrange γ hγ) ≫ (U d).ι = γ := fun _ _ ↦
    IsOpenImmersion.lift_fac _ _ _
  rw [← hfac α hα, ← hfac β hβ]
  congr 1
  refine hom_ext_resLE hV hU d hlim _ _ fun j ↦ ?_
  rw [← cancel_mono (Scheme.Opens.ι (V d j))]
  simp only [Category.assoc, Scheme.Hom.resLE_comp_ι]
  rw [← Category.assoc, ← Category.assoc, hfac α hα, hfac β hβ, hα j, hβ j]

omit [Category.{v} J] in
/-- Morphisms on the members of an open cover that agree on the intersections glue. -/
private theorem exists_ι_comp_eq {T Z : Scheme.{u}} {κ : Type*} (W : κ → T.Opens)
    (hW : IsOpenCover W) (φ : ∀ a, (W a).toScheme ⟶ Z)
    (h : ∀ a b, T.homOfLE (inf_le_left : W a ⊓ W b ≤ W a) ≫ φ a =
      T.homOfLE inf_le_right ≫ φ b) : ∃ θ : T ⟶ Z, ∀ a, (W a).ι ≫ θ = φ a := by
  refine ⟨(T.openCoverOfIsOpenCover W hW).glueMorphisms φ fun a b ↦ ?_,
    (T.openCoverOfIsOpenCover W hW).ι_glueMorphisms φ _⟩
  change pullback.fst (W a).ι (W b).ι ≫ φ a = pullback.snd (W a).ι (W b).ι ≫ φ b
  rw [← cancel_epi (isPullback_opens_inf (W a) (W b)).isoPullback.hom, ← Category.assoc,
    ← Category.assoc]
  exact (congrArg (· ≫ φ a) (IsPullback.isoPullback_hom_fst _)).trans
    ((h a b).trans (congrArg (· ≫ φ b) (IsPullback.isoPullback_hom_snd _)).symm)

include hU in
/-- Limits of schemes are detected on a compatible open cover: a cone `c` over a cofiltered diagram
`D` is limiting if its restrictions to the members `V a` of a family of compatible opens are,
provided the family is closed under intersection and covers one `D.obj j₀`. -/
noncomputable def isLimitOfCompatibleOpensCover [IsCofiltered J]
    (hinf : ∀ a b : ι, ∃ d : ι, ∀ j, V d j = V a j ⊓ V b j)
    (j₀ : J) (hcover : IsOpenCover fun a ↦ V a j₀)
    (hlim : ∀ a : ι, IsLimit (compatibleOpensCone D c (V a) (hV a) (U a) (hU a))) :
    IsLimit c := IsLimit.ofExistsUnique fun s ↦ by
  let W (a : ι) : s.pt.Opens := s.π.app j₀ ⁻¹ᵁ V a j₀
  have hW : IsOpenCover W := IsOpenCover.mk (by
    rw [← Scheme.Hom.preimage_iSup, hcover.iSup_eq_top, Scheme.Hom.preimage_top])
  choose g hg using fun a ↦ exists_hom_comp_resLE_eq hV hU a (hlim a) s (W a) fun j ↦
    preimage_compatibleOpens_eq hV s a j j₀
  have hφ (a : ι) (j : J) : (g a ≫ (U a).ι) ≫ c.π.app j = (W a).ι ≫ s.π.app j := by
    rw [Category.assoc, ← Scheme.Hom.resLE_comp_ι (c.π.app j) (hU a j).ge, ← Category.assoc,
      hg a j, Scheme.Hom.resLE_comp_ι]
  obtain ⟨θ, hθ⟩ := exists_ι_comp_eq W hW (fun a ↦ g a ≫ (U a).ι) fun a b ↦ by
    obtain ⟨d, hd⟩ := hinf a b
    refine hom_ext_of_le_compatibleOpens hV hU d (hlim d) (j₁ := j₀) ?_ _ _ (fun j ↦ ?_) fun j ↦ ?_
    · rw [hd j₀, Scheme.Hom.preimage_inf]
    · rw [Category.assoc, hφ a, ← Category.assoc, Scheme.homOfLE_ι]
    · rw [Category.assoc, hφ b, ← Category.assoc, Scheme.homOfLE_ι]
  have hext {Z : Scheme.{u}} (f₁ f₂ : s.pt ⟶ Z) (h : ∀ a, (W a).ι ≫ f₁ = (W a).ι ≫ f₂) : f₁ = f₂ :=
    (s.pt.openCoverOfIsOpenCover W hW).hom_ext f₁ f₂ h
  refine ⟨θ, fun j ↦ hext _ _ fun a ↦ ?_, fun m hm ↦ hext _ _ fun a ↦ ?_⟩
  · rw [← Category.assoc, hθ a, hφ a j]
  · rw [hθ a]
    refine hom_ext_of_le_compatibleOpens hV hU a (hlim a) (j₁ := j₀) le_rfl _ _ (fun j ↦ ?_) (hφ a)
    rw [Category.assoc, hm j]

end Cover

end AlgebraicGeometry
