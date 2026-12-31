/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Tags.Attribute
public import SchemeTheory.ToricSchemes.StableOpen
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.InducedAction
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.PointLocusIso

/-!
# The locus of points is stable, and its isomorphism is equivariant

Let $Y_1$ and $Y_2$ be proper schemes over an algebraically closed field $k$ which are
Fourier–Mukai partners given by $E$, and let $G$ be a smooth connected group scheme of finite type
which acts on $Y_1$, hence on $Y_2$. Let $U_i \subseteq Y_i$ be the open subscheme of the points
over which $\operatorname{Supp}(E)$ has finite fibre, and $\phi \colon U_1 \to U_2$ the isomorphism
with $\Phi_E(\mathcal{O}_y) \cong \mathcal{O}_{\phi(y)}[\varsigma(y)]$.

## Main results

* `DCAG.FieldKernels.isStable_pointLocusFst`,
  `DCAG.FieldKernels.isStable_pointLocusSnd`: $U_1$ and $U_2$ are stable under $G$.
* `DCAG.FieldKernels.isModHom_of_forall_iso`: $\phi$ is equivariant.
* `DCAG.FieldKernels.exists_modObj_forall_iso`: the action on $Y_2$ with these properties.

## Tags

Fourier–Mukai partner, group action, equivariant morphism
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Over
open DCAG.Toric DCAG.CompleteIntersection DCAG.IntegralTransform

universe u

namespace DCAG.FieldKernels

attribute [local instance 100000] HasDerivedCategory.standard

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules}
  {G : Over (Spec (.of k))} [GrpObj G] [ModObj G (Over.mk f₁)]

/-- A rational point with image in an open subset factors through the open subset. -/
theorem exists_comp_overOpenι_eq [IsAlgClosed k] {Z : Over (Spec (.of k))}
    [LocallyOfFiniteType Z.hom] {W : Z.left.Opens} (z : 𝟙_ (Over (Spec (.of k))) ⟶ Z)
    (hz : imagePoint z ∈ W) : ∃ w : 𝟙_ (Over (Spec (.of k))) ⟶ overOpen W, w ≫ overOpenι W = z := by
  have h1 : LocallyOfFiniteType (overOpen W).hom :=
    inferInstanceAs (LocallyOfFiniteType (W.ι ≫ Z.hom))
  have h2 : IsClosed ({⟨imagePoint z, hz⟩} : Set (overOpen W).left) := by
    refine (congrArg IsClosed (Set.ext fun x : W ↦ ?_)).mpr
      ((isClosed_imagePoint z).preimage W.ι.continuous)
    exact Subtype.ext_iff
  obtain ⟨w, hw⟩ := exists_imagePoint_eq (X := overOpen W) h2
  exact ⟨w, imagePoint_injective (congrArg W.ι hw)⟩

/-- The transform of a rational point of $U_1$ is a shift of a rational point of $U_2$. -/
theorem exists_imagePoint_mem_snd [IsAlgClosed k] (hE : IsPartnerKernel f₁ f₂ E)
    (y : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk f₁)
    (hy : imagePoint y ∈ hE.pointLocusFst) :
    ∃ (y' : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk f₂) (m : ℤ),
      imagePoint y' ∈ hE.pointLocusSnd ∧
      Nonempty ((fourierMukai f₁ f₂ E).obj (skyscraperObj Y₁ (imagePoint y)) ≅
        (skyscraperObj Y₂ (imagePoint y'))⟦m⟧) := by
  obtain ⟨φ, w, -, s, -, -, h, -⟩ := hE.exists_iso_pointLocus
  have h1 : LocallyOfFiniteType (Over.mk f₁).hom := inferInstanceAs (LocallyOfFiniteType f₁)
  have h2 : LocallyOfFiniteType (overOpen (Z := Over.mk f₁) hE.pointLocusFst).hom :=
    inferInstanceAs (LocallyOfFiniteType (hE.pointLocusFst.ι ≫ f₁))
  obtain ⟨z, rfl⟩ := exists_comp_overOpenι_eq y hy
  let φ' : overOpen (Z := Over.mk f₁) hE.pointLocusFst ⟶
    overOpen (Z := Over.mk f₂) hE.pointLocusSnd :=
      Over.homMk φ.hom ((Category.assoc _ _ _).symm.trans w)
  exact ⟨(z ≫ φ') ≫ overOpenι (Z := Over.mk f₂) _, s (imagePoint z),
    (φ.hom (imagePoint z)).2, h _ (isClosed_imagePoint z)⟩

/-- Every rational point of $U_2$ is, up to a shift, the transform of a rational point of $U_1$. -/
theorem exists_imagePoint_mem_fst [IsAlgClosed k] (hE : IsPartnerKernel f₁ f₂ E)
    (y' : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk f₂)
    (hy' : imagePoint y' ∈ hE.pointLocusSnd) :
    ∃ (y : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk f₁) (m : ℤ),
      imagePoint y ∈ hE.pointLocusFst ∧
      Nonempty ((fourierMukai f₁ f₂ E).obj (skyscraperObj Y₁ (imagePoint y)) ≅
        (skyscraperObj Y₂ (imagePoint y'))⟦m⟧) := by
  obtain ⟨φ, w, -, s, -, -, h, -⟩ := hE.exists_iso_pointLocus
  have h1 : LocallyOfFiniteType (Over.mk f₂).hom := inferInstanceAs (LocallyOfFiniteType f₂)
  have h2 : LocallyOfFiniteType (overOpen (Z := Over.mk f₁) hE.pointLocusFst).hom :=
    inferInstanceAs (LocallyOfFiniteType (hE.pointLocusFst.ι ≫ f₁))
  obtain ⟨z, rfl⟩ := exists_comp_overOpenι_eq y' hy'
  let φ' : overOpen (Z := Over.mk f₂) hE.pointLocusSnd ⟶
    overOpen (Z := Over.mk f₁) hE.pointLocusFst :=
    Over.homMk φ.inv (φ.inv_comp_eq.2 ((Category.assoc _ _ _).symm.trans w).symm)
  have h3 : φ.hom (imagePoint (z ≫ φ')) = imagePoint z :=
    congr($(φ.inv_hom_id) (imagePoint z))
  obtain ⟨e⟩ := h _ (isClosed_imagePoint (z ≫ φ'))
  rw [h3] at e
  exact ⟨(z ≫ φ') ≫ overOpenι (Z := Over.mk f₁) _, _, (φ.inv (imagePoint z)).2, ⟨e⟩⟩

variable [AlgebraicGeometry.IsNoetherian Y₁] [AlgebraicGeometry.IsNoetherian Y₂]

section Stable

variable [IsAlgClosed k] (hE : IsPartnerKernel f₁ f₂ E) [LocallyOfFiniteType G.hom]
  [ModObj G (Over.mk f₂)]
  (h : ∀ (l : 𝟙_ (Over (Spec (.of k))) ⟶ G) (y : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk f₂),
    Nonempty ((translationTransform f₁ f₂ E l).obj (skyscraperObj Y₂ (imagePoint y)) ≅
      skyscraperObj Y₂ (imagePoint (y ≫ ModObj.translate (Over.mk f₂) l))))
include h

omit [LocallyOfFiniteType G.hom] in
/-- The rational points of $U_1$ are stable under the rational points of $G$. -/
theorem imagePoint_translate_mem_fst (l : 𝟙_ (Over (Spec (.of k))) ⟶ G)
    (y : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk f₁)
    (hy : imagePoint y ∈ hE.pointLocusFst) :
    imagePoint (y ≫ ModObj.translate (Over.mk f₁) l) ∈
      hE.pointLocusFst := by
  have h1 : LocallyOfFiniteType (Over.mk f₁).hom := inferInstanceAs (LocallyOfFiniteType f₁)
  have h2 : LocallyOfFiniteType (Over.mk f₂).hom := inferInstanceAs (LocallyOfFiniteType f₂)
  obtain ⟨y', m, -, ⟨e⟩⟩ := exists_imagePoint_mem_snd hE y hy
  exact (hE.mem_pointLocusFst_iff (isClosed_imagePoint _)).2
    ⟨_, isClosed_imagePoint _, m, nonempty_fourierMukai_translate_iso hE l y y' (h l y') e⟩

/-- The open subscheme $U_1$ is stable under $G$. -/
theorem isStable_pointLocusFst :
    IsStable (Z := Over.mk f₁) G hE.pointLocusFst :=
  have : LocallyOfFiniteType (Over.mk f₁).hom := inferInstanceAs (LocallyOfFiniteType f₁)
  isStable_of_forall_imagePoint_mem (imagePoint_translate_mem_fst hE h)

/-- The open subscheme $U_2$ is stable under $G$. -/
theorem isStable_pointLocusSnd :
    IsStable (Z := Over.mk f₂) G hE.pointLocusSnd := by
  have h2 : LocallyOfFiniteType (Over.mk f₂).hom := inferInstanceAs (LocallyOfFiniteType f₂)
  refine isStable_of_forall_imagePoint_mem fun l y' hy' ↦ ?_
  obtain ⟨y, m, hy, ⟨e⟩⟩ := exists_imagePoint_mem_fst hE y' hy'
  obtain ⟨e1⟩ := nonempty_fourierMukai_translate_iso hE l y y' (h l y') e
  obtain ⟨z, n, hz, ⟨e2⟩⟩ := exists_imagePoint_mem_snd hE _
    (imagePoint_translate_mem_fst hE h l y hy)
  have h3 := eq_of_skyscraperObj_shift_iso_shift (X := Y₂) (isClosed_imagePoint _)
    (isClosed_imagePoint z) (e1.symm ≪≫ e2)
  exact (congrArg (· ∈ hE.pointLocusSnd) h3).mpr hz

/-- A morphism $\phi \colon U_1 \to U_2$ with $\Phi_E(\mathcal{O}_y) \cong \mathcal{O}_{\phi(y)}[m]$
for every rational point $y$ is equivariant. -/
theorem isModHom_of_forall_iso [IsReduced G.left] [IsReduced Y₂]
    (h₁ : IsStable (Z := Over.mk f₁) G hE.pointLocusFst)
    (h₂ : IsStable (Z := Over.mk f₂) G hE.pointLocusSnd)
    (φ : overOpen (Z := Over.mk f₁) hE.pointLocusFst ⟶
      overOpen (Z := Over.mk f₂) hE.pointLocusSnd)
    (hφ : ∀ y, ∃ m : ℤ, Nonempty ((fourierMukai f₁ f₂ E).obj
        (skyscraperObj Y₁ (imagePoint (y ≫ overOpenι (Z := Over.mk f₁) _))) ≅
      (skyscraperObj Y₂ (imagePoint (y ≫ φ ≫ overOpenι (Z := Over.mk f₂) _)))⟦m⟧)) :
    letI := h₁.modObj
    letI := h₂.modObj
    IsModHom G φ := by
  let := h₁.modObj
  let := h₂.modObj
  have i1 := h₁.isModHom_overOpenι
  have i2 := h₂.isModHom_overOpenι
  have hf2 : LocallyOfFiniteType (Over.mk f₂).hom := inferInstanceAs (LocallyOfFiniteType f₂)
  have hl1 : LocallyOfFiniteType (overOpen (Z := Over.mk f₁) hE.pointLocusFst).hom :=
    inferInstanceAs (LocallyOfFiniteType (hE.pointLocusFst.ι ≫ f₁))
  have hl2 : LocallyOfFiniteType (overOpen (Z := Over.mk f₂) hE.pointLocusSnd).hom :=
    inferInstanceAs (LocallyOfFiniteType (hE.pointLocusSnd.ι ≫ f₂))
  have hs2 : IsSeparated (overOpen (Z := Over.mk f₂) hE.pointLocusSnd).hom :=
    inferInstanceAs (IsSeparated (hE.pointLocusSnd.ι ≫ f₂))
  have hr : IsReduced (overOpen (Z := Over.mk f₁) hE.pointLocusFst).left := by
    obtain ⟨ψ, -⟩ := hE.exists_iso_pointLocus
    exact isReduced_of_isOpenImmersion ψ.hom
  refine isModHom_of_forall_translate_comp φ fun t ↦ Over.hom_ext_of_points fun y ↦ ?_
  rw [← cancel_mono (overOpenι (Z := Over.mk f₂) _)]
  obtain ⟨m, ⟨e⟩⟩ := hφ y
  obtain ⟨n, ⟨e'⟩⟩ := hφ (y ≫ ModObj.translate _ t)
  obtain ⟨e1⟩ := nonempty_fourierMukai_translate_iso hE t _ _ (h t _) e
  have h3 : (y ≫ ModObj.translate _ t) ≫ overOpenι (Z := Over.mk f₁) _ =
      (y ≫ overOpenι (Z := Over.mk f₁) _) ≫ ModObj.translate (Over.mk f₁) t := by
    rw [Category.assoc, ModObj.translate_comp, Category.assoc]
  rw [h3] at e'
  have h4 := imagePoint_injective (X := Over.mk f₂) (eq_of_skyscraperObj_shift_iso_shift (X := Y₂)
    (isClosed_imagePoint _) (isClosed_imagePoint _) (e'.symm ≪≫ e1))
  simp only [Category.assoc] at h4 ⊢
  rw [h4, ModObj.translate_comp]

end Stable

variable (f₁ f₂ E G) in
/-- **Proposition 5.14** (`prop:action`).

Source statement: "there exists an action $\mu_2\colon G \times_k Y_2 \to Y_2$ of $G$ on $Y_2$ such
that $\Theta_\lambda(\mathbf{R}(\iota_{y^\prime})_\ast
\mathcal{O}_{\operatorname{Spec}(\kappa(y^\prime))}) \cong
\mathbf{R}(\iota_{\mu_2(\lambda,y^\prime)})_\ast
\mathcal{O}_{\operatorname{Spec}(\kappa(\mu_2(\lambda,y^\prime)))}$ for all closed points $\lambda$
of $G$ and $y^\prime$ of $Y_2$. Moreover, the open subsets $U_1$ and $U_2$ are stable under $G$, and
$\phi\colon U_1 \to U_2$ is equivariant for the actions of $G$."

**The action on a Fourier–Mukai partner and the locus of points.** Let $Y_1$ and $Y_2$ be proper
schemes over an algebraically closed field which are Fourier–Mukai partners given by $E$, with $Y_2$
reduced, and let a smooth connected group scheme $G$ of finite type act on $Y_1$. There is an action
of $G$ on $Y_2$ with $\Theta_\lambda(\mathcal{O}_y) \cong \mathcal{O}_{\lambda y}$ for all points
$\lambda$ of $G$ and $y$ of $Y_2$. The open subschemes $U_1$ and $U_2$, the loci of the points that
$\Phi_E$ and its inverse map to shifted points (`IsPartnerKernel.pointLocusFst`,
`IsPartnerKernel.pointLocusSnd`), are stable under $G$, and every morphism $\phi \colon U_1 \to U_2$
over $k$ with $\Phi_E(\mathcal{O}_y) \cong \mathcal{O}_{\phi(y)}[m]$ for some $m$ at each point $y$
of $U_1$ is equivariant; the isomorphism $U_1 \cong U_2$ of `IsPartnerKernel.exists_iso_pointLocus`
(Proposition 3.15) is such a morphism.  The closed points $y$ are given as the morphisms
$\operatorname{Spec} k \to Y$ over $k$. -/
@[paper Lan26n "prop:action"]
theorem exists_modObj_forall_iso [IsAlgClosed k] [Smooth G.hom] [QuasiCompact G.hom]
    [ConnectedSpace G.left] [IsReduced Y₂] (hE : IsPartnerKernel f₁ f₂ E) :
    ∃ _ : ModObj G (Over.mk f₂),
      (∀ (l : 𝟙_ (Over (Spec (.of k))) ⟶ G) (y : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk f₂),
        Nonempty ((translationTransform f₁ f₂ E l).obj (skyscraperObj Y₂ (imagePoint y)) ≅
          skyscraperObj Y₂ (imagePoint (y ≫ ModObj.translate (Over.mk f₂) l)))) ∧
      ∃ (h₁ : IsStable (Z := Over.mk f₁) G hE.pointLocusFst)
        (h₂ : IsStable (Z := Over.mk f₂) G hE.pointLocusSnd),
        letI := h₁.modObj
        letI := h₂.modObj
        ∀ φ : overOpen (Z := Over.mk f₁) hE.pointLocusFst ⟶
            overOpen (Z := Over.mk f₂) hE.pointLocusSnd,
          (∀ y, ∃ m : ℤ, Nonempty ((fourierMukai f₁ f₂ E).obj
              (skyscraperObj Y₁ (imagePoint (y ≫ overOpenι (Z := Over.mk f₁) _))) ≅
            (skyscraperObj Y₂ (imagePoint (y ≫ φ ≫ overOpenι (Z := Over.mk f₂) _)))⟦m⟧)) →
          IsModHom G φ := by
  have hG := isVariety_of_smooth_of_grpObj G
  obtain ⟨i, h⟩ := exists_modObj_translationTransform f₁ f₂ E G hE
  exact ⟨i, h, isStable_pointLocusFst hE h, isStable_pointLocusSnd hE h,
    fun φ hφ ↦ isModHom_of_forall_iso hE h _ _ φ hφ⟩

end DCAG.FieldKernels
