/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Tags.Attribute
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation.FlatPullbackVariety
public import SchemeTheory.ToricSchemes.EquivariantTransfer
public import SchemeTheory.ToricSchemes.PseudoRational
public import SchemeTheory.ToricSchemes.SmoothTorus
public import SchemeTheory.Varieties.BirationalForms
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.EquivariantLocus
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.PartnerLocus

import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.NormalPartner

/-!
# Fourier–Mukai partners of toric varieties

Let `Y₁` be a proper toric variety over an algebraically closed field with torus `T`, and let `E` be
a kernel which makes `Y₁` and `Y₂` Fourier–Mukai partners.  Then `T` acts on `Y₂` such that `Y₂` is
a toric variety with torus `T`, and the isomorphism of the open subschemes over which the support of
`E` has finite fibres is equivariant.

## Main results

* `DCAG.FieldKernels.exists_isToricVariety`.

## Tags

toric variety, torus, Fourier–Mukai partner
-/

public section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Over
open DCAG.Toric DCAG.CompleteIntersection DCAG.IntegralTransform

universe u

namespace DCAG.FieldKernels

attribute [local instance 100000] HasDerivedCategory.standard

variable {k : Type u} [Field k] [IsAlgClosed k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)

/-- There is an isomorphism $\phi \colon U_1 \to U_2$ over $k$ between the open subschemes of the
points over which the support of $E$ has finite fibres, such that $\Phi_E$ maps the skyscraper sheaf
of each closed point $y$ of $U_1$ to a shift of the skyscraper sheaf of $\phi(y)$. -/
theorem exists_overIso_pointLocus :
    ∃ φ : overOpen (Z := Over.mk f₁) hE.pointLocusFst ≅
        overOpen (Z := Over.mk f₂) hE.pointLocusSnd,
      ∀ y : hE.pointLocusFst.toScheme, IsClosed ({y} : Set hE.pointLocusFst.toScheme) →
        ∃ m : ℤ, Nonempty ((fourierMukai f₁ f₂ E).obj (skyscraperObj Y₁ (hE.pointLocusFst.ι y)) ≅
          (skyscraperObj Y₂ (hE.pointLocusSnd.ι (φ.hom.left y)))⟦m⟧) := by
  obtain ⟨φ, w, -, s, -, -, hφ, -⟩ := hE.exists_iso_pointLocus
  exact ⟨Over.isoMk φ ((Category.assoc _ _ _).symm.trans w), fun y hy ↦ ⟨s y, hφ y hy⟩⟩

variable {T : Over (Spec (.of k))} [GrpObj T] [IsSplitTorus k T] [ModObj T (Over.mk f₁)]
  (i : T ⟶ Over.mk f₁) [IsToricVariety i]

omit [IsAlgClosed k] [IsSplitTorus k T] in
include i in
/-- The torus of a proper toric variety is integral and Noetherian. -/
theorem isIntegral_and_isNoetherian_of_isToricVariety :
    IsIntegral T.left ∧ AlgebraicGeometry.IsNoetherian T.left := by
  have hi : IsToricVariety i := inferInstance
  have := Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact k f₁
  have : IsIntegral Y₁ := hi.toIsVariety.toIsIntegral
  have : IsOpenImmersion i.left := hi.toIsOpenImmersion
  have : Nonempty T.left := ⟨(1 : 𝟙_ (Over (Spec (.of k))) ⟶ T).left (Classical.arbitrary (Spec _))⟩
  exact ⟨isIntegral_of_isOpenImmersion (Y := Y₁) i.left,
    DCAG.Duality.isNoetherian_of_isOpenImmersion (Y := Y₁) i.left⟩

include i in
/-- If $Y_1$ is a toric variety with torus $T$, then $Y_2$ is a normal variety, $T$ is contained in
$U_1$, and $U_1$ and $U_2$ are dense. -/
theorem isNormal_of_isToricVariety :
    IsVariety k f₂ ∧ IsNormal Y₂ ∧ Set.range i.left ⊆ (hE.pointLocusFst : Set Y₁) ∧
      Dense (hE.pointLocusFst : Set Y₁) ∧ Dense (hE.pointLocusSnd : Set Y₂) := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  have hi : IsToricVariety i := inferInstance
  have : IsVariety k f₁ := hi.toIsVariety
  have : IsNormal Y₁ := hi.toIsNormal
  have : IsIntegral Y₁ := inferInstanceAs (IsIntegral (Over.mk f₁).left)
  have hi' : IsOpenImmersion i.left := hi.toIsOpenImmersion
  have : Nonempty T.left := ⟨imagePoint (1 : 𝟙_ (Over (Spec (.of k))) ⟶ T)⟩
  have hT : Set.range i.left ⊆ (hE.pointLocusFst : Set Y₁) := opensRange_le_pointLocusFst hE i
  have hne : (hE.pointLocusFst : Set Y₁).Nonempty := ⟨_, hT ⟨Classical.arbitrary T.left, rfl⟩⟩
  obtain ⟨d, hd⟩ := exists_topologicalKrullDim_eq_natCast_of_isVariety k f₁
  obtain ⟨hv, hn, hd₂⟩ := isNormal_of_isPartnerKernel hE hd
    (hasPseudoRationalSingularities_of_isToricVariety i hd) hne
  exact ⟨hv, hn, hT, hE.pointLocusFst.2.dense hne, hd₂⟩

/-- Let $\phi \colon U_1 \to U_2$ be an isomorphism with $\Phi_E(\mathcal{O}_y) \cong
\mathcal{O}_{\phi(y)}[m]$ for the closed points $y$ of $U_1$. If $Y_1$ is a toric variety with torus
$T$, then so is $Y_2$, the open subschemes $U_1$ and $U_2$ are dense and stable, and $\phi$ is
equivariant. -/
theorem exists_isToricVariety_of_overIso
    (φ : overOpen (Z := Over.mk f₁) hE.pointLocusFst ≅ overOpen (Z := Over.mk f₂) hE.pointLocusSnd)
    (hφ : ∀ y : hE.pointLocusFst.toScheme, IsClosed ({y} : Set hE.pointLocusFst.toScheme) →
      ∃ m : ℤ, Nonempty ((fourierMukai f₁ f₂ E).obj (skyscraperObj Y₁ (hE.pointLocusFst.ι y)) ≅
        (skyscraperObj Y₂ (hE.pointLocusSnd.ι (φ.hom.left y)))⟦m⟧)) :
    ∃ (_ : ModObj T (Over.mk f₂))
      (h₁ : IsStable (Z := Over.mk f₁) T hE.pointLocusFst)
      (h₂ : IsStable (Z := Over.mk f₂) T hE.pointLocusSnd)
      (hT : Set.range i.left ⊆ (hE.pointLocusFst : Set Y₁)),
      IsToricVariety (liftOverOpen i hE.pointLocusFst hT ≫ φ.hom ≫
        overOpenι (Z := Over.mk f₂) hE.pointLocusSnd) ∧
      Dense (hE.pointLocusFst : Set Y₁) ∧ Dense (hE.pointLocusSnd : Set Y₂) ∧
      (letI := h₁.modObj; letI := h₂.modObj; IsModHom T φ.hom) := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  obtain ⟨hv, hn, hT, hd₁, hd₂⟩ := isNormal_of_isToricVariety hE i
  obtain ⟨_, _⟩ := isIntegral_and_isNoetherian_of_isToricVariety i
  have : Smooth T.hom := smooth_of_isSplitTorus T
  have : IsSeparated (Over.mk f₂).hom := inferInstanceAs (IsSeparated f₂)
  have : LocallyOfFiniteType (Over.mk f₂).hom := inferInstanceAs (LocallyOfFiniteType f₂)
  have : QuasiCompact (Over.mk f₂).hom := inferInstanceAs (QuasiCompact f₂)
  have : IsVariety k (Over.mk f₂).hom := hv
  have : IsIntegral Y₂ := inferInstanceAs (IsIntegral (Over.mk f₂).left)
  have : IsNormal (Over.mk f₂).left := hn
  have : IsReduced Y₂ := inferInstance
  obtain ⟨a, -, h₁, h₂, h⟩ := exists_modObj_forall_iso f₁ f₂ E T hE
  have hf : LocallyOfFiniteType (overOpen (Z := Over.mk f₁) hE.pointLocusFst).hom :=
    inferInstanceAs (LocallyOfFiniteType (hE.pointLocusFst.ι ≫ f₁))
  have hφ' := h φ.hom fun y ↦ hφ _ (isClosed_imagePoint y)
  refine ⟨a, h₁, h₂, hT, ?_, hd₁, hd₂, hφ'⟩
  let := h₁.modObj
  let := h₂.modObj
  have := h₂.isModHom_overOpenι
  have h3 : IsIso φ.hom.left := inferInstanceAs (IsIso ((Over.forget _).map φ.hom))
  have : IsOpenImmersion (φ.hom ≫ overOpenι (Z := Over.mk f₂) hE.pointLocusSnd).left := by
    rw [Over.comp_left]
    exact inferInstanceAs (IsOpenImmersion (φ.hom.left ≫ hE.pointLocusSnd.ι))
  exact IsToricVariety.comp_of_isModHom (Z := Over.mk f₁) (Z' := Over.mk f₂) i h₁ hT _
    inferInstance

/-- **Theorem 5.15** (`thm:toric-precise`).

Source statement: "Let $\phi\colon U_1 \to U_2$ be the isomorphism of Proposition 3.15. Then there
exists an action of $T$ on $Y_2$ with the following properties: (1) With this action, $Y_2$ is a
toric variety with torus $T$. (2) We have $T \subseteq U_1$. Moreover, $U_1 \subseteq Y_1$ and $U_2
\subseteq Y_2$ are dense and stable under $T$. (3) The isomorphism $\phi$ is equivariant for the
actions of $T$. (4) For every closed point $y$ of $U_1$, $\Phi_E$ maps the skyscraper sheaf of $y$
to a shift of the skyscraper sheaf of $\phi(y)$."

The isomorphism `φ` is the one of `IsPartnerKernel.exists_iso_pointLocus` (Proposition 3.15),
between the loci of the points that $\Phi_E$ and its inverse map to shifted points; (4) determines
it. -/
@[paper Lan26n "thm:toric-precise"]
theorem exists_isToricVariety :
    ∃ (φ : overOpen (Z := Over.mk f₁) hE.pointLocusFst ≅
        overOpen (Z := Over.mk f₂) hE.pointLocusSnd)
      (_ : ModObj T (Over.mk f₂))
      (h₁ : IsStable (Z := Over.mk f₁) T hE.pointLocusFst)
      (h₂ : IsStable (Z := Over.mk f₂) T hE.pointLocusSnd)
      (hT : Set.range i.left ⊆ (hE.pointLocusFst : Set Y₁)),
      IsToricVariety (liftOverOpen i hE.pointLocusFst hT ≫ φ.hom ≫
        overOpenι (Z := Over.mk f₂) hE.pointLocusSnd) ∧
      Dense (hE.pointLocusFst : Set Y₁) ∧ Dense (hE.pointLocusSnd : Set Y₂) ∧
      (letI := h₁.modObj; letI := h₂.modObj; IsModHom T φ.hom) ∧
      ∀ y : hE.pointLocusFst.toScheme, IsClosed ({y} : Set hE.pointLocusFst.toScheme) →
        ∃ m : ℤ, Nonempty ((fourierMukai f₁ f₂ E).obj (skyscraperObj Y₁ (hE.pointLocusFst.ι y)) ≅
          (skyscraperObj Y₂ (hE.pointLocusSnd.ι (φ.hom.left y)))⟦m⟧) := by
  obtain ⟨φ, hφ⟩ := exists_overIso_pointLocus hE
  obtain ⟨a, h₁, h₂, hT, h, hd₁, hd₂, hm⟩ := exists_isToricVariety_of_overIso hE i φ hφ
  exact ⟨φ, a, h₁, h₂, hT, h, hd₁, hd₂, hm, hφ⟩

end DCAG.FieldKernels
