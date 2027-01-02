/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Tags.Attribute
public import SchemeTheory.ToricSchemes.FieldDescent
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.Partners
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.PointLocusDescent
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.ToricPartner
import SchemeTheory.Varieties.Defs.Product

/-!
# Fourier–Mukai partners of arithmetic toric varieties

Let `k` be a field with algebraic closure `K`, and let `Y₁` and `Y₂` be proper schemes over `k`
which are Fourier–Mukai partners.  Then `Y₁` is an arithmetic toric variety if and only if `Y₂` is.
The base changes to `K` have the same tori, and a kernel determines an isomorphism of dense open
subschemes over `k` which is equivariant for the action of each torus.

## Main results

* `DCAG.FieldKernels.exists_iso_of_isArithmeticToric`,
  `DCAG.FieldKernels.isArithmeticToric_of_isPartnerKernel`.
* `DCAG.CompleteIntersection.AreFourierMukaiPartners.isArithmeticToric_iff`.

## Tags

arithmetic toric variety, torus, Fourier–Mukai partner
-/

public section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Over
open DCAG.Toric DCAG.CompleteIntersection DCAG.IntegralTransform
open scoped Obj

universe u

namespace DCAG.FieldKernels

attribute [local instance 100000] HasDerivedCategory.standard

/-- The product of a group scheme and a nonempty scheme over a field is nonempty. -/
theorem nonempty_tensorObj_left {k : Type u} [Field k] (T U : Over (Spec (.of k))) [GrpObj T]
    [Nonempty U.left] : Nonempty (T ⊗ U).left := by
  have h1 : Surjective U.hom := ⟨fun x ↦ ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have : Nonempty (𝟙_ (Over (Spec (.of k)))).left := inferInstanceAs (Nonempty (Spec (.of k)))
  obtain ⟨x, -⟩ := (pullback.fst T.hom U.hom).surjective
    ((1 : 𝟙_ (Over (Spec (.of k))) ⟶ T).left (Classical.arbitrary _))
  exact ⟨x⟩

section Closed

variable {K : Type u} [Field K] [IsAlgClosed K] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of K)}
  {f₂ : Y₂ ⟶ Spec (.of K)} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
  {T : Over (Spec (.of K))} [GrpObj T] [IsSplitTorus K T] [ModObj T (Over.mk f₁)]
  (i : T ⟶ Over.mk f₁) [IsToricVariety i]

include i in
/-- Let $V_1$ and $V_2$ be the loci of the points over which the support of the kernel $E$ has
finite fibres, and let $\phi \colon V_1 \to V_2$ be an isomorphism such that $\Phi_E(\mathcal{O}_y)
\cong \mathcal{O}_{\phi(y)}[m]$ for the closed points. If $Y_1$ is a toric variety, then $Y_2$ is a
toric variety with the same torus, $V_1$ and $V_2$ are dense and stable, and $\phi$ is equivariant.
-/
theorem exists_isToricVariety_of_pointLocus_eq {V₁ : Y₁.Opens} {V₂ : Y₂.Opens}
    (h₁ : hE.pointLocusFst = V₁) (h₂ : hE.pointLocusSnd = V₂)
    (φ : overOpen (Z := Over.mk f₁) V₁ ≅ overOpen (Z := Over.mk f₂) V₂) {m : ℤ}
    (hφ : ∀ y : V₁.toScheme, IsClosed ({y} : Set V₁.toScheme) →
      Nonempty ((fourierMukai f₁ f₂ E).obj (skyscraperObj Y₁ (V₁.ι y)) ≅
        (skyscraperObj Y₂ (V₂.ι (φ.hom.left y)))⟦m⟧)) :
    ∃ (_ : ModObj T (Over.mk f₂)) (j : T ⟶ Over.mk f₂)
      (h₁ : IsStable (Z := Over.mk f₁) T V₁) (h₂ : IsStable (Z := Over.mk f₂) T V₂),
      IsToricVariety j ∧ Dense (V₁ : Set Y₁) ∧ Dense (V₂ : Set Y₂) ∧
      (letI := h₁.modObj; letI := h₂.modObj; IsModHom T φ.hom) := by
  subst h₁ h₂
  obtain ⟨a, h₁, h₂, hT, hj, hd₁, hd₂, h⟩ :=
    exists_isToricVariety_of_overIso hE i φ fun y hy ↦ ⟨m, hφ y hy⟩
  exact ⟨a, _, h₁, h₂, hj, hd₁, hd₂, h⟩

include i in
/-- If $Y_1$ is a toric variety, then some fibre over $Y_1$ of the support of $E$ is finite. -/
theorem nonempty_of_pointLocus_eq {V₁ : Y₁.Opens} (h₁ : hE.pointLocusFst = V₁) : Nonempty V₁ := by
  subst h₁
  exact ⟨⟨_, opensRange_le_pointLocusFst hE i ⟨imagePoint (1 : 𝟙_ (Over (Spec (.of K))) ⟶ T), rfl⟩⟩⟩

/-- The product of the torus of a toric variety with a toric variety is integral. -/
theorem isIntegral_tensorObj_of_isToricVariety {T Z₁ Z₂ : Over (Spec (.of K))} [GrpObj T]
    [ModObj T Z₁] [ModObj T Z₂] (i : T ⟶ Z₁) [hi : IsToricVariety i] (j : T ⟶ Z₂)
    [hj : IsToricVariety j] : IsIntegral (T ⊗ Z₂).left := by
  have h1 : IsOpenImmersion i.left := hi.toIsOpenImmersion
  have := hi.toIsVariety
  have := hj.toIsVariety
  have : IsVariety K T.hom := by
    have : Nonempty T.left := ⟨imagePoint (1 : 𝟙_ (Over (Spec (.of K))) ⟶ T)⟩
    have : IsIntegral T.left := isIntegral_of_isOpenImmersion i.left
    have := Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact K Z₁.hom
    have := DCAG.Duality.isNoetherian_of_isOpenImmersion i.left
    have : IsSeparated T.hom := Over.w i ▸ inferInstance
    have : LocallyOfFiniteType T.hom := Over.w i ▸ inferInstance
    have : QuasiCompact T.hom := inferInstance
    exact { }
  exact (isVariety_pullback K T.hom Z₂.hom).toIsIntegral

end Closed

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K] [IsAlgClosure k K]
  {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)} {f₂ : Y₂ ⟶ Spec (.of k)}
  [IsProper f₁] [IsProper f₂] {E : DerivedCategory (pullback f₁ f₂).Modules}

omit [IsAlgClosure k K] in
/-- An open subset is dense if its inverse image in the base change is. -/
theorem dense_of_dense_preimage {Z : Over (Spec (.of k))} {U : Z.left.Opens}
    (h : Dense (SetLike.coe (fieldExtensionProj K Z ⁻¹ᵁ U))) : Dense (U : Set Z.left) := by
  have hs := (fieldExtensionProj K Z).surjective
  have := hs.denseRange.dense_image (fieldExtensionProj K Z).continuous h
  rwa [show SetLike.coe (fieldExtensionProj K Z ⁻¹ᵁ U) = fieldExtensionProj K Z ⁻¹' U from rfl,
    Set.image_preimage_eq _ hs] at this

section Extension

variable (hE : IsPartnerKernel f₁ f₂ E) {T' : Over (Spec (.of K))} [GrpObj T'] [IsSplitTorus K T']
    [a : ModObj T' ((fieldExtension K).obj (Over.mk f₁))]
    (i : T' ⟶ (fieldExtension K).obj (Over.mk f₁)) [hi : IsToricVariety i]

include i in
/-- If the base change of $Y_1$ to $K$ is a toric variety, then the locus of finite fibres has a
point over $K$. -/
theorem nonempty_preimage_pointLocusFst :
    Nonempty (fieldExtensionProj K (Over.mk f₁) ⁻¹ᵁ hE.pointLocusFst) :=
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  let : ModObj T' (Over.mk (pullback.snd f₁ (fieldExtensionMap k K))) := a
  have : IsToricVariety (Z := Over.mk (pullback.snd f₁ (fieldExtensionMap k K))) i := hi
  nonempty_of_pointLocus_eq (hE.baseChange K) (T := T') i (hE.pointLocusFst_baseChange K)

include i in
/-- The base changes to $K$ of the loci of finite fibres are the loci of the base change of $E$.
Hence the base change of $Y_2$ is a toric variety with the same torus as that of $Y_1$, and an
isomorphism of these loci that $E$ induces on the closed points is equivariant. -/
theorem exists_isToricVariety_of_forall_iso
    (φ' : overOpen (fieldExtensionProj K (Over.mk f₁) ⁻¹ᵁ hE.pointLocusFst) ≅
      overOpen (fieldExtensionProj K (Over.mk f₂) ⁻¹ᵁ hE.pointLocusSnd)) {m : ℤ}
    (hφ : ∀ y : (fieldExtensionProj K (Over.mk f₁) ⁻¹ᵁ hE.pointLocusFst).toScheme,
      IsClosed ({y} : Set _) → Nonempty ((fourierMukai (pullback.snd f₁ (fieldExtensionMap k K))
        (pullback.snd f₂ (fieldExtensionMap k K))
          ((derivedPullback (productBaseChangeProj K f₁ f₂)).obj E)).obj
            (skyscraperObj _ (Scheme.Opens.ι _ y)) ≅
        (skyscraperObj _ (Scheme.Opens.ι _ (φ'.hom.left y)))⟦m⟧)) :
    ∃ (_ : ModObj T' ((fieldExtension K).obj (Over.mk f₂)))
      (j : T' ⟶ (fieldExtension K).obj (Over.mk f₂))
      (h₁ : IsStable T' (fieldExtensionProj K (Over.mk f₁) ⁻¹ᵁ hE.pointLocusFst))
      (h₂ : IsStable T' (fieldExtensionProj K (Over.mk f₂) ⁻¹ᵁ hE.pointLocusSnd)),
      IsToricVariety j ∧
      Dense (SetLike.coe (fieldExtensionProj K (Over.mk f₁) ⁻¹ᵁ hE.pointLocusFst)) ∧
      Dense (SetLike.coe (fieldExtensionProj K (Over.mk f₂) ⁻¹ᵁ hE.pointLocusSnd)) ∧
      (letI := h₁.modObj; letI := h₂.modObj; IsModHom T' φ'.hom) :=
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  let : ModObj T' (Over.mk (pullback.snd f₁ (fieldExtensionMap k K))) := a
  have : IsToricVariety (Z := Over.mk (pullback.snd f₁ (fieldExtensionMap k K))) i := hi
  exists_isToricVariety_of_pointLocus_eq (hE.baseChange K) (T := T') i
    (hE.pointLocusFst_baseChange K) (hE.pointLocusSnd_baseChange K) φ' hφ

end Extension

/-- A proper scheme over a field is Noetherian, separated, of finite presentation, quasi-compact and
quasi-separated, as an object over it. -/
private lemma isNoetherian_and_isSeparated_overMk {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsProper f] :
    IsNoetherian (Over.mk f).left ∧ IsSeparated (Over.mk f).hom ∧
      LocallyOfFinitePresentation (Over.mk f).hom ∧ QuasiCompact (Over.mk f).hom ∧
        QuasiSeparated (Over.mk f).hom :=
  ⟨Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact k f,
    inferInstanceAs (IsSeparated f), inferInstanceAs (LocallyOfFinitePresentation f),
    inferInstanceAs (QuasiCompact f), inferInstanceAs (QuasiSeparated f)⟩

/-- **Theorem 5.20 (2) and (3)** (`thm:arithmetic-toric-precise`).

Source statement: "There exist dense open subschemes $U_1 \subseteq Y_1$ and $U_2 \subseteq Y_2$, an
isomorphism $\phi\colon U_1 \to U_2$ over $k$, an invertible sheaf $\mathcal{L}$ on $U_1$, and an
integer $m$ such that $\mathbf{L}j^\ast E \cong \mathbf{R}(\operatorname{id}_{U_1}, \phi)_\ast
\mathcal{L}[m]$. Here $j\colon U_1 \times_k Y_2 \to Y_1 \times_k Y_2$ is the base change along $p_1$
of the inclusion of $U_1$ into $Y_1$, and $(\operatorname{id}_{U_1}, \phi)\colon U_1 \to U_1
\times_k Y_2$ is the graph morphism of the composition of $\phi$ with the inclusion of $U_2$ into
$Y_2$. Moreover, let $T^\prime$ be a torus over $\overline{k}$ such that $Y_1 \times_k
\operatorname{Spec}(\overline{k})$ is a toric variety with torus $T^\prime$. Then there exists an
action of $T^\prime$ on $Y_2 \times_k \operatorname{Spec}(\overline{k})$ with which $Y_2 \times_k
\operatorname{Spec}(\overline{k})$ is a toric variety with torus $T^\prime$. This action can be
chosen such that the base changes of $U_1$ and $U_2$ to $\overline{k}$ are stable under $T^\prime$,
and the base change of $\phi$ to $\overline{k}$ is equivariant for the actions of $T^\prime$.
Suppose that $Y_1$, with an action of a torus $T$ over $k$, is an arithmetic toric variety with
torus $T$. Then there exists an action of $T$ on $Y_2$ with which $Y_2$ is an arithmetic toric
variety with torus $T$. Moreover, $U_1$, $U_2$, and $\phi$ in (2) can be chosen such that $U_1$ and
$U_2$ are stable under $T$ and $\phi$ is equivariant for the actions of $T$."

**The birational map between an arithmetic toric variety and its partner.** Let $Y_1$ be an
arithmetic toric variety over $k$, let $E$ be a kernel that makes $Y_1$ and $Y_2$ Fourier–Mukai
partners, and let $U_i \subseteq Y_i$ be the open subscheme of the points over which
$\operatorname{Supp}(E)$ has finite fibres. Then $U_1$ and $U_2$ are dense, and there are an
isomorphism $\phi \colon U_1 \to U_2$ over $k$, an invertible sheaf $\mathcal{L}$ on $U_1$ and an
integer $m$ such that the restriction of $E$ to $U_1 \times_k Y_2$ is the derived pushforward of
$\mathcal{L}[m]$ along the graph of $\phi$. Moreover:

* for every torus $T'$ over $K$ with which the base change of $Y_1$ is a toric variety, $T'$ acts on
  the base change of $Y_2$ such that this is a toric variety with torus $T'$, the base changes of
  $U_1$ and $U_2$ are stable, and the base change of $\phi$ is equivariant;
* for every torus $T$ over $k$ with which $Y_1$ is an arithmetic toric variety, $T$ acts on $Y_2$
  such that $Y_2$ is an arithmetic toric variety with torus $T$, $U_1$ and $U_2$ are stable, and
  $\phi$ is equivariant.

The same $U_1$, $U_2$ and $\phi$ serve for all tori
$T'$ and $T$; in particular they can be chosen for a given one. -/
@[paper Lan26n "thm:arithmetic-toric-precise" "(2) and (3)"]
theorem exists_iso_of_isArithmeticToric (hE : IsPartnerKernel f₁ f₂ E)
    (h : IsArithmeticToric K (Over.mk f₁)) :
    Dense (hE.pointLocusFst : Set Y₁) ∧ Dense (hE.pointLocusSnd : Set Y₂) ∧
    ∃ (φ : overOpen (Z := Over.mk f₁) hE.pointLocusFst ≅
        overOpen (Z := Over.mk f₂) hE.pointLocusSnd)
      (L : hE.pointLocusFst.toScheme.Modules)
      (_ : DCAG.SheafOfModules.IsInvertible hE.pointLocusFst.toScheme.presheaf
        hE.pointLocusFst.toScheme.ringCatSheaf.2 L) (m : ℤ),
      Nonempty ((derivedPullback (baseChangeInclusion f₁ f₂ hE.pointLocusFst.ι)).obj E ≅
        (derivedPushforward (pullback.lift (f := hE.pointLocusFst.ι ≫ f₁) (g := f₂) (𝟙 _)
          (φ.hom ≫ overOpenι (Z := Over.mk f₂) hE.pointLocusSnd).left
            ((Category.id_comp _).trans
              (Over.w (φ.hom ≫ overOpenι (Z := Over.mk f₂) hE.pointLocusSnd)).symm))).obj
          (((DerivedCategory.singleFunctor _ 0).obj L)⟦m⟧)) ∧
      (∃ φ' : overOpen (fieldExtensionProj K (Over.mk f₁) ⁻¹ᵁ hE.pointLocusFst) ≅
          overOpen (fieldExtensionProj K (Over.mk f₂) ⁻¹ᵁ hE.pointLocusSnd),
        IsBaseChangeOf K φ.hom φ'.hom ∧
        ∀ (T' : Over (Spec (.of K))) [GrpObj T'] [IsSplitTorus K T']
          [ModObj T' ((fieldExtension K).obj (Over.mk f₁))]
          (i : T' ⟶ (fieldExtension K).obj (Over.mk f₁)) [IsToricVariety i],
          ∃ (_ : ModObj T' ((fieldExtension K).obj (Over.mk f₂)))
            (j : T' ⟶ (fieldExtension K).obj (Over.mk f₂))
            (h₁ : IsStable T' (fieldExtensionProj K (Over.mk f₁) ⁻¹ᵁ hE.pointLocusFst))
            (h₂ : IsStable T' (fieldExtensionProj K (Over.mk f₂) ⁻¹ᵁ hE.pointLocusSnd)),
            IsToricVariety j ∧
              letI := h₁.modObj; letI := h₂.modObj; IsModHom T' φ'.hom) ∧
      ∀ (T : Over (Spec (.of k))) [GrpObj T] [IsTorus K T] [ModObj T (Over.mk f₁)],
        IsArithmeticToricVariety K T (Over.mk f₁) →
        ∃ (_ : ModObj T (Over.mk f₂))
          (h₁ : IsStable (Z := Over.mk f₁) T hE.pointLocusFst)
          (h₂ : IsStable (Z := Over.mk f₂) T hE.pointLocusSnd),
          IsArithmeticToricVariety K T (Over.mk f₂) ∧
            letI := h₁.modObj; letI := h₂.modObj; IsModHom T φ.hom := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  obtain ⟨T₀, _, _, _, i₀, hi₀⟩ := h.isToric
  have hne : Nonempty (fieldExtensionProj K (Over.mk f₁) ⁻¹ᵁ hE.pointLocusFst) :=
    nonempty_preimage_pointLocusFst K hE i₀
  have : IsIntegral ((fieldExtension K).obj (Over.mk f₁)).left := hi₀.toIsVariety.toIsIntegral
  have : IsIntegral (fieldExtensionProj K (Over.mk f₁) ⁻¹ᵁ hE.pointLocusFst).toScheme :=
    isIntegral_of_isOpenImmersion (Scheme.Opens.ι _)
  obtain ⟨φ, φ', L, m, hb, hL, he, hs⟩ := hE.exists_iso_pointLocus_of_baseChange K
  have key (T' : Over (Spec (.of K))) [GrpObj T'] [IsSplitTorus K T']
      [ModObj T' ((fieldExtension K).obj (Over.mk f₁))]
      (i : T' ⟶ (fieldExtension K).obj (Over.mk f₁)) [IsToricVariety i] :=
    exists_isToricVariety_of_forall_iso K hE i φ' hs
  obtain ⟨-, -, -, -, -, hd₁, hd₂, -⟩ := key T₀ i₀
  refine ⟨dense_of_dense_preimage K (Z := Over.mk f₁) hd₁,
    dense_of_dense_preimage K (Z := Over.mk f₂) hd₂, φ, L, hL, m, he, ⟨φ', hb, ?_⟩, ?_⟩
  · exact fun T' _ _ _ i _ ↦
      let ⟨a, j, h₁, h₂, hj, _, _, hm⟩ := key T' i; ⟨a, j, h₁, h₂, hj, hm⟩
  · intro T _ hT _ hTY
    let : GrpObj ((fieldExtension K).obj T) := (fieldExtension K).grpObjObj
    have : IsSplitTorus K ((fieldExtension K).obj T) := hT.isSplitTorus
    obtain ⟨i, hi⟩ := hTY.exists_isToricVariety
    obtain ⟨a, j, h₁, h₂, hj, -, -, hm⟩ := key ((fieldExtension K).obj T) i
    have := isIntegral_tensorObj_of_isToricVariety i j
    have : Nonempty (overOpen (Z := Over.mk f₁) hE.pointLocusFst).left :=
      ⟨⟨_, (Classical.choice hne).2⟩⟩
    have := nonempty_tensorObj_left T (overOpen (Z := Over.mk f₁) hE.pointLocusFst)
    obtain ⟨_, _, hf, hc, hs'⟩ := isNoetherian_and_isSeparated_overMk f₂
    obtain ⟨_, _⟩ := IsTorus.locallyOfFiniteType_and_quasiCompact K T
    obtain ⟨b, h₁', h₂', hb', hm'⟩ := exists_modObj_of_isBaseChangeOf hb h₁ h₂ hm
    exact ⟨b, h₁', h₂', ⟨hf, hc, hs', j, hb' ▸ hj⟩, hm'⟩

/-- **Theorem 5.20 (1), last claim** (`thm:arithmetic-toric-precise`).

Source statement: "In fact, the toric varieties $Y_1 \times_k \operatorname{Spec}(\overline{k})$ and
$Y_2 \times_k \operatorname{Spec}(\overline{k})$ over $\overline{k}$ have the same torus."

**The base changes of partners have the same torus.**  Every torus over $K$ with which the base
change of $Y_1$ to the algebraic closure $K$ is a toric variety acts on the base change of $Y_2$
such that this is a toric variety with the same torus. -/
@[paper Lan26n "thm:arithmetic-toric-precise" "(1, last claim)"]
theorem exists_isToricVariety_fieldExtension (hE : IsPartnerKernel f₁ f₂ E)
    {T' : Over (Spec (.of K))} [GrpObj T'] [IsSplitTorus K T']
    [a₁ : ModObj T' ((fieldExtension K).obj (Over.mk f₁))]
    (i : T' ⟶ (fieldExtension K).obj (Over.mk f₁)) [hi : IsToricVariety i] :
    ∃ (_ : ModObj T' ((fieldExtension K).obj (Over.mk f₂)))
      (j : T' ⟶ (fieldExtension K).obj (Over.mk f₂)), IsToricVariety j := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  have hE' := hE.baseChange K
  let : ModObj T' (Over.mk (pullback.snd f₁ (fieldExtensionMap k K))) := a₁
  have : IsToricVariety (Z := Over.mk (pullback.snd f₁ (fieldExtensionMap k K))) i := hi
  obtain ⟨φ, a, -, -, hT, hj, -⟩ := exists_isToricVariety hE' (T := T') i
  exact ⟨a, _, hj⟩

/-- **Theorem 5.20 (1), first claim** (`thm:arithmetic-toric-precise`).

Source statement: "The scheme $Y_2$ is an arithmetic toric variety."

If $E$ is a kernel that makes $Y_1$ and $Y_2$ Fourier–Mukai partners and $Y_1$ is an arithmetic
toric variety, then so is $Y_2$. -/
@[paper Lan26n "thm:arithmetic-toric-precise" "(1, first claim)"]
theorem isArithmeticToric_of_isPartnerKernel (hE : IsPartnerKernel f₁ f₂ E)
    (h : IsArithmeticToric K (Over.mk f₁)) : IsArithmeticToric K (Over.mk f₂) := by
  obtain ⟨T', _, _, _, i, _⟩ := h.isToric
  obtain ⟨a, j, hj⟩ := exists_isToricVariety_fieldExtension K hE i
  exact ⟨inferInstanceAs (LocallyOfFinitePresentation f₂), inferInstanceAs (QuasiCompact f₂),
    inferInstanceAs (QuasiSeparated f₂), T', inferInstance, inferInstance, a, j, hj⟩

/-- The two directions for a given kernel. -/
theorem isArithmeticToric_iff_of_isPartnerKernel (hE : IsPartnerKernel f₁ f₂ E) :
    IsArithmeticToric K (Over.mk f₁) ↔ IsArithmeticToric K (Over.mk f₂) := by
  have := Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact k f₁
  have := Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact k f₂
  have := Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact k (pullback.fst f₁ f₂ ≫ f₁)
  exact ⟨isArithmeticToric_of_isPartnerKernel K hE,
    isArithmeticToric_of_isPartnerKernel K hE.swapKernel_rightKernel⟩

/-- **Theorem 1.1** (`thm:main`).

Source statement: "Let $k$ be a field. Suppose $Y_1$ and $Y_2$ are proper $k$-schemes which are
Fourier--Mukai partners over $k$. Then $Y_1$ is an arithmetic toric variety over $k$ if, and only
if, $Y_2$ is such. In particular, if $k$ is algebraically closed, then toricness is a Fourier--Mukai
invariant."

**Toricness is a Fourier–Mukai invariant.**  Let $Y_1$ and $Y_2$ be proper schemes over a field
$k$ which are Fourier–Mukai partners, and let $K$ be an algebraic closure of $k$.  Then $Y_1$ is an
arithmetic toric variety if and only if $Y_2$ is.  In particular, if $k$ is algebraically closed,
then $Y_1$ is a toric variety if and only if $Y_2$ is. -/
@[paper Lan26n "thm:main"]
theorem _root_.DCAG.CompleteIntersection.AreFourierMukaiPartners.isArithmeticToric_iff
    (h : AreFourierMukaiPartners f₁ f₂) :
    (IsArithmeticToric K (Over.mk f₁) ↔ IsArithmeticToric K (Over.mk f₂)) ∧
      (IsAlgClosed k → (IsToric (Over.mk f₁) ↔ IsToric (Over.mk f₂))) := by
  obtain ⟨E, hE⟩ := areFourierMukaiPartners_iff_exists_isPartnerKernel.1 h
  refine ⟨isArithmeticToric_iff_of_isPartnerKernel K hE, fun _ ↦ ?_⟩
  have : IsAlgClosure k k := ⟨inferInstance, inferInstance⟩
  exact isArithmeticToric_self_iff.symm.trans
    ((isArithmeticToric_iff_of_isPartnerKernel k hE).trans isArithmeticToric_self_iff)

end DCAG.FieldKernels
