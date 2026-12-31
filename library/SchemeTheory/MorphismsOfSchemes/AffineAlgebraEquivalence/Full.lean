/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineAlgebraEquivalence2/Full.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Gluing
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.AffineOpenHom
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Faithful

/-!
# Fullness of the algebra of an affine morphism

Let `Y` be affine over `S`. Every homomorphism of algebras `q_* 𝒪_Y ⟶ p_* 𝒪_X` comes from a morphism
`X ⟶ Y` over `S`. It is glued from morphisms over the affine opens of `S`.

## Main definitions

* `DCAG.AffineAlgebraEquivalence.localHom`: the morphism `p⁻¹V ⟶ Y` over an affine open `V` of `S`.
* `DCAG.AffineAlgebraEquivalence.overHomOfAlgebraHom`: the morphism `X ⟶ Y` over `S` of a
  homomorphism of algebras.
* `DCAG.AffineAlgebraEquivalence.equivalenceOfEssSurj`: the functor `X ↦ f_* 𝒪_X` as an equivalence,
  if it is essentially surjective.

## Main results

* `DCAG.AffineAlgebraEquivalence.pushforwardAlgebraMap_overHomOfAlgebraHom`: the homomorphism of
  algebras of `overHomOfAlgebraHom ψ` is `ψ`.
* `DCAG.AffineAlgebraEquivalence.full_affinePushforwardAlgebraFunctor`,
  `DCAG.AffineAlgebraEquivalence.full_affineQuasicoherentPushforwardFunctor`: the functor `X ↦ f_*
  𝒪_X` on schemes affine over `S` is full.

## References

* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace DCAG.AffineAlgebraEquivalence

/-! ### The canonical isomorphisms and restriction -/

/-- The isomorphisms `Γ(X, W) ≅ Γ(W, ⊤)` commute with restriction to a smaller open. -/
theorem ιTopIso_comp_homOfLE_appTop {X : Scheme.{u}} {W W' : X.Opens} (h : W' ≤ W) :
    ιTopIso W ≫ (X.homOfLE h).appTop =
      X.presheaf.map (homOfLE h).op ≫ ιTopIso W' := by
  have e₂ : (⊤ : (W'.toScheme).Opens) ≤ X.homOfLE h ⁻¹ᵁ ⊤ := le_top
  have h₁ : ιTopIso W ≫ (X.homOfLE h).appTop
      = (X.homOfLE h ≫ W.ι).appLE W ⊤ (le_preimage_of_comp_ι _) := by
    rw [← appLE_top_top (X.homOfLE h) e₂]
    exact Scheme.Hom.appLE_comp_appLE (X.homOfLE h) W.ι W ⊤ ⊤ W.ι_preimage_self.ge e₂
  rw [h₁, appLE_congr_hom (X.homOfLE_ι h) (le_preimage_of_comp_ι _)
    (W'.ι_preimage_self.ge.trans (W'.ι.preimage_mono h))]
  exact (Scheme.Hom.map_appLE W'.ι W'.ι_preimage_self.ge (homOfLE h).op).symm

/-! ### The local morphisms attached to an algebra map -/

section

variable {S : Scheme.{u}} {X Y : Over S}
  (ψ : pushforwardAlgebra Y.hom ⟶ pushforwardAlgebra X.hom)

/-- A homomorphism of algebras on sections over an open `V` of `S`: a ring map `Γ(Y, q⁻¹V) ⟶ Γ(X,
p⁻¹V)`. -/
noncomputable abbrev algHomApp (V : S.Opens) :
    Γ(Y.left, Y.hom ⁻¹ᵁ V) ⟶ Γ(X.left, X.hom ⁻¹ᵁ V) :=
  ψ.right.hom.app (op V)

/-- A homomorphism of algebras commutes with the maps from `Γ(S, V)`. -/
theorem algHomApp_w (V : S.Opens) :
    Y.hom.app V ≫ algHomApp ψ V = X.hom.app V :=
  congrArg (fun α ↦ α.hom.app (op V)) (Under.w ψ)

/-- A homomorphism of algebras commutes with restriction to a smaller open of `S`. -/
theorem algHomApp_naturality {V V' : S.Opens} (h : V' ≤ V) :
    Y.left.presheaf.map (homOfLE (Y.hom.preimage_mono h)).op ≫ algHomApp ψ V' =
      algHomApp ψ V ≫ X.left.presheaf.map (homOfLE (X.hom.preimage_mono h)).op :=
  ψ.right.hom.naturality (homOfLE h).op

variable [IsAffineHom Y.hom]

/-- The morphism `p⁻¹V ⟶ Y` of a homomorphism of algebras, for an affine open `V` of `S`. -/
noncomputable def localHom {V : S.Opens} (hV : IsAffineOpen V) :
    (X.hom ⁻¹ᵁ V).toScheme ⟶ Y.left :=
  homOfAppLE (hV.preimage Y.hom) (X.hom ⁻¹ᵁ V).toScheme
    (algHomApp ψ V ≫ ιTopIso (X.hom ⁻¹ᵁ V))

/-- The morphism `localHom ψ hV` lands in the preimage of `V`. -/
theorem localHom_le_preimage {V : S.Opens} (hV : IsAffineOpen V) :
    (⊤ : ((X.hom ⁻¹ᵁ V).toScheme).Opens) ≤ localHom ψ hV ⁻¹ᵁ (Y.hom ⁻¹ᵁ V) :=
  homOfAppLE_le_preimage _ _ _

/-- On sections over the preimage of `V`, the morphism `localHom ψ hV` is `ψ`. -/
theorem localHom_appLE {V : S.Opens} (hV : IsAffineOpen V) :
    (localHom ψ hV).appLE (Y.hom ⁻¹ᵁ V) ⊤ (localHom_le_preimage ψ hV) =
      algHomApp ψ V ≫ ιTopIso (X.hom ⁻¹ᵁ V) :=
  homOfAppLE_appLE _ _ _

/-- The morphism `localHom ψ hV` is a morphism over `S`. -/
theorem localHom_comp_hom {V : S.Opens} (hV : IsAffineOpen V) :
    localHom ψ hV ≫ Y.hom = (X.hom ⁻¹ᵁ V).ι ≫ X.hom := by
  have h₁ : (⊤ : ((X.hom ⁻¹ᵁ V).toScheme).Opens) ≤ (localHom ψ hV ≫ Y.hom) ⁻¹ᵁ V := by
    rw [Scheme.Hom.comp_preimage]; exact localHom_le_preimage ψ hV
  have h₂ : (⊤ : ((X.hom ⁻¹ᵁ V).toScheme).Opens) ≤ ((X.hom ⁻¹ᵁ V).ι ≫ X.hom) ⁻¹ᵁ V := by
    rw [Scheme.Hom.comp_preimage, (X.hom ⁻¹ᵁ V).ι_preimage_self]
  refine eq_of_appLE_eq hV h₁ h₂ ?_
  have e₁ : (localHom ψ hV ≫ Y.hom).appLE V ⊤ h₁
      = Y.hom.appLE V (Y.hom ⁻¹ᵁ V) le_rfl ≫
        (localHom ψ hV).appLE (Y.hom ⁻¹ᵁ V) ⊤ (localHom_le_preimage ψ hV) :=
    (Scheme.Hom.appLE_comp_appLE _ Y.hom V (Y.hom ⁻¹ᵁ V) ⊤ le_rfl _).symm
  have e₂ : ((X.hom ⁻¹ᵁ V).ι ≫ X.hom).appLE V ⊤ h₂
      = X.hom.appLE V (X.hom ⁻¹ᵁ V) le_rfl ≫ ιTopIso (X.hom ⁻¹ᵁ V) :=
    (Scheme.Hom.appLE_comp_appLE _ X.hom V (X.hom ⁻¹ᵁ V) ⊤ le_rfl _).symm
  rw [e₁, e₂, localHom_appLE, Scheme.Hom.appLE_eq_app, Scheme.Hom.appLE_eq_app,
    ← Category.assoc, algHomApp_w ψ V]

/-- For affine opens `V' ≤ V` of `S`, the restriction of `localHom ψ hV` to the preimage of `V'` is
`localHom ψ hV'`. -/
theorem homOfLE_comp_localHom {V V' : S.Opens} (hV : IsAffineOpen V)
    (hV' : IsAffineOpen V') (h : V' ≤ V) :
    X.left.homOfLE (X.hom.preimage_mono h) ≫ localHom ψ hV = localHom ψ hV' := by
  have hU : Y.hom ⁻¹ᵁ V' ≤ Y.hom ⁻¹ᵁ V := Y.hom.preimage_mono h
  have h₁ : (⊤ : ((X.hom ⁻¹ᵁ V').toScheme).Opens) ≤
      (X.left.homOfLE (X.hom.preimage_mono h) ≫ localHom ψ hV) ⁻¹ᵁ (Y.hom ⁻¹ᵁ V) := by
    rw [Scheme.Hom.comp_preimage,
      ← Scheme.Hom.preimage_top (X.left.homOfLE (X.hom.preimage_mono h))]
    exact (X.left.homOfLE (X.hom.preimage_mono h)).preimage_mono (localHom_le_preimage ψ hV)
  refine eq_of_appLE_eq (hV.preimage Y.hom) h₁
    ((localHom_le_preimage ψ hV').trans ((localHom ψ hV').preimage_mono hU)) ?_
  have e₂ : (⊤ : ((X.hom ⁻¹ᵁ V').toScheme).Opens) ≤
      X.left.homOfLE (X.hom.preimage_mono h) ⁻¹ᵁ ⊤ := le_top
  have e₁ : (X.left.homOfLE (X.hom.preimage_mono h) ≫ localHom ψ hV).appLE
        (Y.hom ⁻¹ᵁ V) ⊤ h₁
      = (localHom ψ hV).appLE (Y.hom ⁻¹ᵁ V) ⊤ (localHom_le_preimage ψ hV) ≫
        (X.left.homOfLE (X.hom.preimage_mono h)).appTop := by
    rw [← appLE_top_top _ e₂]
    exact (Scheme.Hom.appLE_comp_appLE _ (localHom ψ hV) (Y.hom ⁻¹ᵁ V) ⊤ ⊤ _ e₂).symm
  have e₃ : Y.left.presheaf.map (homOfLE hU).op ≫
        (localHom ψ hV').appLE (Y.hom ⁻¹ᵁ V') ⊤ (localHom_le_preimage ψ hV')
      = (localHom ψ hV').appLE (Y.hom ⁻¹ᵁ V) ⊤
        ((localHom_le_preimage ψ hV').trans ((localHom ψ hV').preimage_mono hU)) :=
    Scheme.Hom.map_appLE _ (localHom_le_preimage ψ hV') (homOfLE hU).op
  rw [e₁, ← e₃, localHom_appLE, localHom_appLE, Category.assoc,
    ιTopIso_comp_homOfLE_appTop (X.hom.preimage_mono h), ← Category.assoc,
    ← Category.assoc, algHomApp_naturality ψ h]

/-! ### Agreement of the local morphisms on overlaps -/

/-- For affine opens `W ≤ V` of `S` and a morphism `q : Z ⟶ p⁻¹V`, the restriction of `q ≫ localHom
ψ hV` to the preimage of `W` factors through `localHom ψ hW`. -/
theorem resLE_comp_localHom {Z : Scheme.{u}} {V W : S.Opens} (hV : IsAffineOpen V)
    (hW : IsAffineOpen W) (hWV : W ≤ V) (p : Z ⟶ X.left)
    (q : Z ⟶ (X.hom ⁻¹ᵁ V).toScheme) (hq : q ≫ (X.hom ⁻¹ᵁ V).ι = p) :
    (p ⁻¹ᵁ (X.hom ⁻¹ᵁ W)).ι ≫ q ≫ localHom ψ hV =
      p.resLE (X.hom ⁻¹ᵁ W) (p ⁻¹ᵁ (X.hom ⁻¹ᵁ W)) le_rfl ≫ localHom ψ hW := by
  have hr : p.resLE (X.hom ⁻¹ᵁ W) (p ⁻¹ᵁ (X.hom ⁻¹ᵁ W)) le_rfl ≫ (X.hom ⁻¹ᵁ W).ι =
      (p ⁻¹ᵁ (X.hom ⁻¹ᵁ W)).ι ≫ p := Scheme.Hom.resLE_comp_ι p le_rfl
  have hrq : p.resLE (X.hom ⁻¹ᵁ W) (p ⁻¹ᵁ (X.hom ⁻¹ᵁ W)) le_rfl ≫
      X.left.homOfLE (X.hom.preimage_mono hWV) = (p ⁻¹ᵁ (X.hom ⁻¹ᵁ W)).ι ≫ q := by
    rw [← cancel_mono (X.hom ⁻¹ᵁ V).ι]
    simp only [Category.assoc, X.left.homOfLE_ι, hr, hq]
  rw [← Category.assoc, ← hrq, Category.assoc, homOfLE_comp_localHom ψ hV hW hWV]

/-- The morphisms of two affine opens of `S` agree on the intersection of the preimages. -/
theorem localHom_comp_eq {Z : Scheme.{u}} {V V' : S.Opens} (hV : IsAffineOpen V)
    (hV' : IsAffineOpen V') {q : Z ⟶ (X.hom ⁻¹ᵁ V).toScheme}
    {q' : Z ⟶ (X.hom ⁻¹ᵁ V').toScheme}
    (hq : q ≫ (X.hom ⁻¹ᵁ V).ι = q' ≫ (X.hom ⁻¹ᵁ V').ι) :
    q ≫ localHom ψ hV = q' ≫ localHom ψ hV' := by
  refine Scheme.hom_ext_of_forall _ _ fun z ↦ ?_
  have hz1 : (q ≫ (X.hom ⁻¹ᵁ V).ι).base z ∈ X.hom ⁻¹ᵁ V :=
    le_preimage_of_comp_ι q (show z ∈ (⊤ : Z.Opens) from trivial)
  have hz2 : (q ≫ (X.hom ⁻¹ᵁ V).ι).base z ∈ X.hom ⁻¹ᵁ V' := by
    rw [hq]
    exact le_preimage_of_comp_ι q' (show z ∈ (⊤ : Z.Opens) from trivial)
  obtain ⟨W, hW, hzW, hWle⟩ := Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens
    (show X.hom.base ((q ≫ (X.hom ⁻¹ᵁ V).ι).base z) ∈ V ⊓ V' from ⟨hz1, hz2⟩)
  refine ⟨(q ≫ (X.hom ⁻¹ᵁ V).ι) ⁻¹ᵁ (X.hom ⁻¹ᵁ W), hzW, ?_⟩
  rw [resLE_comp_localHom ψ hV hW (hWle.trans inf_le_left) _ q rfl]
  exact (resLE_comp_localHom ψ hV' hW (hWle.trans inf_le_right) _ q' hq.symm).symm

/-! ### Gluing the local morphisms -/

/-- The open cover of a scheme over `S` by the preimages of the affine opens of `S`. -/
noncomputable def affinePreimageCover (X : Over S) : X.left.OpenCover :=
  Scheme.openCoverOfIsOpenCover X.left _
    (X.hom.iSup_preimage_eq_top (iSup_affineOpens_eq_top S))

/-- The morphism `X ⟶ Y` glued from the morphisms `localHom ψ`. -/
noncomputable def gluedHom : X.left ⟶ Y.left :=
  (affinePreimageCover X).glueMorphisms (fun V ↦ localHom ψ V.2)
    fun _ _ ↦ localHom_comp_eq ψ _ _ Limits.pullback.condition

/-- The restriction of `gluedHom ψ` to the preimage of an affine open is `localHom ψ`. -/
@[simp]
theorem ι_comp_gluedHom (V : S.affineOpens) :
    (X.hom ⁻¹ᵁ (V : S.Opens)).ι ≫ gluedHom ψ = localHom ψ V.2 :=
  (affinePreimageCover X).ι_glueMorphisms _ _ V

/-- The morphism `gluedHom ψ` is a morphism over `S`. -/
theorem gluedHom_comp_hom : gluedHom ψ ≫ Y.hom = X.hom := by
  refine (affinePreimageCover X).hom_ext _ _ fun (V : S.affineOpens) ↦ ?_
  change (X.hom ⁻¹ᵁ (V : S.Opens)).ι ≫ gluedHom ψ ≫ Y.hom
    = (X.hom ⁻¹ᵁ (V : S.Opens)).ι ≫ X.hom
  rw [← Category.assoc, ι_comp_gluedHom]
  exact localHom_comp_hom ψ V.2

/-- The morphism `X ⟶ Y` over `S` of a homomorphism of algebras, for `Y` affine over `S`. -/
noncomputable def overHomOfAlgebraHom : X ⟶ Y :=
  Over.homMk (gluedHom ψ) (gluedHom_comp_hom ψ)

/-- On sections over the preimage of an affine open, `gluedHom ψ` is `ψ`. -/
theorem gluedHom_appLE {V : S.Opens} (hV : IsAffineOpen V) :
    (gluedHom ψ).appLE (Y.hom ⁻¹ᵁ V) (X.hom ⁻¹ᵁ V)
        (preimage_le_preimage_preimage (overHomOfAlgebraHom ψ) V) = algHomApp ψ V := by
  have hle : (⊤ : ((X.hom ⁻¹ᵁ V).toScheme).Opens) ≤
      ((X.hom ⁻¹ᵁ V).ι ≫ gluedHom ψ) ⁻¹ᵁ (Y.hom ⁻¹ᵁ V) := by
    rw [Scheme.Hom.comp_preimage, ← (X.hom ⁻¹ᵁ V).ι_preimage_self]
    exact (X.hom ⁻¹ᵁ V).ι.preimage_mono
      (preimage_le_preimage_preimage (overHomOfAlgebraHom ψ) V)
  have key : (gluedHom ψ).appLE (Y.hom ⁻¹ᵁ V) (X.hom ⁻¹ᵁ V)
        (preimage_le_preimage_preimage (overHomOfAlgebraHom ψ) V) ≫ ιTopIso (X.hom ⁻¹ᵁ V)
      = algHomApp ψ V ≫ ιTopIso (X.hom ⁻¹ᵁ V) :=
    calc (gluedHom ψ).appLE (Y.hom ⁻¹ᵁ V) (X.hom ⁻¹ᵁ V)
          (preimage_le_preimage_preimage (overHomOfAlgebraHom ψ) V) ≫ ιTopIso (X.hom ⁻¹ᵁ V)
        = ((X.hom ⁻¹ᵁ V).ι ≫ gluedHom ψ).appLE (Y.hom ⁻¹ᵁ V) ⊤ hle :=
          Scheme.Hom.appLE_comp_appLE (X.hom ⁻¹ᵁ V).ι (gluedHom ψ) (Y.hom ⁻¹ᵁ V)
            (X.hom ⁻¹ᵁ V) ⊤ _ (X.hom ⁻¹ᵁ V).ι_preimage_self.ge
      _ = (localHom ψ hV).appLE (Y.hom ⁻¹ᵁ V) ⊤ (localHom_le_preimage ψ hV) :=
          appLE_congr_hom (ι_comp_gluedHom ψ ⟨V, hV⟩) hle (localHom_le_preimage ψ hV)
      _ = algHomApp ψ V ≫ ιTopIso (X.hom ⁻¹ᵁ V) := localHom_appLE ψ hV
  exact (cancel_mono (ιTopIso (X.hom ⁻¹ᵁ V))).mp key

/-- The homomorphism of algebras of `overHomOfAlgebraHom ψ` is `ψ`. -/
theorem pushforwardAlgebraMap_overHomOfAlgebraHom :
    pushforwardAlgebraMap (overHomOfAlgebraHom ψ) = ψ := by
  have hbasis : Opens.IsBasis (Set.range fun V : S.affineOpens ↦ (V : S.Opens)) := by
    simpa using S.isBasis_affineOpens
  ext1
  apply Sheaf.hom_ext
  refine TopCat.Sheaf.hom_ext (pushforwardAlgebra Y.hom).right.obj
    (pushforwardAlgebra X.hom).right hbasis fun V ↦ ?_
  rw [pushforwardAlgebraMap_app (overHomOfAlgebraHom ψ) (V : S.Opens)
    (preimage_le_preimage_preimage (overHomOfAlgebraHom ψ) (V : S.Opens))]
  exact gluedHom_appLE ψ V.2

end

/-! ### Fullness of the pushforward functor -/

/-- The functor `X ↦ f_* 𝒪_X` on schemes affine over `S` is full. -/
instance full_affinePushforwardAlgebraFunctor (S : Scheme.{u}) :
    (affinePushforwardAlgebraFunctor S).Full where
  map_surjective {X Y} f := by
    have hX : IsAffineHom (unop X).obj.hom := X.unop.property
    have hX' : IsAffineHom (unop ((IsAffineHomOver S).ι.op.obj X)).hom := X.unop.property
    exact ⟨(ObjectProperty.homMk (overHomOfAlgebraHom f)).op,
      pushforwardAlgebraMap_overHomOfAlgebraHom f⟩

/-- The functor `X ↦ f_* 𝒪_X` from schemes affine over `S` to quasi-coherent `𝒪_S`-algebras is full.
-/
instance full_affineQuasicoherentPushforwardFunctor (S : Scheme.{u}) :
    (affineQuasicoherentPushforwardFunctor S).Full :=
  Functor.Full.of_comp_faithful_iso (affineQuasicoherentPushforwardFunctorCompι S)

/-- If the functor `X ↦ f_* 𝒪_X` is essentially surjective, it is an anti-equivalence between
schemes affine over `S` and quasi-coherent `𝒪_S`-algebras. -/
noncomputable def equivalenceOfEssSurj (S : Scheme.{u})
    [(affineQuasicoherentPushforwardFunctor S).EssSurj] :
    (AffineOver S)ᵒᵖ ≌ QuasicoherentAlgebra S :=
  have : (affineQuasicoherentPushforwardFunctor S).IsEquivalence := { }
  (affineQuasicoherentPushforwardFunctor S).asEquivalence

end DCAG.AffineAlgebraEquivalence
