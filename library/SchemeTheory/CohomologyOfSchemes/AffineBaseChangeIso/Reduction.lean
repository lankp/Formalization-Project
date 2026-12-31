/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineBaseChangeIso/Reduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Affine
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Local

/-!
# Base change of direct images along affine morphisms

* `DCAG.AlgebraicGeometry.AffineBaseChangeIso.isIso_baseChangeNatTrans_of_isAffineHom`: the base
  change morphism `g^* f_* F ⟶ f'_* g'^* F` of a cartesian square with `f` affine is an isomorphism
  for every quasi-coherent module `F`.
* `DCAG.AlgebraicGeometry.AffineBaseChangeIso.baseChangeIso`: the isomorphism `g^* f_* F ≅ f'_* g'^*
  F`.

## References

* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open CategoryTheory.TwoSquare
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.AffineBaseChangeIso

variable {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}

/-- Whether the base change morphism of a commutative square is an isomorphism on a module does not
change when the horizontal morphisms are replaced by equal ones. -/
lemma isIso_baseChangeNatTrans_congr {g'₁ g'₂ : X' ⟶ X} {g₁ g₂ : S' ⟶ S}
    (e' : g'₁ = g'₂) (e : g₁ = g₂) (w₁ : g'₁ ≫ f = f' ≫ g₁) (w₂ : g'₂ ≫ f = f' ≫ g₂)
    (M : X.Modules) (h : IsIso ((AffinePushforward.baseChangeNatTrans w₁).app M)) :
    IsIso ((AffinePushforward.baseChangeNatTrans w₂).app M) := by
  subst e'
  subst e
  exact h

section Inner

/-- The preimage of an open of `S'` over an open `V` of `S` lies over the preimage of `V`. -/
lemma preimage_le_preimage (w : g' ≫ f = f' ≫ g) {V : S.Opens} {V' : S'.Opens}
    (hle : V' ≤ g ⁻¹ᵁ V) :
    f' ⁻¹ᵁ V' ≤ g' ⁻¹ᵁ (f ⁻¹ᵁ V) := by
  rw [← Scheme.Hom.comp_preimage, w, Scheme.Hom.comp_preimage]
  exact f'.preimage_mono hle

/-- The restriction of a commutative square to an open `V` of `S` and an open `V'` of `S'` over `V`.
-/
lemma innerSquare (w : g' ≫ f = f' ≫ g) {V : S.Opens} {V' : S'.Opens}
    (hle : V' ≤ g ⁻¹ᵁ V) :
    g'.resLE (f ⁻¹ᵁ V) (f' ⁻¹ᵁ V') (preimage_le_preimage w hle) ≫ (f ∣_ V) =
      (f' ∣_ V') ≫ g.resLE V V' hle := by
  rw [← cancel_mono V.ι]
  simp [w]

/-- The restriction of a cartesian square to an open `V` of `S` and an open `V'` of `S'` over `V` is
cartesian. -/
lemma innerIsPullback (hw : IsPullback g' f' f g) {V : S.Opens} {V' : S'.Opens}
    (hle : V' ≤ g ⁻¹ᵁ V) :
    IsPullback (g'.resLE (f ⁻¹ᵁ V) (f' ⁻¹ᵁ V') (preimage_le_preimage hw.w hle))
      (f' ∣_ V') (f ∣_ V) (g.resLE V V' hle) := by
  have h := Scheme.Hom.isPullback_resLE hw (US := V) (UT := V') (UX := f ⁻¹ᵁ V)
    hle le_rfl (UY := f' ⁻¹ᵁ V')
    (inf_eq_right.mpr (preimage_le_preimage hw.w hle)).symm
  rw [Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.resLE_eq_morphismRestrict] at h
  exact h

end Inner

section Reduce

/-- Let `V'` be an open of `S'` over an open `V` of `S`. If the base change morphism of the
restriction to `V` and `V'` is an isomorphism on the restriction of `F`, that of the restriction to
`V'` is an isomorphism on `F`. -/
theorem isIso_baseChangeNatTrans_comp_restrictSquare (hw : IsPullback g' f' f g)
    (F : X.Modules) {V : S.Opens} {V' : S'.Opens} (hle : V' ≤ g ⁻¹ᵁ V)
    (H : IsIso ((AffinePushforward.baseChangeNatTrans (innerSquare hw.w hle)).app
      ((Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).obj F))) :
    IsIso ((AffinePushforward.baseChangeNatTrans
      (comp_square hw.w (AffineBaseChange.restrictSquare f' V'))).app F) := by
  have hB : IsIso ((AffinePushforward.baseChangeNatTrans
      (comp_square (AffineBaseChange.restrictSquare f V) (innerSquare hw.w hle))).app F) := by
    rw [baseChangeNatTrans_comp_square_app (AffineBaseChange.restrictSquare f V)
      (innerSquare hw.w hle)]
    have h₁ : IsIso ((Scheme.Modules.pullbackComp (g.resLE V V' hle) V.ι).inv.app
        ((Scheme.Modules.pushforward f).obj F)) := inferInstance
    have h₂ : IsIso ((Scheme.Modules.pullback (g.resLE V V' hle)).map
        ((AffinePushforward.baseChangeNatTrans
          (AffineBaseChange.restrictSquare f V)).app F)) := by
      have := AffineBaseChange.isIso_baseChangeNatTrans_restrictSquare f V F
      exact Functor.map_isIso _ _
    have h₄ : IsIso ((Scheme.Modules.pushforward (f' ∣_ V')).map
        ((Scheme.Modules.pullbackComp
          (g'.resLE (f ⁻¹ᵁ V) (f' ⁻¹ᵁ V') (preimage_le_preimage hw.w hle))
          (f ⁻¹ᵁ V).ι).hom.app F)) := Functor.map_isIso _ _
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₁
      (@IsIso.comp_isIso _ _ _ _ _ _ _ h₂ (@IsIso.comp_isIso _ _ _ _ _ _ _ H h₄))
  exact isIso_baseChangeNatTrans_congr
    (Scheme.Hom.resLE_comp_ι g' (preimage_le_preimage hw.w hle))
    (Scheme.Hom.resLE_comp_ι g hle) _ _ F hB

/-- **Stacks 02KG.** For a cartesian square of schemes with `f` affine, the base change morphism
`g^* f_* F ⟶ f'_* g'^* F` is an isomorphism for every quasi-coherent module `F`. -/
@[stacks 02KG "affine base change"]
theorem isIso_baseChangeNatTrans_of_isAffineHom (hw : IsPullback g' f' f g) [IsAffineHom f]
    (F : X.Modules) [F.IsQuasicoherent] :
    IsIso ((AffinePushforward.baseChangeNatTrans hw.w).app F) := by
  have hf' : IsAffineHom f' :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hw inferInstance
  refine isIso_baseChangeNatTrans_of_cover hw.w F _
    (S'.isBasis_affineOpens.isOpenCover_mem_and_le
      (S.isBasis_affineOpens.isOpenCover.comap g.base.hom)) ?_
  rintro ⟨⟨V', ⟨V, hV⟩⟩, hV', hle⟩
  have hVa : IsAffineOpen V := hV
  have hV'a : IsAffineOpen V' := hV'
  have hqc : ((Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).obj F).IsQuasicoherent :=
    AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback _ F
  have h1 : IsAffine (f' ⁻¹ᵁ V').toScheme := hV'a.preimage f'
  have h2 : IsAffine (f ⁻¹ᵁ V).toScheme := hVa.preimage f
  have h3 : IsAffine (V' : Scheme.{u}) := hV'a
  have h4 : IsAffine (V : Scheme.{u}) := hVa
  exact isIso_baseChangeNatTrans_comp_restrictSquare hw F hle
    (isIso_baseChangeNatTrans_of_affine (innerIsPullback hw hle) _)

/-- The isomorphism `q^* p_* G ≅ p'_* q'^* G` for a cartesian square with `p` affine and a
quasi-coherent module `G`. -/
noncomputable def baseChangeIso {Y' Y T' T : Scheme.{u}} (q' : Y' ⟶ Y) (p' : Y' ⟶ T') (p : Y ⟶ T)
    (q : T' ⟶ T) (h : IsPullback q' p' p q) (hp : IsAffineHom p) (G : Y.Modules)
    (hG : G.IsQuasicoherent) :
    (Scheme.Modules.pullback q).obj ((Scheme.Modules.pushforward p).obj G) ≅
      (Scheme.Modules.pushforward p').obj ((Scheme.Modules.pullback q').obj G) :=
  @asIso _ _ _ _ _ (isIso_baseChangeNatTrans_of_isAffineHom h G)

end Reduce

end DCAG.AlgebraicGeometry.AffineBaseChangeIso

end
