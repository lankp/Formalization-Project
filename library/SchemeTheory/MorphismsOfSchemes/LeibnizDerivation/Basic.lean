/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LeibnizDerivation/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.DiagonalDerivation.Basic

/-!
# The canonical derivation with values in the conormal sheaf of the diagonal

Let `f : X ⟶ S` be a morphism of schemes with diagonal `Δ`. The section `p₂^♯ b - p₁^♯ b` lies in
the ideal sheaf of `Δ`, and its class in the conormal sheaf is a derivation in `b` relative to `S`.

## Main definitions

* `DCAG.LeibnizDerivation.chart`: the open `p₁⁻¹U ⊓ p₂⁻¹U` of `Δ.coborderRange`, for an open `U` of
  `X`.
* `DCAG.LeibnizDerivation.deltaIdealSection`: the section `p₂^♯ b - p₁^♯ b` of the ideal sheaf.
* `DCAG.LeibnizDerivation.cls`: its class in the conormal sheaf.

## Main results

* `DCAG.LeibnizDerivation.cls_add`, `DCAG.LeibnizDerivation.cls_mul`: additivity and the Leibniz
  rule.
* `DCAG.LeibnizDerivation.cls_appLE_eq_zero`: the class vanishes for sections from `S`.
* `DCAG.LeibnizDerivation.cls_restrict`: the class commutes with restriction.

## References

* [Stacks Project, Tag 08S2](https://stacks.math.columbia.edu/tag/08S2)
* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.LeibnizDerivation

/-- The ring `Γ(Y, V)` as the ring that acts on the sections of a sheaf of modules over `V`. -/
noncomputable abbrev xRing {Y : Scheme.{u}} (V : Y.Opens) : RingCat.{u} :=
  (structureSheafRing Y.toLocallyRingedSpace.toRingedSpace).obj.obj (.op V)

/-- A function on `V` as an element of `xRing V`. -/
abbrev toXRing {Y : Scheme.{u}} {V : Y.Opens} (r : Γ(Y, V)) : xRing V := r

/-- If `r₁` and `r₂` are retractions of `g`, then `g^♯` maps `r₂^♯ b - r₁^♯ b` to zero. -/
theorem app_delta_eq_zero {Z P : Scheme.{u}} (g : Z ⟶ P) {r₁ r₂ : P ⟶ Z}
    (hr₁ : g ≫ r₁ = 𝟙 Z) (hr₂ : g ≫ r₂ = 𝟙 Z) (U : Z.Opens) (W : P.Opens)
    (h₁ : W ≤ r₁ ⁻¹ᵁ U) (h₂ : W ≤ r₂ ⁻¹ᵁ U) (b : Γ(Z, U)) :
    (g.app W).hom (DCAG.DiagonalDerivation.delta r₁ r₂ U W h₁ h₂ b) = 0 := by
  have hWU : g ⁻¹ᵁ W ≤ U := by
    have h : g ⁻¹ᵁ W ≤ g ⁻¹ᵁ (r₁ ⁻¹ᵁ U) := g.preimage_mono h₁
    have e : g ⁻¹ᵁ (r₁ ⁻¹ᵁ U) = U := congrArg (fun m : Z ⟶ Z ↦ m ⁻¹ᵁ U) hr₁
    exact e ▸ h
  have key : ∀ (r : P ⟶ Z) (h : W ≤ r ⁻¹ᵁ U), g ≫ r = 𝟙 Z →
      (g.app W).hom ((r.appLE U W h).hom b) =
        (Z.presheaf.map (homOfLE hWU).op).hom b := by
    intro r h hgr
    have happ : Scheme.Hom.app g W = g.appLE W (g ⁻¹ᵁ W) le_rfl := Scheme.Hom.app_eq_appLE _
    refine Eq.trans (congr($(happ) ((r.appLE U W h).hom b))) ?_
    exact DCAG.DiagonalConormal.appLE_retraction hgr U W (g ⁻¹ᵁ W) h le_rfl hWU b
  rw [DCAG.DiagonalDerivation.delta_eq, map_sub, key r₂ h₂ hr₂, key r₁ h₁ hr₁, sub_self]

/-- For a section `r` with `k^♯ r = 0`, the section of the ideal sheaf of `k` with image `r` in the
structure sheaf. -/
noncomputable def idealSection {A B : Scheme.{u}} (k : A ⟶ B) (O : B.Opens) (r : Γ(B, O))
    (hr : (k.app O).hom r = 0) :
    (DCAG.ClosedImmersion.idealSheaf k.toLRSHom.toShHom).val.obj (.op O) :=
  ((DCAG.Conormal.AffineCotangent.Sections.exists_idealSheaf_section_iff k O r).2 hr).choose

/-- The image of `idealSection k O r hr` in the structure sheaf is `r`. -/
theorem ι_idealSection {A B : Scheme.{u}} (k : A ⟶ B) (O : B.Opens) (r : Γ(B, O))
    (hr : (k.app O).hom r = 0) :
    (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
        (structureSheafHom k.toLRSHom.toShHom))).val.app (.op O) (idealSection k O r hr) = r :=
  ((DCAG.Conormal.AffineCotangent.Sections.exists_idealSheaf_section_iff k O r).2 hr).choose_spec

/-! ### The open `p₁⁻¹U ⊓ p₂⁻¹U` -/

section Chart

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- For an open `U` of `X`, the open `p₁⁻¹U ⊓ p₂⁻¹U` of `Δ.coborderRange`. -/
noncomputable def chart (U : X.Opens) : (pullback.diagonal f).coborderRange.toScheme.Opens :=
  (((pullback.diagonal f).coborderRange.ι ≫ pullback.fst f f) ⁻¹ᵁ U) ⊓
    (((pullback.diagonal f).coborderRange.ι ≫ pullback.snd f f) ⁻¹ᵁ U)

/-- The open `chart f U` is contained in the preimage of `U` under the first projection. -/
theorem chart_le_fst (U : X.Opens) :
    chart f U ≤ ((pullback.diagonal f).coborderRange.ι ≫ pullback.fst f f) ⁻¹ᵁ U :=
  inf_le_left

/-- The open `chart f U` is contained in the preimage of `U` under the second projection. -/
theorem chart_le_snd (U : X.Opens) :
    chart f U ≤ ((pullback.diagonal f).coborderRange.ι ≫ pullback.snd f f) ⁻¹ᵁ U :=
  inf_le_right

/-- The preimage of `chart f U` under the diagonal is `U`. -/
theorem chart_preimage (U : X.Opens) :
    (pullback.diagonal f).liftCoborder ⁻¹ᵁ chart f U = U := by
  have key : ∀ p : (pullback.diagonal f).coborderRange.toScheme ⟶ X,
      (pullback.diagonal f).liftCoborder ≫ p = 𝟙 X →
        (pullback.diagonal f).liftCoborder ⁻¹ᵁ (p ⁻¹ᵁ U) = U :=
    fun p hp ↦ congrArg (fun m : X ⟶ X ↦ m ⁻¹ᵁ U) hp
  rw [chart, Scheme.Hom.preimage_inf, key _ (DCAG.DiagonalConormal.liftCoborder_comp_fst f),
    key _ (DCAG.DiagonalConormal.liftCoborder_comp_snd f), inf_idem]

/-- The open `U` is contained in the preimage of `chart f U` under the diagonal. -/
theorem le_chart_preimage (U : X.Opens) :
    U ≤ (pullback.diagonal f).liftCoborder ⁻¹ᵁ chart f U :=
  (chart_preimage f U).ge

/-- The preimage of `chart f U` under the diagonal is contained in `U`. -/
theorem chart_preimage_le (U : X.Opens) :
    (pullback.diagonal f).liftCoborder ⁻¹ᵁ chart f U ≤ U :=
  (chart_preimage f U).le

/-- The open `chart f U` is monotone in `U`. -/
theorem chart_mono {U U' : X.Opens} (h : U ≤ U') : chart f U ≤ chart f U' :=
  inf_le_inf (Scheme.Hom.preimage_mono _ h) (Scheme.Hom.preimage_mono _ h)

end Chart

/-! ### The class of `p₂^♯ b - p₁^♯ b` -/

section Class

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The section `p₁^♯ b` over `chart f U`. -/
noncomputable def liftFstAt (U : X.Opens) (b : Γ(X, U)) :
    Γ((pullback.diagonal f).coborderRange.toScheme, chart f U) :=
  ((((pullback.diagonal f).coborderRange.ι ≫ pullback.fst f f).appLE U (chart f U)
    (chart_le_fst f U)).hom) b

/-- The section `p₂^♯ b` over `chart f U`. -/
noncomputable def liftSndAt (U : X.Opens) (b : Γ(X, U)) :
    Γ((pullback.diagonal f).coborderRange.toScheme, chart f U) :=
  ((((pullback.diagonal f).coborderRange.ι ≫ pullback.snd f f).appLE U (chart f U)
    (chart_le_snd f U)).hom) b

/-- The section `p₂^♯ b - p₁^♯ b` over `chart f U`. -/
noncomputable def deltaAt (U : X.Opens) (b : Γ(X, U)) :
    Γ((pullback.diagonal f).coborderRange.toScheme, chart f U) :=
  DCAG.DiagonalDerivation.delta ((pullback.diagonal f).coborderRange.ι ≫ pullback.fst f f)
    ((pullback.diagonal f).coborderRange.ι ≫ pullback.snd f f) U (chart f U)
    (chart_le_fst f U) (chart_le_snd f U) b

/-- For a retraction `p` of the diagonal, `Δ^♯ (p^♯ b) = b` over `U`. -/
private theorem restrict_app_appLE {p : (pullback.diagonal f).coborderRange.toScheme ⟶ X}
    (hp : (pullback.diagonal f).liftCoborder ≫ p = 𝟙 X) (U : X.Opens) (hU : chart f U ≤ p ⁻¹ᵁ U)
    (b : Γ(X, U)) :
    (X.presheaf.map (homOfLE (le_chart_preimage f U)).op).hom
        ((((pullback.diagonal f).liftCoborder.app (chart f U)).hom)
          ((p.appLE U (chart f U) hU).hom b)) = b := by
  have h : (((pullback.diagonal f).liftCoborder.app (chart f U)).hom)
      ((p.appLE U (chart f U) hU).hom b) =
      (X.presheaf.map (homOfLE (chart_preimage_le f U)).op).hom b := by
    refine Eq.trans (congr($(Scheme.Hom.app_eq_appLE
      (pullback.diagonal f).liftCoborder) ((p.appLE U (chart f U) hU).hom b))) ?_
    exact DCAG.DiagonalConormal.appLE_retraction hp U (chart f U)
      ((pullback.diagonal f).liftCoborder ⁻¹ᵁ chart f U) hU le_rfl (chart_preimage_le f U) b
  rw [h, ← CommRingCat.comp_apply, ← X.presheaf.map_comp]
  exact DCAG.DiagonalConormal.presheaf_map_self U le_rfl b

/-- The restriction of `p₂^♯ b` to the diagonal is `b`. -/
theorem restrict_app_liftSndAt (U : X.Opens) (b : Γ(X, U)) :
    (X.presheaf.map (homOfLE (le_chart_preimage f U)).op).hom
        ((((pullback.diagonal f).liftCoborder.app (chart f U)).hom) (liftSndAt f U b)) = b :=
  restrict_app_appLE f (DCAG.DiagonalConormal.liftCoborder_comp_snd f) U _ b

/-- The restriction of `p₁^♯ b` to the diagonal is `b`. -/
theorem restrict_app_liftFstAt (U : X.Opens) (b : Γ(X, U)) :
    (X.presheaf.map (homOfLE (le_chart_preimage f U)).op).hom
        ((((pullback.diagonal f).liftCoborder.app (chart f U)).hom) (liftFstAt f U b)) = b :=
  restrict_app_appLE f (DCAG.DiagonalConormal.liftCoborder_comp_fst f) U _ b

/-- The restriction of `p₂^♯ b - p₁^♯ b` to the diagonal is zero. -/
theorem app_deltaAt_eq_zero (U : X.Opens) (b : Γ(X, U)) :
    (((pullback.diagonal f).liftCoborder.app (chart f U)).hom) (deltaAt f U b) = 0 :=
  app_delta_eq_zero (pullback.diagonal f).liftCoborder
    (DCAG.DiagonalConormal.liftCoborder_comp_fst f)
    (DCAG.DiagonalConormal.liftCoborder_comp_snd f) U (chart f U)
    (chart_le_fst f U) (chart_le_snd f U) b

/-- The section of the ideal sheaf of the diagonal over `chart f U` with image `p₂^♯ b - p₁^♯ b`. -/
noncomputable def deltaIdealSection (U : X.Opens) (b : Γ(X, U)) :
    (DCAG.ClosedImmersion.idealSheaf
      (pullback.diagonal f).liftCoborder.toLRSHom.toShHom).val.obj (.op (chart f U)) :=
  idealSection (pullback.diagonal f).liftCoborder (chart f U) (deltaAt f U b)
    (app_deltaAt_eq_zero f U b)

/-- The image of `deltaIdealSection f U b` in the structure sheaf is `p₂^♯ b - p₁^♯ b`. -/
theorem ι_deltaIdealSection (U : X.Opens) (b : Γ(X, U)) :
    (kernel.ι (SheafOfModules.unitToPushforwardObjUnit (structureSheafHom
        (pullback.diagonal f).liftCoborder.toLRSHom.toShHom))).val.app (.op (chart f U))
      (deltaIdealSection f U b) = deltaAt f U b :=
  ι_idealSection _ _ _ _

/-- The map from the ideal sheaf of the diagonal to the direct image of the conormal sheaf. -/
noncomputable abbrev quotientMap :
    DCAG.ClosedImmersion.idealSheaf
        (pullback.diagonal f).liftCoborder.toLRSHom.toShHom ⟶
      (modulePushforward (pullback.diagonal f).liftCoborder.toLRSHom.toShHom).obj
        (DCAG.Conormal.conormalSheaf (pullback.diagonal f)) :=
  DCAG.Conormal.conormalQuotientMap (pullback.diagonal f)
    (pullback.diagonal f).coborderRange (pullback.diagonal f).liftCoborder
    (pullback.diagonal f).liftCoborder_ι

/-- The class of `p₂^♯ b - p₁^♯ b` in the conormal sheaf of the diagonal, as a section over `U`. -/
noncomputable def cls (U : X.Opens) (b : Γ(X, U)) :
    (DCAG.Conormal.conormalSheaf (pullback.diagonal f)).val.obj (.op U) :=
  ((DCAG.Conormal.conormalSheaf (pullback.diagonal f)).val.map
      (homOfLE (le_chart_preimage f U)).op).hom
    (((quotientMap f).val.app (.op (chart f U))).hom (deltaIdealSection f U b))

/-- The restriction of the conormal sheaf from the preimage of `chart f U` to `U`. -/
noncomputable abbrev clsRestrict (U : X.Opens) :=
  ((DCAG.Conormal.conormalSheaf (pullback.diagonal f)).val.map
    (homOfLE (le_chart_preimage f U)).op).hom

/-- The map from the ideal sheaf of the diagonal to the conormal sheaf, on sections over `V`. -/
noncomputable abbrev quotientApp (V : (pullback.diagonal f).coborderRange.toScheme.Opens) :=
  ((quotientMap f).val.app (.op V)).hom

/-- The inclusion of the ideal sheaf of the diagonal in the structure sheaf, on sections over `V`.
-/
noncomputable abbrev idealι (V : (pullback.diagonal f).coborderRange.toScheme.Opens) :=
  ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit (structureSheafHom
    (pullback.diagonal f).liftCoborder.toLRSHom.toShHom))).val.app (.op V)).hom

/-- The section `p₂^♯ b - p₁^♯ b` is additive in `b`. -/
theorem deltaAt_add (U : X.Opens) (b b' : Γ(X, U)) :
    deltaAt f U (b + b') = deltaAt f U b + deltaAt f U b' :=
  DCAG.DiagonalDerivation.delta_add _ _ _ _ _ _ b b'

/-- The section `p₂^♯ b - p₁^♯ b` of the ideal sheaf is additive in `b`. -/
theorem deltaIdealSection_add (U : X.Opens) (b b' : Γ(X, U)) :
    deltaIdealSection f U (b + b') = deltaIdealSection f U b + deltaIdealSection f U b' := by
  refine DCAG.Conormal.Locality.idealSheaf_section_injective
    (pullback.diagonal f).liftCoborder (chart f U) ?_
  refine (ι_deltaIdealSection f U (b + b')).trans ?_
  refine (deltaAt_add f U b b').trans ?_
  refine Eq.trans (congrArg₂ (· + ·) (ι_deltaIdealSection f U b).symm
    (ι_deltaIdealSection f U b').symm) ?_
  exact (map_add (idealι f (chart f U)) (deltaIdealSection f U b)
    (deltaIdealSection f U b')).symm

/-- The class of `p₂^♯ b - p₁^♯ b` is additive in `b`. -/
theorem cls_add (U : X.Opens) (b b' : Γ(X, U)) :
    cls f U (b + b') = cls f U b + cls f U b' :=
  have h : quotientApp f (chart f U) (deltaIdealSection f U (b + b')) =
      quotientApp f (chart f U) (deltaIdealSection f U b) +
        quotientApp f (chart f U) (deltaIdealSection f U b') :=
    (congrArg (quotientApp f (chart f U)) (deltaIdealSection_add f U b b')).trans
      (map_add (quotientApp f (chart f U)) _ _)
  (congrArg (clsRestrict f U) h).trans (map_add (clsRestrict f U) _ _)

/-! ### The Leibniz rule -/

/-- The image in the structure sheaf of a section of the ideal sheaf of the diagonal, as a function
on `V`. -/
noncomputable abbrev idealValue (V : (pullback.diagonal f).coborderRange.toScheme.Opens)
    (x : (DCAG.ClosedImmersion.idealSheaf
      (pullback.diagonal f).liftCoborder.toLRSHom.toShHom).val.obj (.op V)) :
    Γ((pullback.diagonal f).coborderRange.toScheme, V) :=
  idealι f V x

/-- The product of a function on `V` with a section of the ideal sheaf of the diagonal. -/
noncomputable abbrev idealSmul (V : (pullback.diagonal f).coborderRange.toScheme.Opens)
    (r : Γ((pullback.diagonal f).coborderRange.toScheme, V))
    (x : (DCAG.ClosedImmersion.idealSheaf
      (pullback.diagonal f).liftCoborder.toLRSHom.toShHom).val.obj (.op V)) :
    (DCAG.ClosedImmersion.idealSheaf
      (pullback.diagonal f).liftCoborder.toLRSHom.toShHom).val.obj (.op V) :=
  toXRing r • x

/-- The class in the conormal sheaf of a section of the ideal sheaf of the diagonal. -/
noncomputable abbrev quotientValue (V : (pullback.diagonal f).coborderRange.toScheme.Opens)
    (x : (DCAG.ClosedImmersion.idealSheaf
      (pullback.diagonal f).liftCoborder.toLRSHom.toShHom).val.obj (.op V)) :
    (DCAG.Conormal.conormalSheaf (pullback.diagonal f)).val.obj
      (.op ((pullback.diagonal f).liftCoborder ⁻¹ᵁ V)) :=
  quotientApp f V x

/-- The restriction to `U` of a section of the conormal sheaf over the preimage of `chart f U`. -/
noncomputable abbrev clsValue (U : X.Opens)
    (z : (DCAG.Conormal.conormalSheaf (pullback.diagonal f)).val.obj
      (.op ((pullback.diagonal f).liftCoborder ⁻¹ᵁ chart f U))) :
    (DCAG.Conormal.conormalSheaf (pullback.diagonal f)).val.obj (.op U) :=
  clsRestrict f U z

/-- The inclusion of the ideal sheaf in the structure sheaf is linear. -/
theorem idealValue_idealSmul (V : (pullback.diagonal f).coborderRange.toScheme.Opens)
    (r : Γ((pullback.diagonal f).coborderRange.toScheme, V))
    (x : (DCAG.ClosedImmersion.idealSheaf
      (pullback.diagonal f).liftCoborder.toLRSHom.toShHom).val.obj (.op V)) :
    idealValue f V (idealSmul f V r x) = r * idealValue f V x :=
  map_smul (idealι f V) (toXRing r) x

/-- The class of `r · x` is `Δ^♯ r` times the class of `x`. -/
theorem quotientValue_idealSmul (V : (pullback.diagonal f).coborderRange.toScheme.Opens)
    (r : Γ((pullback.diagonal f).coborderRange.toScheme, V))
    (x : (DCAG.ClosedImmersion.idealSheaf
      (pullback.diagonal f).liftCoborder.toLRSHom.toShHom).val.obj (.op V)) :
    quotientValue f V (idealSmul f V r x) =
      toXRing ((((pullback.diagonal f).liftCoborder.app V).hom) r) • quotientValue f V x :=
  map_smul (quotientApp f V) (toXRing r) x

/-- The restriction of `t · z` to `U` is the restriction of `t` times that of `z`. -/
theorem clsValue_smul (U : X.Opens)
    (t : Γ(X, (pullback.diagonal f).liftCoborder ⁻¹ᵁ chart f U))
    (z : (DCAG.Conormal.conormalSheaf (pullback.diagonal f)).val.obj
      (.op ((pullback.diagonal f).liftCoborder ⁻¹ᵁ chart f U))) :
    clsValue f U (toXRing t • z) =
      toXRing ((X.presheaf.map (homOfLE (le_chart_preimage f U)).op).hom t) • clsValue f U z :=
  PresheafOfModules.map_smul _ _ (toXRing t) z

/-- The image of `deltaIdealSection f U b` in the structure sheaf is `deltaAt f U b`. -/
theorem idealValue_deltaIdealSection (U : X.Opens) (b : Γ(X, U)) :
    idealValue f (chart f U) (deltaIdealSection f U b) = deltaAt f U b :=
  ι_deltaIdealSection f U b

/-- The Leibniz rule `δ(b b') = p₂^♯ b · δ(b') + p₁^♯ b' · δ(b)` for functions. -/
theorem deltaAt_mul (U : X.Opens) (b b' : Γ(X, U)) :
    deltaAt f U (b * b') =
      liftSndAt f U b * deltaAt f U b' + liftFstAt f U b' * deltaAt f U b :=
  DCAG.DiagonalDerivation.delta_mul _ _ _ _ _ _ b b'

/-- The Leibniz rule `δ(b b') = p₂^♯ b · δ(b') + p₁^♯ b' · δ(b)` in the ideal sheaf of the diagonal.
-/
theorem deltaIdealSection_mul (U : X.Opens) (b b' : Γ(X, U)) :
    deltaIdealSection f U (b * b') =
      idealSmul f (chart f U) (liftSndAt f U b) (deltaIdealSection f U b') +
        idealSmul f (chart f U) (liftFstAt f U b') (deltaIdealSection f U b) := by
  refine DCAG.Conormal.Locality.idealSheaf_section_injective
    (pullback.diagonal f).liftCoborder (chart f U) ?_
  refine Eq.trans ((idealValue_deltaIdealSection f U (b * b')).trans
    (deltaAt_mul f U b b')) ?_
  refine Eq.trans ?_ (map_add (idealι f (chart f U))
    (idealSmul f (chart f U) (liftSndAt f U b) (deltaIdealSection f U b'))
    (idealSmul f (chart f U) (liftFstAt f U b') (deltaIdealSection f U b))).symm
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Eq.trans (congrArg (liftSndAt f U b * ·)
      (idealValue_deltaIdealSection f U b').symm)
      (idealValue_idealSmul f (chart f U) (liftSndAt f U b) (deltaIdealSection f U b')).symm
  · exact Eq.trans (congrArg (liftFstAt f U b' * ·)
      (idealValue_deltaIdealSection f U b).symm)
      (idealValue_idealSmul f (chart f U) (liftFstAt f U b') (deltaIdealSection f U b)).symm

/-- The Leibniz rule `δ(b b') = b · δ(b') + b' · δ(b)` in the conormal sheaf. -/
theorem cls_mul (U : X.Opens) (b b' : Γ(X, U)) :
    cls f U (b * b') = toXRing b • cls f U b' + toXRing b' • cls f U b := by
  have hq : quotientValue f (chart f U) (deltaIdealSection f U (b * b')) =
      toXRing ((((pullback.diagonal f).liftCoborder.app (chart f U)).hom) (liftSndAt f U b)) •
          quotientValue f (chart f U) (deltaIdealSection f U b') +
        toXRing ((((pullback.diagonal f).liftCoborder.app (chart f U)).hom)
            (liftFstAt f U b')) •
          quotientValue f (chart f U) (deltaIdealSection f U b) := by
    refine Eq.trans (congrArg (quotientApp f (chart f U))
      (deltaIdealSection_mul f U b b')) ?_
    refine Eq.trans (map_add (quotientApp f (chart f U)) _ _) ?_
    exact congrArg₂ (· + ·)
      (quotientValue_idealSmul f (chart f U) (liftSndAt f U b) (deltaIdealSection f U b'))
      (quotientValue_idealSmul f (chart f U) (liftFstAt f U b') (deltaIdealSection f U b))
  refine Eq.trans (congrArg (clsRestrict f U) hq) ?_
  refine Eq.trans (map_add (clsRestrict f U) _ _) ?_
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Eq.trans (clsValue_smul f U _ _) ?_
    exact congrArg (fun t : Γ(X, U) ↦ toXRing t • cls f U b')
      (restrict_app_liftSndAt f U b)
  · refine Eq.trans (clsValue_smul f U _ _) ?_
    exact congrArg (fun t : Γ(X, U) ↦ toXRing t • cls f U b)
      (restrict_app_liftFstAt f U b')

/-! ### Sections from the base -/

/-- If `b` comes from `S`, then `p₂^♯ b - p₁^♯ b = 0`. -/
theorem deltaAt_appLE_eq_zero (V : S.Opens) (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V) (a : Γ(S, V)) :
    deltaAt f U ((f.appLE V U hUV).hom a) = 0 :=
  DCAG.DiagonalDerivation.delta_appLE_eq_zero _ _ _ _ _ _ f
    (by rw [Category.assoc, Category.assoc, pullback.condition]) V hUV a

/-- If `b` comes from `S`, then the section `p₂^♯ b - p₁^♯ b` of the ideal sheaf is zero. -/
theorem deltaIdealSection_appLE_eq_zero (V : S.Opens) (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V)
    (a : Γ(S, V)) : deltaIdealSection f U ((f.appLE V U hUV).hom a) = 0 := by
  refine DCAG.Conormal.Locality.idealSheaf_section_injective
    (pullback.diagonal f).liftCoborder (chart f U) ?_
  refine Eq.trans (idealValue_deltaIdealSection f U _) ?_
  exact (deltaAt_appLE_eq_zero f V U hUV a).trans (map_zero (idealι f (chart f U))).symm

/-- If `b` comes from `S`, then the class of `p₂^♯ b - p₁^♯ b` is zero. -/
theorem cls_appLE_eq_zero (V : S.Opens) (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V) (a : Γ(S, V)) :
    cls f U ((f.appLE V U hUV).hom a) = 0 :=
  have h : quotientApp f (chart f U)
      (deltaIdealSection f U ((f.appLE V U hUV).hom a)) = 0 :=
    (congrArg (quotientApp f (chart f U))
      (deltaIdealSection_appLE_eq_zero f V U hUV a)).trans
      (map_zero (quotientApp f (chart f U)))
  (congrArg (clsRestrict f U) h).trans (map_zero (clsRestrict f U))

/-! ### Restriction -/

/-- The section `p₂^♯ b - p₁^♯ b` commutes with restriction. -/
theorem deltaAt_restrict {U U' : X.Opens} (h : U' ≤ U) (b : Γ(X, U)) :
    ((pullback.diagonal f).coborderRange.toScheme.presheaf.map
        (homOfLE (chart_mono f h)).op).hom (deltaAt f U b) =
      deltaAt f U' ((X.presheaf.map (homOfLE h).op).hom b) :=
  DCAG.DiagonalDerivation.delta_restrict _ _ _ _ _ _ U' h (chart f U') (chart_mono f h) _ _ b

/-- The section `p₂^♯ b - p₁^♯ b` of the ideal sheaf commutes with restriction. -/
theorem deltaIdealSection_restrict {U U' : X.Opens} (h : U' ≤ U) (b : Γ(X, U)) :
    (DCAG.ClosedImmersion.idealSheaf
          (pullback.diagonal f).liftCoborder.toLRSHom.toShHom).val.map
        (homOfLE (chart_mono f h)).op (deltaIdealSection f U b) =
      deltaIdealSection f U' ((X.presheaf.map (homOfLE h).op).hom b) := by
  refine DCAG.Conormal.Locality.idealSheaf_section_injective
    (pullback.diagonal f).liftCoborder (chart f U') ?_
  refine Eq.trans (PresheafOfModules.naturality_apply
    (kernel.ι (SheafOfModules.unitToPushforwardObjUnit (structureSheafHom
      (pullback.diagonal f).liftCoborder.toLRSHom.toShHom))).val
    (homOfLE (chart_mono f h)).op (deltaIdealSection f U b)) ?_
  refine Eq.trans (DCAG.Conormal.Locality.unitModule_val_map (chart_mono f h) _) ?_
  refine Eq.trans (congrArg
    (((pullback.diagonal f).coborderRange.toScheme.presheaf.map
      (homOfLE (chart_mono f h)).op).hom) (idealValue_deltaIdealSection f U b)) ?_
  exact (deltaAt_restrict f h b).trans (idealValue_deltaIdealSection f U' _).symm

/-- The class of `p₂^♯ b - p₁^♯ b` commutes with restriction. -/
theorem cls_restrict {U U' : X.Opens} (h : U' ≤ U) (b : Γ(X, U)) :
    (DCAG.Conormal.conormalSheaf (pullback.diagonal f)).val.map (homOfLE h).op (cls f U b) =
      cls f U' ((X.presheaf.map (homOfLE h).op).hom b) := by
  have hhom : (homOfLE (le_chart_preimage f U)).op ≫ (homOfLE h).op =
      (homOfLE ((pullback.diagonal f).liftCoborder.preimage_mono (chart_mono f h))).op ≫
        (homOfLE (le_chart_preimage f U')).op := rfl
  refine Eq.trans (PresheafOfModules.map_comp_apply _ (homOfLE (le_chart_preimage f U)).op
    (homOfLE h).op (quotientValue f (chart f U) (deltaIdealSection f U b))).symm ?_
  refine Eq.trans (PresheafOfModules.congr_map_apply _ hhom
    (quotientValue f (chart f U) (deltaIdealSection f U b))) ?_
  refine Eq.trans (PresheafOfModules.map_comp_apply _
    (homOfLE ((pullback.diagonal f).liftCoborder.preimage_mono (chart_mono f h))).op
    (homOfLE (le_chart_preimage f U')).op
    (quotientValue f (chart f U) (deltaIdealSection f U b))) ?_
  refine congrArg (clsRestrict f U') ?_
  refine Eq.trans (DCAG.Conormal.Locality.conormalQuotientMap_restrict
    (pullback.diagonal f) (pullback.diagonal f).coborderRange
    (pullback.diagonal f).liftCoborder (pullback.diagonal f).liftCoborder_ι
    (chart_mono f h) (deltaIdealSection f U b)) ?_
  exact congrArg (quotientApp f (chart f U')) (deltaIdealSection_restrict f h b)

end Class

end DCAG.LeibnizDerivation
