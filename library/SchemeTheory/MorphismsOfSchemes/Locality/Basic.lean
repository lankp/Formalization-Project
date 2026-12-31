/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Locality/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.CotangentAppIsoGenerator.Engine
public import SchemeTheory.MorphismsOfSchemes.ConormalAffineShape.Shape
public import SchemeTheory.MorphismsOfSchemes.ConormalOpenFactorizations.Basic

/-!
# The conormal sheaf over an open, on global sections

Let `i : Z ⟶ X` be an immersion that factors through a closed immersion `i'` into an open `U`. For
an open `V ≤ U` the conormal sheaf restricts over `V` to `(i ∣_ V)^* ℐ(i ∣_ V)`, and this
isomorphism takes the section given by a section of the ideal sheaf to the pullback of that section.

## Main results

* `DCAG.ConormalLocality.conormalSheafRestrictIso_unit_app_top`: the statement for an open of `U`.
* `DCAG.ConormalLocality.restrictPushforward_top`: the isomorphism `(j_* ℳ)|_V ≅ (j ∣_ V)_*
  ℳ|_{j⁻¹V}` on global sections.
* `DCAG.ConormalLocality.conormalSheafRestrictIsoOfLe_unit_app_top`: the statement for an open of
  `X` contained in `U`.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.ConormalLocality

/-! ### Restriction maps -/

/-- A morphism of modules commutes with the restriction along an equality of opens. -/
theorem val_app_eqToHom {Y : Scheme.{u}} {M N : Y.Modules} (p : M ⟶ N) {W W' : Y.Opens}
    (h : W = W') (t : M.val.obj (.op W')) :
    (p.val.app (.op W)).hom ((M.val.map (eqToHom h).op).hom t) =
      (N.val.map (eqToHom h).op).hom ((p.val.app (.op W')).hom t) := by
  subst h
  simp

/-- Two restrictions of a section are one restriction. -/
theorem map_map {Y : Scheme.{u}} (M : Y.Modules) {a b c : Y.Opens} (h₁ : a ⟶ b) (h₂ : b ⟶ c)
    (z : M.val.obj (.op c)) :
    (M.val.map h₁.op).hom ((M.val.map h₂.op).hom z) = (M.val.map (h₁ ≫ h₂).op).hom z := by
  exact (PresheafOfModules.map_comp_apply M.val h₂.op h₁.op z).symm

/-- The restriction of a section from an open to itself is the section. -/
theorem map_self {Y : Scheme.{u}} (M : Y.Modules) {a : Y.Opens} (g : a ⟶ a)
    (z : M.val.obj (.op a)) : (M.val.map g.op).hom z = z :=
  DCAG.Conormal.AffineShape.map_eqToHom_self M rfl z

/-- A composite of morphisms of modules on sections is the composite of the maps on sections. -/
theorem comp_val_app {Y : Scheme.{u}} {M N P : Y.Modules} (φ : M ⟶ N) (ψ : N ⟶ P)
    (W : Y.Opens) (t : M.val.obj (.op W)) :
    ((φ ≫ ψ).val.app (.op W)).hom t = (ψ.val.app (.op W)).hom ((φ.val.app (.op W)).hom t) :=
  rfl

/-- The restrictions of a direct image are restrictions of the module. -/
theorem pushforward_val_map {A B : Scheme.{u}} (g : A ⟶ B) (M : A.Modules)
    {a b : B.Opens} (hab : a ⟶ b) (hpre : g ⁻¹ᵁ a ≤ g ⁻¹ᵁ b)
    (z : M.val.obj (.op (g ⁻¹ᵁ b))) :
    (((Scheme.Modules.pushforward g).obj M).val.map hab.op).hom z =
      (M.val.map (homOfLE hpre).op).hom z :=
  rfl

/-- The restrictions of `ℳ|_O` are restrictions of `ℳ`. -/
theorem restrict_val_map {Y : Scheme.{u}} (O : Y.Opens) (M : Y.Modules)
    {a b : O.toScheme.Opens} (g : a ⟶ b) (hab : O.ι ''ᵁ a ≤ O.ι ''ᵁ b)
    (z : M.val.obj (.op (O.ι ''ᵁ b))) :
    (((Scheme.Modules.restrictFunctor O.ι).obj M).val.map g.op).hom z =
      (M.val.map (homOfLE hab).op).hom z :=
  rfl

/-- A restriction of `ℳ` followed by one of `ℳ|_O` is a restriction of `ℳ`. -/
private theorem restrict_map_map {Y : Scheme.{u}} (O : Y.Opens) (M : Y.Modules)
    {a b : O.toScheme.Opens} (g : a ⟶ b) {c : Y.Opens} (h : O.ι ''ᵁ b ⟶ c) (k : O.ι ''ᵁ a ⟶ c)
    (z : M.val.obj (.op c)) :
    (((Scheme.Modules.restrictFunctor O.ι).obj M).val.map g.op).hom ((M.val.map h.op).hom z) =
      (M.val.map k.op).hom z :=
  (restrict_val_map O M g (O.ι.image_mono (leOfHom g)) _).trans (map_map _ _ _ _)

/-- A morphism `p` from `ℳ|_O` commutes with restrictions of `ℳ` along an equality of opens. -/
private theorem val_app_restrict_map {Y : Scheme.{u}} (O : Y.Opens) {M : Y.Modules}
    {N : O.toScheme.Modules} (p : (Scheme.Modules.restrictFunctor O.ι).obj M ⟶ N)
    {W W' : O.toScheme.Opens} (h : W = W') {c : Y.Opens} (g : O.ι ''ᵁ W' ⟶ c) (k : O.ι ''ᵁ W ⟶ c)
    (z : M.val.obj (.op c)) :
    (p.val.app (.op W)).hom ((M.val.map k.op).hom z) =
      (N.val.map (eqToHom h).op).hom ((p.val.app (.op W')).hom ((M.val.map g.op).hom z)) :=
  (congrArg _ (restrict_map_map O M (eqToHom h) g k z).symm).trans (val_app_eqToHom p h _)

/-- The unit `ℳ ⟶ g_* g^* ℳ` commutes with the restriction along an equality of opens. -/
theorem unit_val_app_eqToHom {A B : Scheme.{u}} (g : A ⟶ B) (M : B.Modules)
    {W W' : B.Opens} (h : W = W') (hp : g ⁻¹ᵁ W ≤ g ⁻¹ᵁ W') (t : M.val.obj (.op W')) :
    (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app (.op W)).hom
        ((M.val.map (eqToHom h).op).hom t) =
      (((Scheme.Modules.pullback g).obj M).val.map (homOfLE hp).op).hom
        ((((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app
          (.op W')).hom t) :=
  val_app_eqToHom _ h t

/-- For an open `W = ⊤`, the unit `ℳ ⟶ g_* g^* ℳ` over `W` agrees with the unit on global sections.
-/
theorem unit_app_top_of_eq {A B : Scheme.{u}} (g : A ⟶ B) (M : B.Modules)
    {W : B.Opens} (hW : W = ⊤) {W₀ : A.Opens} (e1 : (⊤ : A.Opens) ⟶ W₀) (e2 : W₀ ⟶ g ⁻¹ᵁ W)
    (t : M.val.obj (.op ⊤)) :
    (((Scheme.Modules.pullback g).obj M).val.map e1.op).hom
        ((((Scheme.Modules.pullback g).obj M).val.map e2.op).hom
          ((((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app (.op W)).hom
            ((M.val.map (eqToHom hW).op).hom t))) =
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app (.op ⊤)).hom t := by
  rw [unit_val_app_eqToHom g M hW (le_of_eq (congrArg _ hW))]
  refine Eq.trans (map_map _ _ _ _) ?_
  refine Eq.trans (map_map _ _ _ _) ?_
  exact map_self _ _ _

/-- Let `p : 𝒫|_{O'} ⟶ g^* 𝒩` and `ρ : ℐ|_O ⟶ 𝒩`. If `p` takes a section `s` over `W₀ = ⊤` to the
pullback of the image under `ρ` of a section `y` over `W = ⊤`, then it does so over `⊤`. -/
private theorem app_top_eq_unit_of_app_eq {Z U : Scheme.{u}} (O' : Z.Opens) (O : U.Opens)
    (g : O'.toScheme ⟶ O.toScheme) {P : Z.Modules} {I : U.Modules} {N : O.toScheme.Modules}
    (p : (Scheme.Modules.restrictFunctor O'.ι).obj P ⟶ (Scheme.Modules.pullback g).obj N)
    (ρ : (Scheme.Modules.restrictFunctor O.ι).obj I ⟶ N) {W₀ : O'.toScheme.Opens}
    {W : O.toScheme.Opens} (h0 : ⊤ = W₀) (h1 : W = ⊤) {c' : Z.Opens} {c : U.Opens}
    (a : O'.ι ''ᵁ W₀ ⟶ c') (a' : O'.ι ''ᵁ ⊤ ⟶ c') (b : O.ι ''ᵁ W ⟶ c) (b' : O.ι ''ᵁ ⊤ ⟶ c)
    (e : W₀ ⟶ g ⁻¹ᵁ W) (s : P.val.obj (.op c')) (y : I.val.obj (.op c))
    (key : (p.val.app (.op W₀)).hom ((P.val.map a.op).hom s) =
      (((Scheme.Modules.pullback g).obj N).val.map e.op).hom
        ((((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).val.app (.op W)).hom
          ((ρ.val.app (.op W)).hom ((I.val.map b.op).hom y)))) :
    (p.val.app (.op ⊤)).hom ((P.val.map a'.op).hom s) =
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).val.app (.op ⊤)).hom
        ((ρ.val.app (.op ⊤)).hom ((I.val.map b'.op).hom y)) := by
  rw [val_app_restrict_map O' p h0 a a' s, key, val_app_restrict_map O ρ h1 b' b y]
  exact unit_app_top_of_eq g N h1 (eqToHom h0) e _

/-! ### The conormal sheaf over an open -/

section Locality

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i]
  (U : X.Opens) (i' : Z ⟶ U.toScheme) [IsClosedImmersion i'] (hfac : i' ≫ U.ι = i)
  (O : U.toScheme.Opens)

/-- Let `i'` be a closed immersion into an open `U` that factors `i`, and `O` an open of `U`. The
isomorphism of the conormal sheaf over `i'⁻¹O` with `(i' ∣_ O)^* ℐ(i' ∣_ O)` takes the section given
by a section `y` of `ℐ(i')` over `O` to the pullback of `y`. -/
theorem conormalSheafRestrictIso_unit_app_top
    (y : (DCAG.ClosedImmersion.idealSheaf i'.toLRSHom.toShHom).val.obj (.op O)) :
    ((DCAG.Conormal.Locality.conormalSheafRestrictIso i U i' hfac O).hom.val.app
          (.op ⊤)).hom
        (((DCAG.Conormal.conormalSheaf i).val.map
            (homOfLE (Scheme.Opens.ι_image_top (i' ⁻¹ᵁ O)).le).op).hom
          (((DCAG.Conormal.conormalQuotientMap i U i' hfac).val.app (.op O)).hom y)) =
      (((Scheme.Modules.pullbackPushforwardAdjunction (i' ∣_ O)).unit.app
          (DCAG.ClosedImmersion.idealSheaf (i' ∣_ O).toLRSHom.toShHom)).val.app (.op ⊤)).hom
        (((DCAG.Conormal.Restriction.restrictIdealSheafIso' i' O).hom.val.app (.op ⊤)).hom
          (((DCAG.ClosedImmersion.idealSheaf i'.toLRSHom.toShHom).val.map
            (homOfLE (Scheme.Opens.ι_image_top O).le).op).hom y)) :=
  app_top_eq_unit_of_app_eq (i' ⁻¹ᵁ O) O (i' ∣_ O)
    (DCAG.Conormal.Locality.conormalSheafRestrictIso i U i' hfac O).hom
    (DCAG.Conormal.Restriction.restrictIdealSheafIso' i' O).hom
    (Scheme.Opens.ι_preimage_self _).symm (Scheme.Opens.ι_preimage_self _) _ _ _ _ _ _ _
    (DCAG.Conormal.Locality.conormalSheafRestrictIso_unit_app i U i' hfac O y)

end Locality

/-- On global sections, the isomorphism `(j_* ℳ)|_V ≅ (j ∣_ V)_* ℳ|_{j⁻¹V}` is a restriction of `ℳ`.
-/
theorem restrictPushforward_top {A B : Scheme.{u}} (j : A ⟶ B) (V : B.Opens) (M : A.Modules)
    (s : M.val.obj (.op (j ⁻¹ᵁ V))) :
    ((((DCAG.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso j V).app
            M).hom.val.app (.op ⊤)).hom
        ((((Scheme.Modules.pushforward j).obj M).val.map
          (eqToHom V.ι_image_top).op).hom s)) =
      (M.val.map (homOfLE (Scheme.Opens.ι_image_top (j ⁻¹ᵁ V)).le).op).hom s := by
  refine Eq.trans (DCAG.Conormal.Restriction.restrictPushforwardIso_hom_app j V M ⊤ _) ?_
  refine Eq.trans (congrArg (fun z ↦ (M.val.map
      (eqToHom (image_morphismRestrict_preimage j V ⊤)).op).hom z)
    (pushforward_val_map j M (eqToHom V.ι_image_top)
      (j.preimage_mono (le_of_eq V.ι_image_top)) s)) ?_
  exact map_map _ _ _ _

/-- `restrictPushforward_top` for a section over an open `W = j⁻¹V`. -/
private theorem restrictPushforward_top_of_eq {A B : Scheme.{u}} (j : A ⟶ B) (V : B.Opens)
    (M : A.Modules) {W : A.Opens} (h : j ⁻¹ᵁ V = W) (s : M.val.obj (.op W)) :
    ((((DCAG.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso j V).app
            M).hom.val.app (.op ⊤)).hom
        ((((Scheme.Modules.pushforward j).obj M).val.map
          (eqToHom V.ι_image_top).op).hom ((M.val.map (eqToHom h).op).hom s))) =
      (M.val.map (homOfLE ((Scheme.Opens.ι_image_top (j ⁻¹ᵁ V)).le.trans h.le)).op).hom s := by
  subst h
  exact (restrictPushforward_top j V M _).trans (map_map M _ _ s)

section OfLe

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i]
  (U : X.Opens) (i' : Z ⟶ U.toScheme) [IsClosedImmersion i'] (hfac : i' ≫ U.ι = i)

omit [IsClosedImmersion i'] in
/-- Let `V ≤ U`. If a section `y` of `ℐ(i ∣_ V)` and a section `y₀` of `ℐ(i')` have the same image
in the structure sheaf, then `y` restricts to `y₀`. -/
private theorem idealRestrictHomOfCompEq_app_top (V : X.Opens) (hVU : V ≤ U)
    (y₀ : (DCAG.ClosedImmersion.idealSheaf i'.toLRSHom.toShHom).val.obj
      (.op (U.ι ⁻¹ᵁ V)))
    (y : (DCAG.ClosedImmersion.idealSheaf ((i' ≫ U.ι) ∣_ V).toLRSHom.toShHom).val.obj (.op ⊤))
    (hy : ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit (structureSheafHom
            (i' ∣_ (U.ι ⁻¹ᵁ V)).toLRSHom.toShHom))).val.app (.op ⊤)).hom
          (((DCAG.Conormal.Restriction.restrictIdealSheafIso' i' (U.ι ⁻¹ᵁ V)).hom.val.app
              (.op ⊤)).hom
            (((DCAG.ClosedImmersion.idealSheaf i'.toLRSHom.toShHom).val.map
              (homOfLE (Scheme.Opens.ι_image_top (U.ι ⁻¹ᵁ V)).le).op).hom y₀)) =
        ((SheafOfModules.unitToPushforwardObjUnit (structureSheafHom
            (Scheme.Opens.isoOfLE hVU).hom.toLRSHom.toShHom)).val.app (.op ⊤)).hom
          (((kernel.ι (SheafOfModules.unitToPushforwardObjUnit (structureSheafHom
            ((i' ≫ U.ι) ∣_ V).toLRSHom.toShHom))).val.app (.op ⊤)).hom y)) :
    ((DCAG.Conormal.OpenFactorizations.idealRestrictHomOfCompEq
        (i' ∣_ (U.ι ⁻¹ᵁ V)) (Scheme.Opens.isoOfLE hVU).hom ((i' ≫ U.ι) ∣_ V)
        (DCAG.Conormal.AffineShape.morphismRestrict_comp_isoOfLE U i' V hVU)).val.app
        (.op ⊤)).hom y =
      ((DCAG.Conormal.Restriction.restrictIdealSheafIso' i' (U.ι ⁻¹ᵁ V)).hom.val.app
          (.op ⊤)).hom
        (((DCAG.ClosedImmersion.idealSheaf i'.toLRSHom.toShHom).val.map
          (homOfLE (Scheme.Opens.ι_image_top (U.ι ⁻¹ᵁ V)).le).op).hom y₀) := by
  refine DCAG.Conormal.Locality.idealSheaf_section_injective (i' ∣_ (U.ι ⁻¹ᵁ V)) ⊤ ?_
  refine Eq.trans ?_ hy.symm
  exact congrArg (fun g ↦ ModuleCat.Hom.hom g y)
    (congr($(DCAG.Conormal.OpenFactorizations.idealRestrictHomOfCompEq_comp_ι
      (i' ∣_ (U.ι ⁻¹ᵁ V)) (Scheme.Opens.isoOfLE hVU).hom ((i' ≫ U.ι) ∣_ V)
      (DCAG.Conormal.AffineShape.morphismRestrict_comp_isoOfLE U i' V hVU)).val.app
        (.op ⊤)))

/-- Let `i'` be a closed immersion into an open `U` that factors `i`, and `V ≤ U`. If a section `y₀`
of `ℐ(i')` over `V` and a section `y` of `ℐ(i ∣_ V)` have the same image in the structure sheaf,
then the isomorphism of the conormal sheaf over `i⁻¹V` with `(i ∣_ V)^* ℐ(i ∣_ V)` takes the section
given by `y₀` to the pullback of `y`. -/
theorem conormalSheafRestrictIsoOfLe_unit_app_top (V : X.Opens) (hVU : V ≤ U)
    (hVeq : i ⁻¹ᵁ V = i' ⁻¹ᵁ (U.ι ⁻¹ᵁ V))
    (y₀ : (DCAG.ClosedImmersion.idealSheaf i'.toLRSHom.toShHom).val.obj
      (.op (U.ι ⁻¹ᵁ V)))
    (y : (DCAG.ClosedImmersion.idealSheaf (i ∣_ V).toLRSHom.toShHom).val.obj (.op ⊤))
    (hy : ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit (structureSheafHom
            (i' ∣_ (U.ι ⁻¹ᵁ V)).toLRSHom.toShHom))).val.app (.op ⊤)).hom
          (((DCAG.Conormal.Restriction.restrictIdealSheafIso' i' (U.ι ⁻¹ᵁ V)).hom.val.app
              (.op ⊤)).hom
            (((DCAG.ClosedImmersion.idealSheaf i'.toLRSHom.toShHom).val.map
              (homOfLE (Scheme.Opens.ι_image_top (U.ι ⁻¹ᵁ V)).le).op).hom y₀)) =
        ((SheafOfModules.unitToPushforwardObjUnit (structureSheafHom
            (Scheme.Opens.isoOfLE hVU).hom.toLRSHom.toShHom)).val.app (.op ⊤)).hom
          (((kernel.ι (SheafOfModules.unitToPushforwardObjUnit (structureSheafHom
            (i ∣_ V).toLRSHom.toShHom))).val.app (.op ⊤)).hom y)) :
    ((DCAG.Conormal.AffineShape.conormalSheafRestrictIsoOfLe
            i U i' hfac V hVU).hom.val.app (.op ⊤)).hom
        ((((DCAG.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso
            i V).app (DCAG.Conormal.conormalSheaf i)).hom.val.app (.op ⊤)).hom
          ((((Scheme.Modules.pushforward i).obj
              (DCAG.Conormal.conormalSheaf i)).val.map
            (eqToHom V.ι_image_top).op).hom
            (((DCAG.Conormal.conormalSheaf i).val.map (eqToHom hVeq).op).hom
              (((DCAG.Conormal.conormalQuotientMap i U i' hfac).val.app
                (.op (U.ι ⁻¹ᵁ V))).hom y₀)))) =
      (((Scheme.Modules.pullbackPushforwardAdjunction (i ∣_ V)).unit.app
          (DCAG.ClosedImmersion.idealSheaf (i ∣_ V).toLRSHom.toShHom)).val.app (.op ⊤)).hom
        y := by
  subst hfac
  refine Eq.trans (congrArg (fun z ↦
      ((DCAG.Conormal.AffineShape.conormalSheafRestrictIsoOfLe
            (i' ≫ U.ι) U i' rfl V hVU).hom.val.app (.op ⊤)).hom z)
    (restrictPushforward_top_of_eq (i' ≫ U.ι) V _ hVeq _)) ?_
  refine Eq.trans (DCAG.Conormal.CotangentAppIsoGenerator.trans_val_app _ _ _ _) ?_
  refine Eq.trans (congrArg
      (fun z ↦ ((DCAG.Conormal.AffineCotangent.Transport.idealSheafPullbackIsoOfIsoTarget
          (i' ∣_ (U.ι ⁻¹ᵁ V)) (Scheme.Opens.isoOfLE hVU) ((i' ≫ U.ι) ∣_ V)
            (DCAG.Conormal.AffineShape.morphismRestrict_comp_isoOfLE U i' V
              hVU)).symm.hom.val.app (.op ⊤)).hom z)
      (conormalSheafRestrictIso_unit_app_top (i' ≫ U.ι) U i' rfl (U.ι ⁻¹ᵁ V) y₀)) ?_
  have hgen := DCAG.Conormal.OpenFactorizations.generator_eq_of_compEq
    (i' ∣_ (U.ι ⁻¹ᵁ V)) (Scheme.Opens.isoOfLE hVU).hom ((i' ≫ U.ι) ∣_ V)
    (DCAG.Conormal.AffineShape.morphismRestrict_comp_isoOfLE U i' V hVU)
    ⊤ ⊤ le_rfl le_rfl y _ (idealRestrictHomOfCompEq_app_top U i' V hVU y₀ y hy)
  have hT0 : (⊤ : (i' ⁻¹ᵁ (U.ι ⁻¹ᵁ V)).toScheme.Opens) ⟶
      (⊤ : (i' ⁻¹ᵁ (U.ι ⁻¹ᵁ V)).toScheme.Opens) := homOfLE le_rfl
  exact (((map_self _ hT0 _).symm.trans hgen).trans
    ((map_self _ hT0 _).trans (comp_val_app _ _ _ _))).symm

end OfLe

end DCAG.ConormalLocality
