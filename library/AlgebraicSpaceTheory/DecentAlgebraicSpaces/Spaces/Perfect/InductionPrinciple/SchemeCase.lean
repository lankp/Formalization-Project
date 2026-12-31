/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/InductionPrinciple/SchemeCase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.AbsolutelyQuasiSeparatedAffine
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.QuasiSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.Dimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.QuasiSeparatedDiagonal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CompactRange
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
import SchemeTheory.MorphismsOfSchemes.FibreDimension.Comparison

/-!
# The induction principle for schemes

Let `P` be a property of the algebraic spaces over `X` that holds for the affine ones étale over
`X` and passes along elementary distinguished squares with affine étale member.  This module proves
the property, up to isomorphism, for the quasi-compact and quasi-separated schemes étale over `X`,
by induction on quasi-compact open subschemes, and for the union of an open subspace that has it
and the image of an affine scheme.

## Main definitions

* `AlgebraicGeometry.Space.propertyUpToIso`: the property of all spaces isomorphic to the given one.

## Main results

* `AlgebraicGeometry.Space.exists_propertyUpToIso_union_image`: the property passes from an open
  subspace to its union with the image of an affine open subscheme.

## References

* [Stacks Project, Tag 08GP](https://stacks.math.columbia.edu/tag/08GP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : AlgebraicSpaces B S hS)
  (P : (Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) → (Y ⟶ X.1) → Prop)

/-! ### Properties up to isomorphism -/

/-- The property that `P` holds for every space over `X` that is isomorphic to the given one. -/
def propertyUpToIso (Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (g : Y ⟶ X.1) : Prop :=
  ∀ (Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (e : Z ≅ Y), P Z (e.hom ≫ g)

/-- The property `propertyUpToIso` passes along isomorphisms over `X`. -/
theorem propertyUpToIso_of_iso {F F' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {g : F ⟶ X.1}
    {g' : F' ⟶ X.1} (e : F ≅ F') (h : propertyUpToIso B S hS X P F' g') (hg : e.hom ≫ g' = g) :
    propertyUpToIso B S hS X P F g :=
  fun Z eZ ↦ by simpa [hg] using h Z (eZ ≪≫ e)

/-- If `P` holds for the affine spaces étale over `X`, then so does `propertyUpToIso`. -/
theorem propertyUpToIso_of_isAffineSpace
    (haff : ∀ V : SpacesEtale B S hS X, IsAffineSpace B S hS V.1.left.1 → P V.1.left.1 V.1.hom.hom)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAffineSpace B S hS F) (g : F ⟶ X.1)
    (hg : IsEtale B S hS g) : propertyUpToIso B S hS X P F g :=
  fun Z e ↦ haff (siteObjectOfEtaleMap B S hS X Z (hF.of_iso e.symm).isAlgebraicSpace (e.hom ≫ g)
    (isEtale_comp B S hS (isEtale_of_iso B S hS e) hg)) (hF.of_iso e.symm)

/-- The source of a monomorphism to a quasi-separated algebraic space is quasi-separated. -/
private theorem isAbsolutelyQuasiSeparated_of_mono {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (f : F ⟶ G) (hf : Mono f)
    (hG : IsAbsolutelyQuasiSeparated B S hS G) : IsAbsolutelyQuasiSeparated B S hS F :=
  isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hF hG
    (isQuasiSeparated_of_mono B S hS f hf)

/-! ### Passage along elementary distinguished squares -/

section Step

variable (haff : ∀ V : SpacesEtale B S hS X, IsAffineSpace B S hS V.1.left.1 →
  P V.1.left.1 V.1.hom.hom)
  (hstep : ∀ (W V : SpacesEtale B S hS X) (U : Subfunctor W.1.left.1) (f : V.1.left.1 ⟶ W.1.left.1),
    f ≫ W.1.hom.hom = V.1.hom.hom →
    IsElementaryDistinguishedSquare B S hS W.1.left.property U f →
    IsQuasiCompactSpace B S hS W.1.left.1 → IsAbsolutelyQuasiSeparated B S hS W.1.left.1 →
    IsQuasiCompactSpace B S hS U.toFunctor → IsAffineSpace B S hS V.1.left.1 →
    P U.toFunctor (U.ι ≫ W.1.hom.hom) → P V.1.left.1 V.1.hom.hom →
    P (pullback U.ι f) (pullback.fst U.ι f ≫ U.ι ≫ W.1.hom.hom) → P W.1.left.1 W.1.hom.hom)

include hstep in
/-- If `P` passes along elementary distinguished squares, then so does `propertyUpToIso`. -/
private theorem propertyUpToIso_step {W V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hW : IsAlgebraicSpace B S hS W) (g : W ⟶ X.1) (hg : IsEtale B S hS g) (U : Subfunctor W)
    (f : V ⟶ W) (hsq : IsElementaryDistinguishedSquare B S hS hW U f)
    (hWqc : IsQuasiCompactSpace B S hS W) (hWqs : IsAbsolutelyQuasiSeparated B S hS W)
    (hUqc : IsQuasiCompactSpace B S hS U.toFunctor) (hV : IsAffineSpace B S hS V)
    (hQU : propertyUpToIso B S hS X P U.toFunctor (U.ι ≫ g))
    (hQV : propertyUpToIso B S hS X P V (f ≫ g))
    (hQ : propertyUpToIso B S hS X P (pullback U.ι f) (pullback.fst U.ι f ≫ U.ι ≫ g)) :
    propertyUpToIso B S hS X P W g := by
  intro Z e
  have hZalg := hW.of_iso e.symm
  have sq := isElementaryDistinguishedSquare_preimage B S hS hW hZalg U f hsq e.hom
  have hU := Subfunctor.isPullback_preimage e.hom U
  have hk : IsIso (U.fromPreimage e.hom) := hU.isIso_fst_of_isIso
  have hl : IsIso (pullback.fst f e.hom) := (IsPullback.of_hasPullback f e.hom).isIso_fst_of_isIso
  have hZqs : IsAbsolutelyQuasiSeparated B S hS Z :=
    isAbsolutelyQuasiSeparated_of_mono B S hS hZalg e.hom (IsIso.mono_of_iso _) hWqs
  have hUqc' := hUqc.of_iso B S hS (asIso (U.fromPreimage e.hom)).symm
  have hV' := hV.of_iso (asIso (pullback.fst f e.hom)).symm
  let W' := siteObjectOfEtaleMap B S hS X Z hZalg (e.hom ≫ g)
    (isEtale_comp B S hS (isEtale_of_iso B S hS e) hg)
  let V' := siteObjectOfEtaleMap B S hS X _ sq.isAlgebraicSpace
    (pullback.snd f e.hom ≫ e.hom ≫ g) (isEtale_comp B S hS sq.isEtale W'.2)
  let a := pullback.map (U.preimage e.hom).ι (pullback.snd f e.hom) U.ι f (U.fromPreimage e.hom)
    (pullback.fst f e.hom) e.hom hU.w.symm pullback.condition.symm
  have hai : IsIso a := inferInstance
  have ha : a ≫ pullback.fst U.ι f ≫ U.ι ≫ g =
      pullback.fst (U.preimage e.hom).ι (pullback.snd f e.hom) ≫ (U.preimage e.hom).ι ≫
        e.hom ≫ g := by
    rw [pullback.lift_fst_assoc, Category.assoc, hU.w_assoc g]
  have hP {F F' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {k : F ⟶ X.1} {k' : F' ⟶ X.1} (i : F ⟶ F')
      (_ : IsIso i) (h : propertyUpToIso B S hS X P F' k') (hk : i ≫ k' = k) : P F k :=
    hk ▸ h F (asIso i)
  refine hstep W' V' (U.preimage e.hom) (pullback.snd f e.hom) rfl sq (hWqc.of_iso B S hS e.symm)
    hZqs hUqc' hV' (hP (U.fromPreimage e.hom) hk hQU (hU.w_assoc g))
    (hP (pullback.fst f e.hom) hl hQV (pullback.condition_assoc g))
    (hP a hai hQ ha)

include haff hstep in
/-- Let `U ⊆ W` be open subspaces of an algebraic space `F` étale over `X`.  If `propertyUpToIso`
holds for `U` and `U ×_F V`, where `V` is an affine space and `U` and `V ⟶ W` form an elementary
distinguished square, then it holds for `W`. -/
private theorem propertyUpToIso_step_of_le {F V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hFqs : IsAbsolutelyQuasiSeparated B S hS F) (g : F ⟶ X.1) (hg : IsEtale B S hS g)
    {U W : Subfunctor F} (hW : IsOpenSubspace B S hS W) (h : U ≤ W) (f : V ⟶ W.toFunctor)
    (hsq : IsElementaryDistinguishedSquare B S hS hW.1 (Subfunctor.range (Subfunctor.homOfLe h)) f)
    (hUqc : IsQuasiCompactSpace B S hS U.toFunctor) (hWqc : IsQuasiCompactSpace B S hS W.toFunctor)
    (hV : IsAffineSpace B S hS V) (hQU : propertyUpToIso B S hS X P U.toFunctor (U.ι ≫ g))
    (hQ : propertyUpToIso B S hS X P (pullback U.ι (f ≫ W.ι))
      (pullback.fst U.ι (f ≫ W.ι) ≫ U.ι ≫ g)) :
    propertyUpToIso B S hS X P W.toFunctor (W.ι ≫ g) := by
  let t := Subfunctor.toRange (Subfunctor.homOfLe h)
  have ht' : inv t ≫ U.ι = (Subfunctor.range (Subfunctor.homOfLe h)).ι ≫ W.ι :=
    Subfunctor.inv_toRange_homOfLe_ι h
  have ht : t ≫ (Subfunctor.range (Subfunctor.homOfLe h)).ι ≫ W.ι = U.ι :=
    ((IsIso.inv_comp_eq t).1 ht').symm
  have hw : (pullback.fst U.ι (f ≫ W.ι) ≫ t) ≫ (Subfunctor.range (Subfunctor.homOfLe h)).ι =
      pullback.snd U.ι (f ≫ W.ι) ≫ f := by
    rw [← cancel_mono W.ι, Category.assoc, Category.assoc, ht, pullback.condition, Category.assoc]
  have hp : IsPullback (pullback.fst U.ι (f ≫ W.ι) ≫ t) (pullback.snd U.ι (f ≫ W.ι))
      (Subfunctor.range (Subfunctor.homOfLe h)).ι f :=
    .of_isLimit (c := PullbackCone.mk _ _ hw) (PullbackCone.IsLimit.mk hw
      (fun s ↦ pullback.lift (s.fst ≫ inv t) s.snd (by
        rw [Category.assoc, ht', s.condition_assoc]))
      (fun s ↦ by rw [pullback.lift_fst_assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id])
      (fun s ↦ pullback.lift_snd _ _ _)
      fun s m h₁ h₂ ↦ pullback.hom_ext (by
        rw [pullback.lift_fst, ← h₁, Category.assoc, Category.assoc, IsIso.hom_inv_id,
          Category.comp_id]) (by rw [pullback.lift_snd, h₂]))
  have hWe : IsEtale B S hS (W.ι ≫ g) := isEtale_comp B S hS (isEtale_ι_of_isOpenSubspace hW) hg
  refine propertyUpToIso_step B S hS X P hstep hW.1 (W.ι ≫ g) hWe _ f hsq hWqc
    (isAbsolutelyQuasiSeparated_of_mono B S hS hW.1 W.ι inferInstance hFqs)
    (hUqc.of_iso B S hS (asIso t)) hV
    (propertyUpToIso_of_iso B S hS X P (asIso t).symm hQU ?_)
    (propertyUpToIso_of_isAffineSpace B S hS X P haff hV _ (isEtale_comp B S hS hsq.isEtale hWe))
    (propertyUpToIso_of_iso B S hS X P hp.isoPullback.symm hQ ?_)
  · rw [Iso.symm_hom, asIso_inv, reassoc_of% ht']
  · rw [Iso.symm_hom, Iso.inv_comp_eq, hp.isoPullback_hom_fst_assoc, Category.assoc,
      ← reassoc_of% ht]

/-! ### Schemes -/

include haff hstep in
/-- The property `propertyUpToIso` holds for every quasi-compact open subscheme of a
quasi-separated scheme étale over `X`. -/
private theorem propertyUpToIso_representableOpenSubobject (T : BigFppfOver B S hS)
    (g : yoneda.obj T ⟶ X.1) (hg : IsEtale B S hS g)
    (hT : QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj T))
    (A : ((BigFppfOver.toScheme B S hS).obj T).Opens)
    (hA : IsCompact (A : Set ((BigFppfOver.toScheme B S hS).obj T))) :
    propertyUpToIso B S hS X P (representableOpenSubobject B S hS T A).toFunctor
      ((representableOpenSubobject B S hS T A).ι ≫ g) := by
  let R := representableOpenSubobject B S hS T
  have hR := representableOpenSubobject_isOpen B S hS T
  have hTalg := isAlgebraicSpace_yoneda B S hS T
  have hRqc {V : ((BigFppfOver.toScheme B S hS).obj T).Opens}
      (hV : IsCompact (V : Set ((BigFppfOver.toScheme B S hS).obj T))) :
      IsQuasiCompactSpace B S hS (R V).toFunctor :=
    representableOpenSubobject_isQuasiCompact B S hS T V (isCompact_iff_compactSpace.1 hV)
  refine DCAG.AlgebraicGeometry.InductionPrinciple.induction_isCompact_open
    (fun U ↦ propertyUpToIso B S hS X P (R U).toFunctor ((R U).ι ≫ g))
    (fun U hU ↦ propertyUpToIso_of_isAffineSpace B S hS X P haff
      (isAffineSpace_representableOpenSubobject B S hS T hU) _
      (isEtale_comp B S hS (isEtale_ι_of_isOpenSubspace (hR U)) hg))
    (fun U V hU hV hQU _ hQ ↦ ?_) A hA
  obtain ⟨W, hW, hUW, f, hr, hf, hsq⟩ := open_union_square B S hS hTalg (R U) (R V) (hR U) (hR V)
  obtain rfl : W = R (U ⊔ V) := openSubspace_eq_of_pointsMap_range_eq B S hS hTalg _ _ hW (hR _)
    (hr.trans (Set.ext fun x ↦ by
      simp only [R, Set.mem_union, mem_range_pointsMap_representableOpenSubobject_iff]
      rfl))
  refine propertyUpToIso_step_of_le B S hS X P haff hstep
    ((isAbsolutelyQuasiSeparated_yoneda_iff_quasiSeparatedSpace B S hS T).2 hT) g hg hW hUW f hsq
    (hRqc hU) (hRqc (hU.union hV.isCompact))
    (isAffineSpace_representableOpenSubobject B S hS T hV) hQU ?_
  have hinf := Subfunctor.isPullback_homOfLe (representableOpenSubobject_inf B S hS T U V)
  rw [hf]
  refine propertyUpToIso_of_iso B S hS X P hinf.isoPullback.symm hQ ?_
  rw [Iso.symm_hom, Iso.inv_comp_eq, hinf.isoPullback_hom_fst_assoc, ← Category.assoc,
    Subfunctor.homOfLe_ι]

include haff hstep in
/-- The property `propertyUpToIso` holds for every quasi-compact and quasi-separated scheme étale
over `X`. -/
private theorem propertyUpToIso_of_representable {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (g : F ⟶ X.1) (hg : IsEtale B S hS g) (hqc : IsQuasiCompactSpace B S hS F)
    (hqs : IsAbsolutelyQuasiSeparated B S hS F) (T : BigFppfOver B S hS)
    (e : F ≅ yoneda.obj T) : propertyUpToIso B S hS X P F g := by
  have := compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS (hqc.of_iso B S hS e)
  have hT := (isAbsolutelyQuasiSeparated_yoneda_iff_quasiSeparatedSpace B S hS T).1
    (isAbsolutelyQuasiSeparated_of_mono B S hS (isAlgebraicSpace_yoneda B S hS T) e.inv
      (IsIso.mono_of_iso _) hqs)
  have h := propertyUpToIso_representableOpenSubobject B S hS X P haff hstep T (e.inv ≫ g)
    (isEtale_comp B S hS (isEtale_of_iso B S hS e.symm) hg) hT ⊤ isCompact_univ
  rw [representableOpenSubobject_top] at h
  exact propertyUpToIso_of_iso B S hS X P (e ≪≫ (asIso (⊤ : Subfunctor (yoneda.obj T)).ι).symm) h
    (by simp)

include haff hstep in
/-- Let `(U, f : T ⟶ F)` be an elementary distinguished square with a scheme `T`, and `C` an open
subspace that contains `U` and has `propertyUpToIso`.  Then so does the union of `C` and the image
of an affine open subscheme of `T`. -/
theorem exists_propertyUpToIso_union_image {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hFqs : IsAbsolutelyQuasiSeparated B S hS F)
    (g : F ⟶ X.1) (hg : IsEtale B S hS g) (T : BigFppfOver B S hS) (U : Subfunctor F)
    (f : yoneda.obj T ⟶ F) (hsq : IsElementaryDistinguishedSquare B S hS hF U f)
    (C : Subfunctor F) (hC : IsOpenSubspace B S hS C) (hUC : U ≤ C)
    (hCqc : IsQuasiCompactSpace B S hS C.toFunctor)
    (hQC : propertyUpToIso B S hS X P C.toFunctor (C.ι ≫ g))
    (A : ((BigFppfOver.toScheme B S hS).obj T).affineOpens) :
    ∃ (D : Subfunctor F) (_hD : IsOpenSubspace B S hS D),
      C ≤ D ∧ IsQuasiCompactSpace B S hS D.toFunctor ∧
      propertyUpToIso B S hS X P D.toFunctor (D.ι ≫ g) ∧
      Set.range (pointsMap B S hS D.toFunctor D.ι) =
        Set.range (pointsMap B S hS C.toFunctor C.ι) ∪
        Set.range (pointsMap B S hS (representableOpenSubobject B S hS T A).toFunctor
          ((representableOpenSubobject B S hS T A).ι ≫ f)) := by
  let R := representableOpenSubobject B S hS T A
  have hR := representableOpenSubobject_isOpen B S hS T A
  have hRaff := isAffineSpace_representableOpenSubobject B S hS T A.2
  have hRqc := hRaff.isQuasiCompactSpace
  obtain ⟨D, hD, hCD, f', hr, hf', hsq'⟩ :=
    isElementaryDistinguishedSquare_openRestriction B S hS hF U f hsq R hR C hC hUC
  have hDqc : IsQuasiCompactSpace B S hS D.toFunctor :=
    isQuasiCompactSpace_of_isCompact_range B S hS hF hD (hr ▸
      (pointsRange_isCompact B S hS hC.1 C.ι hCqc).union
        (pointsRange_isCompact B S hS hR.1 (R.ι ≫ f) hRqc))
  have he : IsEtale B S hS (R.ι ≫ f) :=
    isEtale_comp B S hS (isEtale_ι_of_isOpenSubspace hR) hsq.isEtale
  have hsnd : IsOpenImmersion B S hS (pullback.snd C.ι (f' ≫ D.ι)) :=
    (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback
      (IsPullback.of_hasPullback C.ι (f' ≫ D.ι)) hC.2
  obtain ⟨L, l, k, hk⟩ := hsnd.1 (representableOpenSubobjectIso B S hS T A).hom
  have : IsIso k := hk.isIso_fst_of_isIso
  refine ⟨D, hD, hCD, hDqc, propertyUpToIso_step_of_le B S hS X P haff hstep hFqs g hg hD hCD f'
    hsq' hCqc hDqc hRaff hQC (propertyUpToIso_of_representable B S hS X P haff hstep _ ?_
      (isQuasiCompactSpace_pullback B S hS C.ι (f' ≫ D.ι) hC.1 hF hCqc hRqc hFqs) ?_ L
      (asIso k).symm), hr⟩
  · rw [pullback.condition_assoc]
    exact isEtale_comp B S hS (isEtale_of_isOpenImmersion B S hS hsnd)
      (isEtale_comp B S hS (hf' ▸ he) hg)
  · exact isAbsolutelyQuasiSeparated_of_mono B S hS
      (isAlgebraicSpace_pullback B S hS C.ι (f' ≫ D.ι) hC.1 hR.1 hF) (pullback.snd C.ι (f' ≫ D.ι))
      inferInstance
      (isAbsolutelyQuasiSeparated_of_mono B S hS hR.1
        (representableOpenSubobjectIso B S hS T A).inv (IsIso.mono_of_iso _)
        (isAbsolutelyQuasiSeparated_yoneda_of_isAffine B S hS _ A.2))

end Step

end AlgebraicGeometry.Space

end
