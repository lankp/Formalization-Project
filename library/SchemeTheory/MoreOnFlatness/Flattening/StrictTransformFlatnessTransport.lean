/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/StrictTransformFlatnessTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Divisors.CompositeCentre
public import SchemeTheory.Divisors.CompositionBlowUp
public import SchemeTheory.Divisors.Transform.Flat
public import SchemeTheory.Divisors.Transform.InverseImageCentre
public import SchemeTheory.MoreOnFlatness.Flattening.SupportedSectionsFlatPullback

/-!
# Flatness of strict transforms under changes of the module, the centre and the base

## Main results

* `AlgebraicGeometry.isFlatOver_strictTransformSheaf_of_isFlatOver`: the strict transform of a
  module that is flat over the base is flat over the blowup.
* `AlgebraicGeometry.isFlatOver_strictTransformSheaf_mul`: if the strict transform with respect to
  `I` is flat, then so is that with respect to `I * J`.
* `AlgebraicGeometry.exists_isFlatOverAt_strictTransformSheaf_iff_of_etale`: flatness of the strict
  transform at a point may be checked after an étale base change and a flat pullback of the source.
* `AlgebraicGeometry.isFlatOver_strictTransformSheaf_restrict`: if the strict transform is flat,
  then so is its restriction to an open of the base.

## References

* [Stacks Project, Tag 0805](https://stacks.math.columbia.edu/tag/0805)
* [Stacks Project, Tag 080A](https://stacks.math.columbia.edu/tag/080A)
* [Stacks Project, Tag 080F](https://stacks.math.columbia.edu/tag/080F)
* [Stacks Project, Tag 080I](https://stacks.math.columbia.edu/tag/080I)
* [Stacks Project, Tag 01U8](https://stacks.math.columbia.edu/tag/01U8)
* [Stacks Project, Tag 02JZ](https://stacks.math.columbia.edu/tag/02JZ)
* [Stacks Project, Tag 05B9](https://stacks.math.columbia.edu/tag/05B9)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- The strict transform of a quasi-coherent module that is flat over `S` is flat over the blowup of
`S`. -/
theorem isFlatOver_strictTransformSheaf_of_isFlatOver (f : X ⟶ S) (I : S.IdealSheafData)
    (F : X.Modules) [F.IsQuasicoherent] (hF : IsFlatOver f.toLRSHom.toShHom F) :
    IsFlatOver (pullback.snd f (blowUpToBase I)).toLRSHom.toShHom
      (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) F) := by
  have hiso : IsIso (DCAG.StrictTransform.π f (blowUpToBase I) (exceptionalIdeal I) F) :=
    isIso_strictTransformSheaf_quotient_of_flat_at_exceptional f I F fun x _ ↦ hF x
  let Fm : SheafOfModules.{u} (structureSheafRing X.toRingedSpace) := F
  have : Fm.IsQuasicoherent := ‹F.IsQuasicoherent›
  exact fun x ↦ isFlatOverAt_of_moduleIso _ (@asIso _ _ _ _ _ hiso) x
    (modulePullback_isFlatOver (IsPullback.of_hasPullback f (blowUpToBase I)) Fm hF x)

/-- Flatness of a module over a base is invariant under isomorphisms of both schemes and of the
module. -/
theorem isFlatOver_iff_of_schemeIsos {X T X' T' : Scheme.{u}} (g : X ⟶ T) (g' : X' ⟶ T')
    (eX : X ≅ X') (eT : T ≅ T') (hcomm : g ≫ eT.hom = eX.hom ≫ g')
    (G : X.Modules) (G' : X'.Modules) [G.IsQuasicoherent] [G'.IsQuasicoherent]
    (eG : G ≅ (Scheme.Modules.pullback eX.hom).obj G') :
    IsFlatOver g.toLRSHom.toShHom G ↔ IsFlatOver g'.toLRSHom.toShHom G' := by
  have hModule : IsFlatOver (g ≫ eT.hom).toLRSHom.toShHom G ↔
      IsFlatOver (g ≫ eT.hom).toLRSHom.toShHom ((Scheme.Modules.pullback eX.hom).obj G') :=
    forall_congr' fun x ↦ isFlatOverAt_iff_of_moduleIso (g ≫ eT.hom).toLRSHom.toShHom eG x
  have hcomm' : IsFlatOver (eX.hom ≫ g').toLRSHom.toShHom
        ((Scheme.Modules.pullback eX.hom).obj G') ↔
      IsFlatOver (g ≫ eT.hom).toLRSHom.toShHom
        ((Scheme.Modules.pullback eX.hom).obj G') := by rw [hcomm]
  exact (isFlatOver_comp_iff_of_etale g eT.hom G).symm.trans (hModule.trans
    (hcomm'.symm.trans (isFlatOver_iff_modulePullback_isFlatOver eX.hom g' G').symm))

/-- Flatness of the strict transform is invariant under isomorphisms of the module. -/
theorem isFlatOver_strictTransformSheaf_of_iso (f : X ⟶ S) (I : S.IdealSheafData)
    {F G : X.Modules} (e : F ≅ G)
    (h : IsFlatOver (pullback.snd f (blowUpToBase I)).toLRSHom.toShHom
      (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) F)) :
    IsFlatOver (pullback.snd f (blowUpToBase I)).toLRSHom.toShHom
      (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) G) :=
  fun x ↦ isFlatOverAt_of_moduleIso _
    (DCAG.SupportedQuotient.supportedSectionsCokernelIso
      (DCAG.StrictTransform.exceptionalPreimage f (blowUpToBase I) (exceptionalIdeal I))
      ((Scheme.Modules.pullback (pullback.fst f (blowUpToBase I))).mapIso e)) x (h x)

/-- Let the blowup in `K` be the composite of the blowups in `I` and `J`, where the closed subset of
`K` is the union of that of `I` and the image of that of `J`.  If the strict transform of `F` with
respect to `I` is flat, then so is that with respect to `K`. -/
theorem isFlatOver_strictTransformSheaf_transport_comp (f : X ⟶ S) (I K : S.IdealSheafData)
    (J : (blowUp I).IdealSheafData)
    (hK : K.supportSet = I.supportSet ∪ (blowUpToBase I).base '' J.supportSet)
    (e : Over.mk (blowUpToBase J ≫ blowUpToBase I) ≅ Over.mk (blowUpToBase K))
    (F : X.Modules) [F.IsQuasicoherent]
    (hflat : IsFlatOver (pullback.snd f (blowUpToBase I)).toLRSHom.toShHom
      (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) F)) :
    IsFlatOver (pullback.snd f (blowUpToBase K)).toLRSHom.toShHom
      (DCAG.StrictTransform.sheaf f (blowUpToBase K) (exceptionalIdeal K) F) := by
  set f₁ : DCAG.StrictTransform.baseChange f (blowUpToBase I) ⟶ blowUp I :=
    pullback.snd f (blowUpToBase I)
  set QI := DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) F
  have : QI.IsQuasicoherent := inferInstance
  have : (DCAG.StrictTransform.sheaf f₁ (blowUpToBase J)
      (exceptionalIdeal J) QI).IsQuasicoherent := inferInstance
  have : (DCAG.StrictTransform.sheaf f (blowUpToBase K)
      (exceptionalIdeal K) F).IsQuasicoherent := inferInstance
  obtain ⟨g, -, hq, eQ, -⟩ :=
    DCAG.StrictTransform.strictTransformSheaf_comp_blowUp f I K J hK e F
  exact (isFlatOver_iff_of_schemeIsos (pullback.snd f₁ (blowUpToBase J))
    (pullback.snd f (blowUpToBase K)) g ((Over.forget S).mapIso e) hq.symm
    (DCAG.StrictTransform.sheaf f₁ (blowUpToBase J) (exceptionalIdeal J) QI)
    (DCAG.StrictTransform.sheaf f (blowUpToBase K) (exceptionalIdeal K) F) eQ.symm).mp
    (isFlatOver_strictTransformSheaf_of_isFlatOver f₁ J QI hflat)

/-- If the strict transform of `F` with respect to `I` is flat over the blowup in `I`, then that
with respect to `I * J` is flat over the blowup in `I * J`. -/
theorem isFlatOver_strictTransformSheaf_mul (f : X ⟶ S) (I J : S.IdealSheafData)
    (F : X.Modules) [F.IsQuasicoherent]
    (hflat : IsFlatOver (pullback.snd f (blowUpToBase I)).toLRSHom.toShHom
      (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) F)) :
    IsFlatOver (pullback.snd f (blowUpToBase (I * J))).toLRSHom.toShHom
      (DCAG.StrictTransform.sheaf f (blowUpToBase (I * J)) (exceptionalIdeal (I * J)) F) :=
  isFlatOver_strictTransformSheaf_transport_comp f I (I * J) (J.comap (blowUpToBase I))
    (supportSet_mul_eq_union_image_comap I J) (blowUpMulIso I J) F hflat

/-- Let `k` be a morphism of base changes over a morphism of blowups that is compatible with
`e : T ⟶ S`.  The inverse image under `k` of the inverse image of the exceptional divisor is the
inverse image of the exceptional divisor. -/
theorem preimage_compl_exceptionalComplement_eq_of_comp_snd {Y T : Scheme.{u}} (f : X ⟶ S)
    (f' : Y ⟶ T) (e : T ⟶ S) (I : S.IdealSheafData) (b : blowUp (I.comap e) ⟶ blowUp I)
    (hb : blowUpToBase (I.comap e) ≫ e = b ≫ blowUpToBase I)
    (k : DCAG.StrictTransform.baseChange f' (blowUpToBase (I.comap e)) ⟶
      DCAG.StrictTransform.baseChange f (blowUpToBase I))
    (hkq : k ≫ pullback.snd f (blowUpToBase I) = pullback.snd f' (blowUpToBase (I.comap e)) ≫ b) :
    k.base ⁻¹' ((DCAG.StrictTransform.exceptionalComplement f (blowUpToBase I)
        (exceptionalIdeal I) : Set (DCAG.StrictTransform.baseChange f (blowUpToBase I))))ᶜ =
      DCAG.StrictTransform.exceptionalPreimage f' (blowUpToBase (I.comap e))
        (exceptionalIdeal (I.comap e)) := by
  rw [← DCAG.StrictTransform.exceptionalPreimage_eq_compl]
  change k.base ⁻¹' ((pullback.snd f (blowUpToBase I)).base ⁻¹'
      ((I.comap (blowUpToBase I)).support : Set (blowUp I))) =
    (pullback.snd f' (blowUpToBase (I.comap e))).base ⁻¹'
      (((I.comap e).comap (blowUpToBase (I.comap e))).support : Set (blowUp (I.comap e)))
  simp only [Scheme.IdealSheafData.support_comap]
  refine Set.ext fun y ↦ ?_
  have h₁ : pullback.snd f (blowUpToBase I) (k y) =
      b (pullback.snd f' (blowUpToBase (I.comap e)) y) := congrArg (fun a ↦ a y) hkq
  have h₂ : e (blowUpToBase (I.comap e) (pullback.snd f' (blowUpToBase (I.comap e)) y)) =
      blowUpToBase I (b (pullback.snd f' (blowUpToBase (I.comap e)) y)) :=
    congrArg (fun a ↦ a (pullback.snd f' (blowUpToBase (I.comap e)) y)) hb
  change blowUpToBase I (pullback.snd f (blowUpToBase I) (k y)) ∈ I.support ↔
    e (blowUpToBase (I.comap e) (pullback.snd f' (blowUpToBase (I.comap e)) y)) ∈ I.support
  rw [h₁, h₂]

/-- Let `k` be a flat morphism of base changes over `j : Y ⟶ X` and over a morphism of blowups that
is compatible with `e : T ⟶ S`.  The pullback along `k` of the strict transform of `F` is the strict
transform of `j^* F`. -/
theorem nonempty_pullback_strictTransformSheaf_iso_of_flat {Y T : Scheme.{u}} (f : X ⟶ S)
    (f' : Y ⟶ T) (e : T ⟶ S) (j : Y ⟶ X) (I : S.IdealSheafData) (F : X.Modules)
    [F.IsQuasicoherent] (b : blowUp (I.comap e) ⟶ blowUp I)
    (hb : blowUpToBase (I.comap e) ≫ e = b ≫ blowUpToBase I)
    (k : DCAG.StrictTransform.baseChange f' (blowUpToBase (I.comap e)) ⟶
      DCAG.StrictTransform.baseChange f (blowUpToBase I)) [Flat k]
    (hkp : k ≫ pullback.fst f (blowUpToBase I) = pullback.fst f' (blowUpToBase (I.comap e)) ≫ j)
    (hkq : k ≫ pullback.snd f (blowUpToBase I) = pullback.snd f' (blowUpToBase (I.comap e)) ≫ b) :
    Nonempty ((Scheme.Modules.pullback k).obj
        (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) F) ≅
      DCAG.StrictTransform.sheaf f' (blowUpToBase (I.comap e))
        (exceptionalIdeal (I.comap e)) ((Scheme.Modules.pullback j).obj F)) := by
  refine ⟨?_⟩
  change (Scheme.Modules.pullback k).obj (cokernel (supportedSectionsι
      (DCAG.StrictTransform.exceptionalPreimage f (blowUpToBase I) (exceptionalIdeal I))
      ((Scheme.Modules.pullback (pullback.fst f (blowUpToBase I))).obj F))) ≅ _
  rw [DCAG.StrictTransform.exceptionalPreimage_eq_compl f (blowUpToBase I) (exceptionalIdeal I)]
  refine DCAG.SupportedQuotient.flatPullbackSupportedSectionsCokernelIso k
    (DCAG.StrictTransform.exceptionalComplement f (blowUpToBase I) (exceptionalIdeal I))
    ((Scheme.Modules.pullback (pullback.fst f (blowUpToBase I))).obj F) ≪≫ ?_
  rw [preimage_compl_exceptionalComplement_eq_of_comp_snd f f' e I b hb k hkq]
  exact DCAG.SupportedQuotient.supportedSectionsCokernelIso _
    ((Scheme.Modules.pullbackComp k _).app F ≪≫ (Scheme.Modules.pullbackCongr hkp).app F ≪≫
      ((Scheme.Modules.pullbackComp _ j).app F).symm)

/-- Let `e : T ⟶ S` be étale and `j : Y ⟶ X` flat with `j ≫ f = f' ≫ e`.  There is a morphism `k`
from the base change of `f'` along the blowup of `T` in `I·𝒪_T` to the base change of `f` along the
blowup of `S` in `I`, a base change of `j`, such that the strict transform of `j^* F` is flat at `y`
if and only if that of `F` is flat at `k y`. -/
theorem exists_isFlatOverAt_strictTransformSheaf_iff_of_etale {Y T : Scheme.{u}}
    (f : X ⟶ S) (f' : Y ⟶ T) (e : T ⟶ S) (j : Y ⟶ X) [Etale e] [Flat j] (hcomm : j ≫ f = f' ≫ e)
    (I : S.IdealSheafData) (F : X.Modules) [F.IsQuasicoherent] :
    ∃ k : DCAG.StrictTransform.baseChange f' (blowUpToBase (I.comap e)) ⟶
        DCAG.StrictTransform.baseChange f (blowUpToBase I),
      IsPullback (pullback.fst f' (blowUpToBase (I.comap e))) k j
        (pullback.fst f (blowUpToBase I)) ∧
      ∀ y : DCAG.StrictTransform.baseChange f' (blowUpToBase (I.comap e)),
        IsFlatOverAt (pullback.snd f (blowUpToBase I)).toLRSHom.toShHom
            (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) F) (k y) ↔
          IsFlatOverAt (pullback.snd f' (blowUpToBase (I.comap e))).toLRSHom.toShHom
            (DCAG.StrictTransform.sheaf f' (blowUpToBase (I.comap e))
              (exceptionalIdeal (I.comap e))
              ((Scheme.Modules.pullback j).obj F)) y := by
  set q := pullback.snd f (blowUpToBase I)
  set q' := pullback.snd f' (blowUpToBase (I.comap e))
  obtain ⟨b, hb⟩ := exists_isPullback_blowUpToBase_comap e I
  have hkcomm : (pullback.fst f' (blowUpToBase (I.comap e)) ≫ j) ≫ f =
      (q' ≫ b) ≫ blowUpToBase I := by
    rw [Category.assoc, hcomm, ← Category.assoc, pullback.condition, Category.assoc, hb.w,
      Category.assoc]
  set k := pullback.lift (pullback.fst f' (blowUpToBase (I.comap e)) ≫ j) (q' ≫ b) hkcomm
  have hkp : k ≫ pullback.fst f (blowUpToBase I) =
      pullback.fst f' (blowUpToBase (I.comap e)) ≫ j := pullback.lift_fst _ _ _
  have hkq : k ≫ q = q' ≫ b := pullback.lift_snd _ _ _
  have hkpb : IsPullback (pullback.fst f' (blowUpToBase (I.comap e))) k j
      (pullback.fst f (blowUpToBase I)) := by
    refine .of_bot ?_ hkp.symm (.of_hasPullback f (blowUpToBase I))
    rw [hkq, hcomm]
    exact (IsPullback.of_hasPullback f' (blowUpToBase (I.comap e))).paste_vert hb
  have : Flat k := MorphismProperty.of_isPullback (P := @Flat) hkpb inferInstance
  have : Etale b := MorphismProperty.of_isPullback (P := @Etale) hb inferInstance
  obtain ⟨eQ⟩ := nonempty_pullback_strictTransformSheaf_iso_of_flat f f' e j I F b hb.w k hkp hkq
  refine ⟨k, hkpb, fun y ↦ (isFlatOverAt_iff_modulePullback_isFlatOverAt k q _ y
    (Flat.stalkMap k y)).trans ((isFlatOverAt_iff_of_moduleIso (k ≫ q).toLRSHom.toShHom eQ y).trans
      ?_)⟩
  rw [hkq]
  exact isFlatOverAt_comp_iff_of_etale q' b _ y

/-- If the strict transform of `F` is flat over the blowup of `S` in `I`, then for every open `V` of
`S` the strict transform of the restriction of `F` is flat over the blowup of `V` in the restriction
of `I`. -/
theorem isFlatOver_strictTransformSheaf_restrict (f : X ⟶ S) (I : S.IdealSheafData)
    (F : X.Modules) [F.IsQuasicoherent] (V : S.Opens)
    (h : IsFlatOver (pullback.snd f (blowUpToBase I)).toLRSHom.toShHom
      (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) F)) :
    IsFlatOver (pullback.snd (f ∣_ V) (blowUpToBase (I.comap V.ι))).toLRSHom.toShHom
      (DCAG.StrictTransform.sheaf (f ∣_ V) (blowUpToBase (I.comap V.ι))
        (exceptionalIdeal (I.comap V.ι))
        ((Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).obj F)) := by
  obtain ⟨k, -, hk⟩ := exists_isFlatOverAt_strictTransformSheaf_iff_of_etale f (f ∣_ V) V.ι
    (f ⁻¹ᵁ V).ι (morphismRestrict_ι f V).symm I F
  exact fun y ↦ (hk y).mp (h (k y))

end AlgebraicGeometry
