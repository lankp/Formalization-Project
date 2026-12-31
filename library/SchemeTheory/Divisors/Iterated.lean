/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/StrictTransform/Iterated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import SchemeTheory.Divisors.AlgebraicGeometry.StrictTransform.Basic
public import SchemeTheory.Divisors.IteratedBaseChange.Basic
public import SchemeTheory.Divisors.ReesAlgebra.BlowUp

/-!
# Exceptional divisors under iterated base change

Let `f : X ⟶ S` be a morphism of schemes, `b` the blowup of `S` in `I`, `c` the blowup of the result
in `J`, and `K` a center on `S` whose blowup is the composite of `b` and `c` and whose support is
`Supp I ∪ b (Supp J)`. The iterated base change of `X` is the base change to the blowup in `K`, and
the inverse image of the exceptional divisor of the latter is the union of those of `b` and `c`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.supportedSectionsSubmodule_union_eq`: sections with support in a
  union.
* `DCAG.StrictTransform.supportSet_exceptionalIdeal`: the support of the exceptional divisor.
* `DCAG.StrictTransform.isOpenImmersion_exceptionalComplement_ι_comp_fst`
* `DCAG.StrictTransform.iso_preimage_exceptionalPreimage_blowUp`

## References

* [Stacks Project, Tag 02OS](https://stacks.math.columbia.edu/tag/02OS)
* [Stacks Project, Tag 080D](https://stacks.math.columbia.edu/tag/080D)
* [Stacks Project, Tag 080I](https://stacks.math.columbia.edu/tag/080I)
* [Stacks Project, Tag 084L](https://stacks.math.columbia.edu/tag/084L)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Let `Z` be closed. If `F` has no nonzero section with support in `W` over the opens that do not
meet `Z`, then the sections with support in `Z ∪ W` are those with support in `Z`. -/
lemma supportedSectionsSubmodule_union_eq (Z W : Set X) (hZ : IsClosed Z)
    (F : X.Modules)
    (h : ∀ U : X.Opens, (U : Set X) ∩ Z = ∅ → ∀ s : Γ(F, U),
      s ∈ (supportedSectionsSubmodule W F).toSubmodule.obj (op U) → s = 0) :
    supportedSectionsSubmodule (Z ∪ W) F = supportedSectionsSubmodule Z F := by
  ext ⟨U⟩ s
  refine (mem_supportedSectionsSubmodule_iff (Z ∪ W) F U s).trans
    (Iff.trans ?_ (mem_supportedSectionsSubmodule_iff Z F U s).symm)
  refine ⟨fun hs x hx hxZ ↦ ?_, fun hs x hx hx' ↦ hs x hx fun hxZ ↦ hx' (Or.inl hxZ)⟩
  set V : X.Opens := U ⊓ ⟨Zᶜ, hZ.isOpen_compl⟩ with hV
  have hxV : x ∈ V := ⟨hx, hxZ⟩
  have hle : V ≤ U := inf_le_left
  have ht : F.val.presheaf.map (homOfLE hle).op s ∈
      (supportedSectionsSubmodule W F).toSubmodule.obj (op V) := by
    refine (mem_supportedSectionsSubmodule_iff W F V _).mpr ?_
    intro y hyV hyW
    exact (TopCat.Presheaf.germ_res_apply F.val.presheaf (homOfLE hle) y hyV s).trans
      (hs y hyV.1 fun hy ↦ hy.elim (fun hyZ ↦ hyV.2 hyZ) hyW)
  have hV0 : (V : Set X) ∩ Z = ∅ := by
    ext y
    exact ⟨fun hy ↦ hy.1.2 hy.2, fun hy ↦ hy.elim⟩
  have h0 := h V hV0 _ ht
  exact (TopCat.Presheaf.germ_res_apply F.val.presheaf (homOfLE hle) x hxV s).symm.trans
    ((congrArg (fun t : Γ(F, V) ↦
        (ConcreteCategory.hom (TopCat.Presheaf.germ F.val.presheaf V x hxV)) t) h0).trans
      (map_zero _))

end AlgebraicGeometry.Scheme.Modules

namespace DCAG.StrictTransform

variable {X S S' S₁ S₂ T : Scheme.{u}}

/-- A morphism that is an isomorphism over an open `V` is injective on the inverse image of `V`. -/
lemma injOn_of_isIso_morphismRestrict (b : S' ⟶ S) (V : S.Opens) [IsIso (b ∣_ V)] :
    Set.InjOn b.base ((b ⁻¹ᵁ V : S'.Opens) : Set S') := by
  have hinj : Function.Injective ((b ⁻¹ᵁ V).ι ≫ b).base := by
    rw [← morphismRestrict_ι, Scheme.Hom.comp_base, TopCat.coe_comp]
    exact V.ι.isOpenEmbedding.injective.comp (b ∣_ V).isOpenEmbedding.injective
  intro x hx y hy h
  exact congrArg Subtype.val (@hinj ⟨x, hx⟩ ⟨y, hy⟩ h)

/-- The statement of `injOn_of_isIso_morphismRestrict` for the inverse image as a set. -/
lemma injOn_preimage_of_isIso_morphismRestrict (b : S' ⟶ S) (V : S.Opens)
    [IsIso (b ∣_ V)] : Set.InjOn b.base (b.base ⁻¹' (V : Set S)) :=
  injOn_of_isIso_morphismRestrict b V

/-- If `Supp K = Supp I ∪ b (Supp J)` and `b` is injective outside the inverse image of `Supp I`,
then `b⁻¹ (Supp K) = b⁻¹ (Supp I) ∪ Supp J`. -/
lemma preimage_supportSet_union_of_injOn (b : S' ⟶ S) (I K : S.IdealSheafData)
    (J : S'.IdealSheafData) (hb : Set.InjOn b.base (b.base ⁻¹' I.supportSetᶜ))
    (hK : K.supportSet = I.supportSet ∪ b.base '' J.supportSet) :
    b.base ⁻¹' K.supportSet = b.base ⁻¹' I.supportSet ∪ J.supportSet := by
  rw [hK]
  ext z
  simp only [Set.mem_preimage, Set.mem_union]
  refine ⟨?_, ?_⟩
  · rintro (hz | ⟨y, hy, hyz⟩)
    · exact Or.inl hz
    · by_cases hzI : b.base z ∈ I.supportSet
      · exact Or.inl hzI
      · have hyI : b.base y ∉ I.supportSet := fun hy' ↦ hzI (hyz ▸ hy')
        exact Or.inr (hb hyI hzI hyz ▸ hy)
  · rintro (hz | hz)
    · exact Or.inl hz
    · exact Or.inr ⟨z, hz, rfl⟩

/-- The support of the exceptional divisor is the inverse image of the support of the center. -/
lemma supportSet_exceptionalIdeal (I : S.IdealSheafData) :
    (AlgebraicGeometry.exceptionalIdeal I).supportSet =
      (AlgebraicGeometry.blowUpToBase I).base ⁻¹' I.supportSet :=
  congrArg
    (fun C : Closeds (AlgebraicGeometry.blowUp I) ↦ (C : Set (AlgebraicGeometry.blowUp I)))
    (Scheme.IdealSheafData.support_comap I (AlgebraicGeometry.blowUpToBase I))

/-- If `Supp K = Supp I ∪ b (Supp J)` for the blowup `b` in `I`, then `b⁻¹ (Supp K)` is the union of
the exceptional divisor and `Supp J`. -/
lemma preimage_supportSet_blowUp (I K : S.IdealSheafData)
    (J : (AlgebraicGeometry.blowUp I).IdealSheafData)
    [IsIso (AlgebraicGeometry.blowUpToBase I ∣_ I.support.compl)]
    (hK : K.supportSet = I.supportSet ∪
      (AlgebraicGeometry.blowUpToBase I).base '' J.supportSet) :
    (AlgebraicGeometry.blowUpToBase I).base ⁻¹' K.supportSet =
      (AlgebraicGeometry.exceptionalIdeal I).supportSet ∪ J.supportSet := by
  rw [supportSet_exceptionalIdeal]
  exact preimage_supportSet_union_of_injOn _ I K J
    (injOn_preimage_of_isIso_morphismRestrict _ I.support.compl) hK

/-- If `b : S' ⟶ S` is an isomorphism over an open `V`, then the projection of `X ×_S S'` to `X` is
an open immersion over `V`. -/
lemma isOpenImmersion_preimage_ι_comp_fst (f : X ⟶ S) (b : S' ⟶ S) (V : S.Opens)
    [IsIso (b ∣_ V)] :
    IsOpenImmersion ((pullback.snd f b ⁻¹ᵁ (b ⁻¹ᵁ V)).ι ≫ pullback.fst f b) := by
  have h1 : f ≫ 𝟙 S = 𝟙 X ≫ f := by simp
  have h2 : ((b ⁻¹ᵁ V).ι ≫ b) ≫ 𝟙 S = (b ∣_ V) ≫ V.ι := by
    simp [morphismRestrict_ι b V]
  have hcomp : (pullbackLeftPullbackSndIso f b (b ⁻¹ᵁ V).ι).hom ≫
      pullback.map f ((b ⁻¹ᵁ V).ι ≫ b) f V.ι (𝟙 X) (b ∣_ V) (𝟙 S) h1 h2 ≫
        pullback.fst f V.ι =
      pullback.fst (pullback.snd f b) (b ⁻¹ᵁ V).ι ≫ pullback.fst f b := by
    rw [pullback.map, pullback.lift_fst, Category.comp_id, pullbackLeftPullbackSndIso_hom_fst]
  have hproj : (pullbackRestrictIsoRestrict (pullback.snd f b) (b ⁻¹ᵁ V)).inv ≫
      ((pullbackLeftPullbackSndIso f b (b ⁻¹ᵁ V).ι).hom ≫
        pullback.map f ((b ⁻¹ᵁ V).ι ≫ b) f V.ι (𝟙 X) (b ∣_ V) (𝟙 S) h1 h2 ≫
          pullback.fst f V.ι) =
      (pullback.snd f b ⁻¹ᵁ (b ⁻¹ᵁ V)).ι ≫ pullback.fst f b := by
    rw [hcomp, ← Category.assoc, pullbackRestrictIsoRestrict_inv_fst]
  rw [← hproj]
  have : IsIso (pullback.map f ((b ⁻¹ᵁ V).ι ≫ b) f V.ι (𝟙 X) (b ∣_ V) (𝟙 S) h1 h2) :=
    inferInstance
  infer_instance

/-- The complement of the inverse image of the exceptional divisor is the inverse image of the
complement of the center. -/
lemma exceptionalComplement_blowUp (f : X ⟶ S) (I : S.IdealSheafData) :
    exceptionalComplement f (AlgebraicGeometry.blowUpToBase I)
        (AlgebraicGeometry.exceptionalIdeal I) =
      pullback.snd f (AlgebraicGeometry.blowUpToBase I) ⁻¹ᵁ
        (AlgebraicGeometry.blowUpToBase I ⁻¹ᵁ I.support.compl) :=
  Opens.ext (congrArg (fun s ↦ (pullback.snd f (AlgebraicGeometry.blowUpToBase I)).base ⁻¹' sᶜ)
    (supportSet_exceptionalIdeal I))

/-- Outside the inverse image of the exceptional divisor, the projection of the base change of `X`
to `X` is an open immersion. -/
lemma isOpenImmersion_exceptionalComplement_ι_comp_fst (f : X ⟶ S)
    (I : S.IdealSheafData) [IsIso (AlgebraicGeometry.blowUpToBase I ∣_ I.support.compl)] :
    IsOpenImmersion ((exceptionalComplement f (AlgebraicGeometry.blowUpToBase I)
        (AlgebraicGeometry.exceptionalIdeal I)).ι ≫
      pullback.fst f (AlgebraicGeometry.blowUpToBase I)) := by
  rw [exceptionalComplement_blowUp]
  exact isOpenImmersion_preimage_ι_comp_fst f _ I.support.compl

/-- The inverse image under a composite is the iterated inverse image. -/
private theorem preimage_comp {A B C : Scheme.{u}} (p : A ⟶ B) (q : B ⟶ C) (Z : Set C) :
    (p ≫ q).base ⁻¹' Z = p.base ⁻¹' (q.base ⁻¹' Z) := by
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp]

/-- Let `d` be the composite of `b` and `c`. If the inverse image of the support of `E''` is the
union of `c⁻¹ (Supp E)` and `Supp E'`, then the same holds for the inverse images in the iterated
base change of `X`. -/
lemma iso_preimage_exceptionalPreimage (f : X ⟶ S) (b : S₁ ⟶ S) (c : S₂ ⟶ S₁)
    (d : T ⟶ S) (e : Over.mk (c ≫ b) ≅ Over.mk d) (E : S₁.IdealSheafData)
    (E' : S₂.IdealSheafData) (E'' : T.IdealSheafData)
    (hE : e.hom.left.base ⁻¹' E''.supportSet = c.base ⁻¹' E.supportSet ∪ E'.supportSet) :
    (DCAG.IteratedBaseChange.iso f b c d e).hom.base ⁻¹' exceptionalPreimage f d E'' =
      (pullback.fst (pullback.snd f b) c).base ⁻¹' exceptionalPreimage f b E ∪
        exceptionalPreimage (pullback.snd f b) c E' := by
  rw [show exceptionalPreimage f d E'' = (pullback.snd f d).base ⁻¹' E''.supportSet from rfl,
    ← preimage_comp, DCAG.IteratedBaseChange.iso_hom_snd, preimage_comp, hE, Set.preimage_union,
    show (pullback.snd (pullback.snd f b) c).base ⁻¹' (c.base ⁻¹' E.supportSet) =
      (pullback.snd (pullback.snd f b) c ≫ c).base ⁻¹' E.supportSet from (preimage_comp _ _ _).symm,
    ← pullback.condition (f := pullback.snd f b) (g := c), preimage_comp]
  rfl

/-- In the iterated base change of `X`, the inverse image of the exceptional divisor of the blowup
in `K` is the union of those of the blowups in `I` and `J`. -/
lemma iso_preimage_exceptionalPreimage_blowUp (f : X ⟶ S) (I K : S.IdealSheafData)
    (J : (AlgebraicGeometry.blowUp I).IdealSheafData)
    [IsIso (AlgebraicGeometry.blowUpToBase I ∣_ I.support.compl)]
    (hK : K.supportSet = I.supportSet ∪
      (AlgebraicGeometry.blowUpToBase I).base '' J.supportSet)
    (e : Over.mk (AlgebraicGeometry.blowUpToBase J ≫ AlgebraicGeometry.blowUpToBase I) ≅
      Over.mk (AlgebraicGeometry.blowUpToBase K)) :
    (DCAG.IteratedBaseChange.iso f (AlgebraicGeometry.blowUpToBase I)
          (AlgebraicGeometry.blowUpToBase J) (AlgebraicGeometry.blowUpToBase K) e).hom.base ⁻¹'
        exceptionalPreimage f (AlgebraicGeometry.blowUpToBase K)
          (AlgebraicGeometry.exceptionalIdeal K) =
      (pullback.fst (pullback.snd f (AlgebraicGeometry.blowUpToBase I))
            (AlgebraicGeometry.blowUpToBase J)).base ⁻¹'
          exceptionalPreimage f (AlgebraicGeometry.blowUpToBase I)
            (AlgebraicGeometry.exceptionalIdeal I) ∪
        exceptionalPreimage (pullback.snd f (AlgebraicGeometry.blowUpToBase I))
          (AlgebraicGeometry.blowUpToBase J) (AlgebraicGeometry.exceptionalIdeal J) := by
  refine iso_preimage_exceptionalPreimage f _ _ _ e _ _ _ ?_
  rw [supportSet_exceptionalIdeal, supportSet_exceptionalIdeal, supportSet_exceptionalIdeal,
    ← preimage_comp, show e.hom.left ≫ AlgebraicGeometry.blowUpToBase K =
      AlgebraicGeometry.blowUpToBase J ≫ AlgebraicGeometry.blowUpToBase I from
      by simpa using Over.w e.hom,
    preimage_comp, preimage_supportSet_blowUp I K J hK, supportSet_exceptionalIdeal,
    Set.preimage_union]

end DCAG.StrictTransform

end
