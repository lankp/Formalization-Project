/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Pushout/AffineGluing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace.HasColimits
public import Preliminaries.MoreOnAlgebra.FibreProduct.Localization
public import Preliminaries.MoreOnAlgebra.FibreProduct.Spectrum

/-!
# The spectrum of a fibre product of rings

Let `B' = B ×_A A'` for homomorphisms `q : B ⟶ A` and `p : A' ⟶ A` with `p` surjective. Then
`Spec B'` is the pushout of `Spec B ← Spec A → Spec A'`, as a topological space and as a sheafed
space. For schemes see `SchemeTheory.MoreOnMorphisms.Pushout.SchemePushout`.

## Main definitions

* `DCAG.Pushout.colimitSectionsCone`: the sections of a colimit of presheafed spaces on an open set,
  as a cone over the sections of its terms

## Main results

* `DCAG.Pushout.isPushout_specTopMap_of_isPullback`: the pushout of topological spaces
* `DCAG.Pushout.isPullback_sections_of_isLocalizationAway`: the localization of the cartesian square
  of rings at an element of `B'` is cartesian
* `DCAG.Pushout.isIso_app_basicOpen_of_isPullback`: the comparison of the pushout with `Spec B'` is
  an isomorphism on the sections over a basic open set
* `DCAG.Pushout.isPushout_specSheafedSpaceMap_of_isPullback`: the pushout of sheafed spaces

## Implementation notes

The Stacks Project compares the structure sheaves as quasi-coherent modules, by their global
sections. Here they are compared on the basic open sets, where all rings are localizations.

## References

* [Stacks Project, Tag 0B7J](https://stacks.math.columbia.edu/tag/0B7J)
* [Stacks Project, Tag 01Z8](https://stacks.math.columbia.edu/tag/01Z8)
* [Stacks Project, Tag 0ET0](https://stacks.math.columbia.edu/tag/0ET0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace DCAG.Pushout

/-- Let `B' = B ×_A A'` with `A' ⟶ A` surjective. Then `Spec B'` is the pushout of
`Spec B ← Spec A → Spec A'` as a topological space. -/
theorem isPushout_specTopMap_of_isPullback {A A' B B' : CommRingCat.{u}}
    (p : A' ⟶ A) (q : B ⟶ A) (p' : B' ⟶ B) (q' : B' ⟶ A')
    (h : IsPullback p' q' q p) (hp : Function.Surjective p) :
    IsPushout (Spec.topMap q) (Spec.topMap p) (Spec.topMap p') (Spec.topMap q') := by
  let s : RingFibreProduct.Situation q.hom p.hom (RingHom.ker p.hom) := ⟨hp, rfl⟩
  let h₀ := IsPullback.of_isLimit (CommRingCat.pullbackConeIsLimit q p)
  let e := h.isoIsPullback B A' h₀
  apply (RingFibreProduct.primeSpectrum_isPushout s).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (Spec.toTop.mapIso e.op)
  · exact Category.comp_id _ |>.trans (Category.id_comp _).symm
  · exact Category.comp_id _ |>.trans (Category.id_comp _).symm
  · change Spec.topMap (CommRingCat.pullbackCone q p).fst ≫
      Spec.topMap e.hom = _
    simp only [Iso.refl_hom]
    rw [← Spec.topMap_comp]
    congr 1
    exact h.isoIsPullback_hom_fst B A' h₀
  · change Spec.topMap (CommRingCat.pullbackCone q p).snd ≫
      Spec.topMap e.hom = _
    simp only [Iso.refl_hom]
    rw [← Spec.topMap_comp]
    congr 1
    exact h.isoIsPullback_hom_snd B A' h₀

/-- Let `B' = B ×_A A'` and `r` an element of `B'`. The localizations of the four rings at `r` and
its images form a cartesian square. They are given by their universal properties. -/
theorem isPullback_sections_of_isLocalizationAway
    {A A' B B' : CommRingCat.{u}} (p : A' ⟶ A) (q : B ⟶ A)
    (p' : B' ⟶ B) (q' : B' ⟶ A') (h : IsPullback p' q' q p) (r : B')
    {L LA LB LP : CommRingCat.{u}}
    [Algebra B' L] [Algebra A LA] [Algebra B LB] [Algebra A' LP]
    [IsLocalization.Away r L] [IsLocalization.Away (q (p' r)) LA]
    [IsLocalization.Away (p' r) LB] [IsLocalization.Away (q' r) LP]
    (a : L ⟶ LB) (b : L ⟶ LP) (c : LB ⟶ LA) (d : LP ⟶ LA)
    (ha : a.hom.comp (algebraMap B' L) = (algebraMap B LB).comp p'.hom)
    (hb : b.hom.comp (algebraMap B' L) = (algebraMap A' LP).comp q'.hom)
    (hc : c.hom.comp (algebraMap B LB) = (algebraMap A LA).comp q.hom)
    (hd : d.hom.comp (algebraMap A' LP) = (algebraMap A LA).comp p.hom) :
    IsPullback a b c d := by
  have hr : q (p' r) = p (q' r) := ConcreteCategory.congr_hom h.w r
  have H := RingFibreProduct.isPullback_localization_away q.hom p.hom p'.hom q'.hom h
    r (p' r) (q' r) rfl rfl hr
  apply H.of_iso
    (IsLocalization.algEquiv (.powers r) (Localization.Away r) L).toRingEquiv.toCommRingCatIso
    (IsLocalization.algEquiv (.powers (p' r))
      (Localization.Away (p' r)) LB).toRingEquiv.toCommRingCatIso
    (IsLocalization.algEquiv (.powers (q' r))
      (Localization.Away (q' r)) LP).toRingEquiv.toCommRingCatIso
    (IsLocalization.algEquiv (.powers (q (p' r)))
      (Localization.Away (q (p' r))) LA).toRingEquiv.toCommRingCatIso
  · apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (.powers r)
    ext x
    simpa [Localization.awayLift, IsLocalization.Away.lift_eq] using (DFunLike.congr_fun ha x).symm
  · apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (.powers r)
    ext x
    simpa [Localization.awayLift, IsLocalization.Away.lift_eq] using (DFunLike.congr_fun hb x).symm
  · apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (.powers (p' r))
    ext x
    simpa [Localization.awayMap, IsLocalization.Away.map] using (DFunLike.congr_fun hc x).symm
  · apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (.powers (q' r))
    ext x
    simpa [Localization.awayLift, IsLocalization.Away.lift_eq] using (DFunLike.congr_fun hd x).symm

/-- A cone over a diagram of the shape of a cospan is limiting if its two legs form a cartesian
square. -/
noncomputable def isLimitOfIsPullbackSpanOp
    {C : Type*} [Category C] {D : WalkingSpanᵒᵖ ⥤ C} (c : Cone D)
    (h : IsPullback (c.π.app (op WalkingSpan.left)) (c.π.app (op WalkingSpan.right))
      (D.map WalkingSpan.Hom.fst.op) (D.map WalkingSpan.Hom.snd.op)) : IsLimit c where
  lift s := h.lift (s.π.app (op WalkingSpan.left)) (s.π.app (op WalkingSpan.right))
    ((s.w WalkingSpan.Hom.fst.op).trans (s.w WalkingSpan.Hom.snd.op).symm)
  fac s j := by
    rcases j with ⟨_ | (_ | _)⟩
    · rw [← c.w WalkingSpan.Hom.fst.op, ← Category.assoc, IsPullback.lift_fst]
      exact s.w WalkingSpan.Hom.fst.op
    · exact h.lift_fst _ _ _
    · exact h.lift_snd _ _ _
  uniq s m hm := h.hom_ext ((hm _).trans (h.lift_fst _ _ _).symm)
    ((hm _).trans (h.lift_snd _ _ _).symm)

/-- The sections of a colimit of presheafed spaces on an open set `U`, as a cone over the sections
of the terms on the preimages of `U`. -/
noncomputable def colimitSectionsCone
    {J : Type*} [Category J]
    [HasColimitsOfShape J TopCat.{u}] [HasLimitsOfShape Jᵒᵖ CommRingCat.{u}]
    (F : J ⥤ PresheafedSpace CommRingCat.{u})
    [HasColimit F] (U : Opens (colimit F).carrier) :
    Cone (PresheafedSpace.componentwiseDiagram F U) :=
  (limit.cone _).extend (PresheafedSpace.colimitPresheafObjIsoComponentwiseLimit F U).hom

/-- The legs of `colimitSectionsCone` are those of the limit of the sections of the terms. -/
lemma colimitSectionsCone_π
    {J : Type*} [Category J]
    [HasColimitsOfShape J TopCat.{u}] [HasLimitsOfShape Jᵒᵖ CommRingCat.{u}]
    (F : J ⥤ PresheafedSpace CommRingCat.{u})
    [HasColimit F] (U : Opens (colimit F).carrier) (j : J) :
    (colimitSectionsCone F U).π.app (op j) =
      (PresheafedSpace.colimitPresheafObjIsoComponentwiseLimit F U).hom ≫
        limit.π (PresheafedSpace.componentwiseDiagram F U) (op j) :=
  rfl

/-- The sections of a colimit of presheafed spaces are the limit of the sections of its terms. -/
noncomputable def colimitSectionsConeIsLimit
    {J : Type*} [Category J]
    [HasColimitsOfShape J TopCat.{u}] [HasLimitsOfShape Jᵒᵖ CommRingCat.{u}]
    (F : J ⥤ PresheafedSpace CommRingCat.{u})
    [HasColimit F] (U : Opens (colimit F).carrier) :
    IsLimit (colimitSectionsCone F U) := by
  apply (limit.isLimit _).ofIsoLimit
  exact Cone.ext (PresheafedSpace.colimitPresheafObjIsoComponentwiseLimit F U).symm
    (fun j ↦ by simp [colimitSectionsCone])

/-- The sections of the structure sheaf of `Spec R` on `D(f)` are the localization of `R` at `f`. -/
private theorem isLocalizationAway_of_eq_basicOpen {R : CommRingCat.{u}} (f : R)
    {W : Opens (PrimeSpectrum R)} (hW : W = PrimeSpectrum.basicOpen f) :
    letI := StructureSheaf.openAlgebra R (op W)
    IsLocalization.Away f ((Spec.structureSheaf R).obj.obj (op W)) := by
  subst hW
  exact StructureSheaf.IsLocalization.to_basicOpen R f

/-- The map from a ring to the sections of its structure sheaf on an open set. It is an
abbreviation, since it is a structure map of Mathlib. -/
private noncomputable abbrev toOpen (R : CommRingCat.{u}) (U : Opens (PrimeSpectrum R)) :
    R ⟶ (Spec.structureSheaf R).obj.obj (op U) :=
  CommRingCat.ofHom (@algebraMap _ _ _ _ (StructureSheaf.openAlgebra R (op U)))

/-- Let `B' = B ×_A A'` and `r` an element of `B'`. The sections of the four structure sheaves on
the basic open sets of `r` and its images form a cartesian square, for all maps between them that
are compatible with the maps of rings. -/
private theorem isPullback_sections_of_eq_basicOpen {A A' B B' : CommRingCat.{u}} {p : A' ⟶ A}
    {q : B ⟶ A} {p' : B' ⟶ B} {q' : B' ⟶ A'} (h : IsPullback p' q' q p) {r : B'}
    {W : Opens (PrimeSpectrum B')} {W₁ : Opens (PrimeSpectrum B)} {W₂ : Opens (PrimeSpectrum A')}
    {W₀ : Opens (PrimeSpectrum A)} (hW : W = PrimeSpectrum.basicOpen r)
    (h₁ : W₁ = PrimeSpectrum.basicOpen (p' r)) (h₂ : W₂ = PrimeSpectrum.basicOpen (q' r))
    (h₀ : W₀ = PrimeSpectrum.basicOpen (q (p' r)))
    {a : (Spec.structureSheaf B').obj.obj (op W) ⟶ (Spec.structureSheaf B).obj.obj (op W₁)}
    {b : (Spec.structureSheaf B').obj.obj (op W) ⟶ (Spec.structureSheaf A').obj.obj (op W₂)}
    {c : (Spec.structureSheaf B).obj.obj (op W₁) ⟶ (Spec.structureSheaf A).obj.obj (op W₀)}
    {d : (Spec.structureSheaf A').obj.obj (op W₂) ⟶ (Spec.structureSheaf A).obj.obj (op W₀)}
    (ha : toOpen B' W ≫ a = p' ≫ toOpen B W₁)
    (hb : toOpen B' W ≫ b = q' ≫ toOpen A' W₂)
    (hc : toOpen B W₁ ≫ c = q ≫ toOpen A W₀)
    (hd : toOpen A' W₂ ≫ d = p ≫ toOpen A W₀) :
    IsPullback a b c d := by
  let : Algebra B' ((Spec.structureSheaf B').obj.obj (op W)) := StructureSheaf.openAlgebra B' _
  let : Algebra B ((Spec.structureSheaf B).obj.obj (op W₁)) := StructureSheaf.openAlgebra B _
  let : Algebra A' ((Spec.structureSheaf A').obj.obj (op W₂)) := StructureSheaf.openAlgebra A' _
  let : Algebra A ((Spec.structureSheaf A).obj.obj (op W₀)) := StructureSheaf.openAlgebra A _
  have := isLocalizationAway_of_eq_basicOpen _ hW
  have := isLocalizationAway_of_eq_basicOpen _ h₁
  have := isLocalizationAway_of_eq_basicOpen _ h₂
  have := isLocalizationAway_of_eq_basicOpen _ h₀
  exact isPullback_sections_of_isLocalizationAway p q p' q' h r a b c d
    (congrArg CommRingCat.Hom.hom ha) (congrArg CommRingCat.Hom.hom hb)
    (congrArg CommRingCat.Hom.hom hc) (congrArg CommRingCat.Hom.hom hd)

/-- The legs of the cone of sections, composed with the map on sections of a morphism `k` from the
colimit. -/
private theorem colimitSectionsCone_extend_π {J : Type*} [Category J]
    [HasColimitsOfShape J TopCat.{u}] [HasLimitsOfShape Jᵒᵖ CommRingCat.{u}]
    (F : J ⥤ PresheafedSpace CommRingCat.{u}) [HasColimit F] {X : PresheafedSpace CommRingCat.{u}}
    (k : colimit F ⟶ X) (U : Opens X) (j : J) :
    ((colimitSectionsCone F ((Opens.map k.base).obj U)).extend (k.c.app (op U))).π.app (op j) =
      (colimit.ι F j ≫ k).c.app (op U) :=
  congrArg (k.c.app (op U) ≫ ·) ((colimitSectionsCone_π F _ j).trans
    (PresheafedSpace.colimitPresheafObjIsoComponentwiseLimit_hom_π F _ j))

/-- Let `k` be a morphism from the pushout of `Spec B ← Spec A → Spec A'` to `Spec B'` that extends
the two morphisms. The preimage of `D(r)` in each term is the basic open set of the image of `r`. -/
private theorem preimage_basicOpen_colimitι_comp {A A' B B' : CommRingCat.{u}} (p : A' ⟶ A)
    (q : B ⟶ A) (p' : B' ⟶ B) (q' : B' ⟶ A')
    (k : colimit ((span (Spec.sheafedSpaceMap q) (Spec.sheafedSpaceMap p) ⋙
      SheafedSpace.forgetToPresheafedSpace)) ⟶
      (Spec.sheafedSpaceObj B').toPresheafedSpace)
    (hk₁ : colimit.ι _ WalkingSpan.left ≫ k = (Spec.sheafedSpaceMap p').hom)
    (hk₂ : colimit.ι _ WalkingSpan.right ≫ k = (Spec.sheafedSpaceMap q').hom) (r : B') :
    (Opens.map (colimit.ι _ WalkingSpan.left ≫ k).base).obj (PrimeSpectrum.basicOpen r) =
        PrimeSpectrum.basicOpen (p' r) ∧
      (Opens.map (colimit.ι _ WalkingSpan.right ≫ k).base).obj (PrimeSpectrum.basicOpen r) =
        PrimeSpectrum.basicOpen (q' r) ∧
      (Opens.map (colimit.ι _ WalkingSpan.zero ≫ k).base).obj (PrimeSpectrum.basicOpen r) =
        PrimeSpectrum.basicOpen (q (p' r)) := by
  have hl : (Opens.map (colimit.ι _ WalkingSpan.left ≫ k).base).obj (PrimeSpectrum.basicOpen r) =
      PrimeSpectrum.basicOpen (p' r) := by
    rw [hk₁]
    exact PrimeSpectrum.comap_basicOpen p'.hom r
  refine ⟨hl, ?_, ?_⟩
  · rw [hk₂]
    exact PrimeSpectrum.comap_basicOpen q'.hom r
  · rw [← colimit.w (span (Spec.sheafedSpaceMap q) (Spec.sheafedSpaceMap p) ⋙
      SheafedSpace.forgetToPresheafedSpace) WalkingSpan.Hom.fst, Category.assoc]
    change (Opens.map (Spec.sheafedSpaceMap q).hom.base).obj
      ((Opens.map (colimit.ι _ WalkingSpan.left ≫ k).base).obj (PrimeSpectrum.basicOpen r)) = _
    rw [hl]
    exact PrimeSpectrum.comap_basicOpen q.hom (p' r)

/-- Let `k` be a morphism from the pushout of `Spec B ← Spec A → Spec A'` to `Spec B'` that extends
the two morphisms. The sections on `D(r)` and its preimages form a cartesian square. -/
private theorem isPullback_colimitSectionsCone_extend_basicOpen
    {A A' B B' : CommRingCat.{u}} (p : A' ⟶ A) (q : B ⟶ A)
    (p' : B' ⟶ B) (q' : B' ⟶ A') (h : IsPullback p' q' q p)
    (k : colimit ((span (Spec.sheafedSpaceMap q) (Spec.sheafedSpaceMap p) ⋙
      SheafedSpace.forgetToPresheafedSpace)) ⟶
      (Spec.sheafedSpaceObj B').toPresheafedSpace)
    (hk₁ : colimit.ι _ WalkingSpan.left ≫ k = (Spec.sheafedSpaceMap p').hom)
    (hk₂ : colimit.ι _ WalkingSpan.right ≫ k = (Spec.sheafedSpaceMap q').hom) (r : B') :
    IsPullback
      (((colimitSectionsCone _ ((Opens.map k.base).obj (PrimeSpectrum.basicOpen r))).extend
        (k.c.app (op (PrimeSpectrum.basicOpen r)))).π.app (op WalkingSpan.left))
      (((colimitSectionsCone _ ((Opens.map k.base).obj (PrimeSpectrum.basicOpen r))).extend
        (k.c.app (op (PrimeSpectrum.basicOpen r)))).π.app (op WalkingSpan.right))
      ((PresheafedSpace.componentwiseDiagram _
        ((Opens.map k.base).obj (PrimeSpectrum.basicOpen r))).map WalkingSpan.Hom.fst.op)
      ((PresheafedSpace.componentwiseDiagram _
        ((Opens.map k.base).obj (PrimeSpectrum.basicOpen r))).map WalkingSpan.Hom.snd.op) := by
  let F := span (Spec.sheafedSpaceMap q) (Spec.sheafedSpaceMap p) ⋙
    SheafedSpace.forgetToPresheafedSpace
  obtain ⟨hl, hr, hz⟩ := preimage_basicOpen_colimitι_comp p q p' q' k hk₁ hk₂ r
  refine isPullback_sections_of_eq_basicOpen h rfl hl hr hz ?_ ?_ ?_ ?_
  · refine (congrArg (_ ≫ ·) ((colimitSectionsCone_extend_π F k _ WalkingSpan.left).trans
      (PresheafedSpace.congr_app hk₁ _))).trans ?_
    exact StructureSheaf.toOpen_comp_comap_assoc p'.hom _ _
  · refine (congrArg (_ ≫ ·) ((colimitSectionsCone_extend_π F k _ WalkingSpan.right).trans
      (PresheafedSpace.congr_app hk₂ _))).trans ?_
    exact StructureSheaf.toOpen_comp_comap_assoc q'.hom _ _
  · exact StructureSheaf.toOpen_comp_comap_assoc q.hom _ _
  · exact StructureSheaf.toOpen_comp_comap_assoc p.hom _ _

/-- Let `k` be a morphism from the pushout of `Spec B ← Spec A → Spec A'` to `Spec B'` that extends
the two morphisms. Then `k` is an isomorphism on the sections over `D(r)`. -/
lemma isIso_app_basicOpen_of_isPullback
    {A A' B B' : CommRingCat.{u}} (p : A' ⟶ A) (q : B ⟶ A)
    (p' : B' ⟶ B) (q' : B' ⟶ A') (h : IsPullback p' q' q p)
    (k : colimit ((span (Spec.sheafedSpaceMap q) (Spec.sheafedSpaceMap p) ⋙
      SheafedSpace.forgetToPresheafedSpace)) ⟶
      (Spec.sheafedSpaceObj B').toPresheafedSpace)
    (hk₁ : colimit.ι _ WalkingSpan.left ≫ k = (Spec.sheafedSpaceMap p').hom)
    (hk₂ : colimit.ι _ WalkingSpan.right ≫ k = (Spec.sheafedSpaceMap q').hom)
    (r : B') : IsIso (k.c.app (op (PrimeSpectrum.basicOpen r))) := by
  let F := span (Spec.sheafedSpaceMap q) (Spec.sheafedSpaceMap p) ⋙
    SheafedSpace.forgetToPresheafedSpace
  let U := PrimeSpectrum.basicOpen r
  let V := (Opens.map k.base).obj U
  let c := colimitSectionsCone F V
  let c' := c.extend (k.c.app (op U))
  let m : c' ⟶ c := { hom := k.c.app (op U), w := fun _ ↦ rfl }
  have : IsIso m := (isLimitOfIsPullbackSpanOp c'
    (isPullback_colimitSectionsCone_extend_basicOpen p q p' q' h k hk₁ hk₂ r)).hom_isIso
    (colimitSectionsConeIsLimit F V) m
  exact (Cone.forget (PresheafedSpace.componentwiseDiagram F V)).map_isIso m

/-- The morphism from the pushout of `Spec B ← Spec A → Spec A'` in sheafed spaces to `Spec B'` is a
homeomorphism. -/
private theorem isIso_base_colimitDesc_of_isPullback {A A' B B' : CommRingCat.{u}}
    (p : A' ⟶ A) (q : B ⟶ A) (p' : B' ⟶ B) (q' : B' ⟶ A')
    (h : IsPullback p' q' q p) (hp : Function.Surjective p)
    (w : Spec.sheafedSpaceMap q ≫ Spec.sheafedSpaceMap p' =
      Spec.sheafedSpaceMap p ≫ Spec.sheafedSpaceMap q') :
    IsIso (colimit.desc (span (Spec.sheafedSpaceMap q) (Spec.sheafedSpaceMap p))
      (PushoutCocone.mk _ _ w)).hom.base := by
  let F := span (Spec.sheafedSpaceMap q) (Spec.sheafedSpaceMap p)
  let s := PushoutCocone.mk _ _ w
  have ht : IsColimit ((SheafedSpace.forget CommRingCat).mapCocone s) :=
    (isColimitMapCoconePushoutCoconeEquiv _ _).symm
      (isPushout_specTopMap_of_isPullback p q p' q' h hp).isColimit
  let m := (Cocone.functoriality F (SheafedSpace.forget CommRingCat)).map
    ((colimit.isColimit F).descCoconeMorphism s)
  have : IsIso m := (isColimitOfPreserves (SheafedSpace.forget CommRingCat)
    (colimit.isColimit F)).hom_isIso ht m
  exact (Cocone.forget _).map_isIso m

/-- The morphism from the pushout of `Spec B ← Spec A → Spec A'` in sheafed spaces to `Spec B'` is
an isomorphism on the sections over a basic open set. -/
private theorem isIso_app_colimitDesc_of_isPullback {A A' B B' : CommRingCat.{u}}
    (p : A' ⟶ A) (q : B ⟶ A) (p' : B' ⟶ B) (q' : B' ⟶ A') (h : IsPullback p' q' q p)
    (w : Spec.sheafedSpaceMap q ≫ Spec.sheafedSpaceMap p' =
      Spec.sheafedSpaceMap p ≫ Spec.sheafedSpaceMap q') (r : B') :
    IsIso ((colimit.desc (span (Spec.sheafedSpaceMap q) (Spec.sheafedSpaceMap p))
      (PushoutCocone.mk _ _ w)).hom.c.app (op (PrimeSpectrum.basicOpen r))) := by
  let F := span (Spec.sheafedSpaceMap q) (Spec.sheafedSpaceMap p)
  let k := colimit.desc F (PushoutCocone.mk _ _ w)
  let e := preservesColimitIso SheafedSpace.forgetToPresheafedSpace F
  have hk (j : WalkingSpan) (f : _ ⟶ _) (hf : colimit.ι F j ≫ k = f) :
      colimit.ι (F ⋙ SheafedSpace.forgetToPresheafedSpace) j ≫
        (e.inv ≫ SheafedSpace.forgetToPresheafedSpace.map k) =
        SheafedSpace.forgetToPresheafedSpace.map f := by
    rw [← Category.assoc, ι_preservesColimitIso_inv, ← Functor.map_comp, hf]
  have hc := isIso_app_basicOpen_of_isPullback p q p' q' h _
    (hk .left _ (colimit.ι_desc _ _)) (hk .right _ (colimit.ι_desc _ _)) r
  change IsIso (k.hom.c.app (op (PrimeSpectrum.basicOpen r)) ≫
    e.inv.c.app (op ((Opens.map k.hom.base).obj (PrimeSpectrum.basicOpen r)))) at hc
  have : IsIso e.inv.c := PresheafedSpace.c_isIso_of_iso e.inv
  have he : IsIso (e.inv.c.app (op ((Opens.map k.hom.base).obj (PrimeSpectrum.basicOpen r)))) :=
    NatIso.isIso_app_of_isIso (α := e.inv.c) _
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ he hc

/-- Let `B' = B ×_A A'` with `A' ⟶ A` surjective. Then `Spec B'` is the pushout of
`Spec B ← Spec A → Spec A'` as a sheafed space. -/
theorem isPushout_specSheafedSpaceMap_of_isPullback
    {A A' B B' : CommRingCat.{u}} (p : A' ⟶ A) (q : B ⟶ A)
    (p' : B' ⟶ B) (q' : B' ⟶ A') (h : IsPullback p' q' q p)
    (hp : Function.Surjective p) :
    IsPushout (Spec.sheafedSpaceMap q) (Spec.sheafedSpaceMap p)
      (Spec.sheafedSpaceMap p') (Spec.sheafedSpaceMap q') := by
  let F := span (Spec.sheafedSpaceMap q) (Spec.sheafedSpaceMap p)
  have w : Spec.sheafedSpaceMap q ≫ Spec.sheafedSpaceMap p' =
      Spec.sheafedSpaceMap p ≫ Spec.sheafedSpaceMap q' := by
    rw [← Spec.sheafedSpaceMap_comp, ← Spec.sheafedSpaceMap_comp, h.w]
  let s := PushoutCocone.mk _ _ w
  let k := colimit.desc F s
  have : IsIso k.hom.base := isIso_base_colimitDesc_of_isPullback p q p' q' h hp w
  let φ : (Spec.sheafedSpaceObj B').sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat k.hom.base).obj (colimit F).sheaf := ⟨k.hom.c⟩
  have : IsIso φ := TopCat.Sheaf.isIso_iff_isIso_basis PrimeSpectrum.isBasis_basic_opens
    (isIso_app_colimitDesc_of_isPullback p q p' q' h w)
  have : IsIso k.hom.c := (TopCat.Sheaf.forget CommRingCat _).map_isIso φ
  have : IsIso (SheafedSpace.forgetToPresheafedSpace.map k) :=
    PresheafedSpace.isIso_of_components k.hom
  have : IsIso ((colimit.isColimit F).desc s) :=
    isIso_of_reflects_iso k SheafedSpace.forgetToPresheafedSpace
  exact .of_isColimit ((colimit.isColimit F).ofPointIso (t := s))

end DCAG.Pushout
