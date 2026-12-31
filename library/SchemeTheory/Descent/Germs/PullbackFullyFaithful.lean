/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Germs/PullbackFullyFaithful.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic
public import SchemeTheory.Descent.PullbackFullyFaithful.DescentIso

/-!
# Pullback of descent data along an fpqc covering is fully faithful

`AlgebraicGeometry.pullbackFunctor_fullyFaithful_of_fpqc`: for an fpqc covering `f : X' ⟶ X` over
`S`, pullback along `f` from descent data for `X ⟶ S` to descent data for `X' ⟶ S` is fully
faithful.

## References

* [Stacks Project, Tag 0241](https://stacks.math.columbia.edu/tag/0241)
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry

open CategoryTheory Limits

private lemma effectiveEpi_of_singleton_mem {X X' : Scheme.{u}} {f : X' ⟶ X}
    (h : Presieve.singleton f ∈ Scheme.fpqcPrecoverage X) : EffectiveEpi f := by
  rw [← Sieve.effectiveEpimorphic_singleton,
    Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
  exact fun Z ↦ (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
    (J := Scheme.fpqcTopology) (yoneda.obj Z)).isSheafFor _
      (Precoverage.generate_mem_toGrothendieck h)

private lemma singleton_mem_of_isPullback {X X' V V' : Scheme.{u}} {f : X' ⟶ X} {p : V ⟶ X}
    {f' : V' ⟶ V} {p' : V' ⟶ X'} (hp : IsPullback f' p' p f)
    (h : Presieve.singleton f ∈ Scheme.fpqcPrecoverage X) :
    Presieve.singleton f' ∈ Scheme.fpqcPrecoverage V := by
  rw [← Presieve.ofArrows_pUnit.{0}] at h ⊢
  exact Precoverage.mem_coverings_of_isPullback (fun _ : PUnit.{1} ↦ f) h p (fun _ ↦ f')
    (fun _ ↦ p') fun _ ↦ hp

namespace DescentData.PullbackFunctor

variable {S X X' : Scheme.{u}} {a : X ⟶ S} {a' : X' ⟶ S} {f : X' ⟶ X} {comm : f ≫ a = a' ≫ 𝟙 S}
  (P : PullbackFunctor a a' (𝟙 S) f comm)

/-- For an fpqc covering `f`, the morphism between the sources of the gluing isomorphisms is an
epimorphism: it is the composite of two base changes of `f`. -/
private lemma epi_sourceMap (hcover : Presieve.singleton f ∈ Scheme.fpqcPrecoverage X)
    (D : DescentData (fun _ : Unit ↦ a)) : Epi (P.sourceMap D) := by
  let u := (P.objIso D).hom.left ≫ pullback.fst (D.obj ()).hom f
  let b := (D.obj ()).hom ≫ a
  have hfa : f ≫ a = a' := by simpa using comm
  have hu : IsPullback u ((P.functor.obj D).obj ()).hom (D.obj ()).hom f :=
    IsPullback.of_iso_pullback ⟨by simp only [u, Category.assoc, pullback.condition,
      P.objIso_hom_left_snd_assoc]⟩ ((Over.forget X').mapIso (P.objIso D)) rfl
      (P.objIso_hom_left_snd D)
  have hub : u ≫ b = ((P.functor.obj D).obj ()).hom ≫ a' := by
    exact (hu.w_assoc a).trans (congrArg (_ ≫ ·) hfa)
  let q₁ : pullback (((P.functor.obj D).obj ()).hom ≫ a') a' ⟶ pullback b a' :=
    pullback.lift (pullback.fst _ _ ≫ u) (pullback.snd _ _)
      (by rw [Category.assoc, hub, pullback.condition])
  let q₂ : pullback b a' ⟶ pullback b a :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ f)
      (by rw [Category.assoc, hfa, pullback.condition])
  have h₁ : IsPullback q₁ (pullback.fst _ _) (pullback.fst b a') u :=
    .of_right
      (by simpa only [q₁, pullback.lift_snd, hub] using (IsPullback.of_hasPullback _ _).flip)
      (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback b a').flip
  have h₂ : IsPullback q₂ (pullback.snd _ _) (pullback.snd b a) f :=
    .of_right (by simpa only [q₂, pullback.lift_fst, hfa] using IsPullback.of_hasPullback b a')
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback b a)
  have := effectiveEpi_of_singleton_mem (singleton_mem_of_isPullback h₁
    (singleton_mem_of_isPullback hu hcover))
  have := effectiveEpi_of_singleton_mem (singleton_mem_of_isPullback h₂ hcover)
  have hq : q₁ ≫ q₂ = P.sourceMap D := by
    apply pullback.hom_ext
    · rw [P.sourceMap_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst]
    · rw [P.sourceMap_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
  exact hq ▸ inferInstance

/-- The action of a pulled-back descent datum on points. -/
private lemma act_objIso_fst (D : DescentData (fun _ : Unit ↦ a)) {T : Scheme.{u}}
    (y : T ⟶ ((P.functor.obj D).obj ()).left) (x : T ⟶ X')
    (h : y ≫ ((P.functor.obj D).obj ()).hom ≫ a' = x ≫ a')
    (h' : (y ≫ (P.objIso D).hom.left ≫ pullback.fst _ _) ≫ (D.obj ()).hom ≫ a = (x ≫ f) ≫ a) :
    (P.functor.obj D).act y x h ≫ (P.objIso D).hom.left ≫ pullback.fst _ _ =
      D.act (y ≫ (P.objIso D).hom.left ≫ pullback.fst _ _) (x ≫ f) h' := by
  rw [act, Category.assoc, P.actOn_objIso_fst, act, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp [P.sourceMap_fst]
  · simp [P.sourceMap_snd]

variable {D E : DescentData (fun _ : Unit ↦ a)} (g : P.functor.obj D ⟶ P.functor.obj E)

/-- The morphism `f^* V ⟶ W` given by a morphism of the pulled-back descent data. -/
private def descentMap : pullback (D.obj ()).hom f ⟶ (E.obj ()).left :=
  (P.objIso D).inv.left ≫ (g.hom ()).left ≫ (P.objIso E).hom.left ≫ pullback.fst _ _

private lemma objIso_hom_left_descentMap :
    (P.objIso D).hom.left ≫ P.descentMap g =
      (g.hom ()).left ≫ (P.objIso E).hom.left ≫ pullback.fst _ _ := by
  rw [descentMap, ← Category.assoc, ← Over.comp_left, Iso.hom_inv_id, Over.id_left,
    Category.id_comp]

private lemma descentMap_hom :
    P.descentMap g ≫ (E.obj ()).hom = pullback.snd _ _ ≫ f := by
  have h : (P.objIso D).inv.left ≫ ((P.functor.obj D).obj ()).hom = pullback.snd _ _ :=
    Over.w (P.objIso D).inv
  simp only [descentMap, Category.assoc, pullback.condition]
  rw [P.objIso_hom_left_snd_assoc, Over.w_assoc, reassoc_of% h]

/-- The morphism `f^* V ⟶ W` has the same value at two points with the same image in `V`: the action
carries one to the other. -/
private lemma comp_descentMap_eq {T : Scheme.{u}} {t₁ t₂ : T ⟶ pullback (D.obj ()).hom f}
    (ht : t₁ ≫ pullback.fst _ _ = t₂ ≫ pullback.fst _ _) :
    t₁ ≫ P.descentMap g = t₂ ≫ P.descentMap g := by
  have hfa : f ≫ a = a' := by simpa using comm
  have hinv : (P.objIso D).inv.left ≫ (P.objIso D).hom.left = 𝟙 _ := by
    rw [← Over.comp_left, Iso.inv_hom_id, Over.id_left]
  have hs : (P.objIso D).inv.left ≫ ((P.functor.obj D).obj ()).hom = pullback.snd _ _ :=
    Over.w (P.objIso D).inv
  have hx (i : T ⟶ pullback (D.obj ()).hom f) :
      (i ≫ pullback.fst _ _) ≫ (D.obj ()).hom = (i ≫ pullback.snd _ _) ≫ f := by
    simp only [Category.assoc, pullback.condition]
  have hx₂ : (t₁ ≫ pullback.fst _ _) ≫ (D.obj ()).hom = (t₂ ≫ pullback.snd _ _) ≫ f := by
    rw [ht, hx]
  have hy : (t₁ ≫ (P.objIso D).inv.left) ≫ ((P.functor.obj D).obj ()).hom ≫ a' =
      (t₂ ≫ pullback.snd _ _) ≫ a' := by
    rw [Category.assoc, reassoc_of% hs, ← hfa, ← Category.assoc, ← Category.assoc, ← hx, hx₂,
      Category.assoc]
  have ht₂ : (P.functor.obj D).act (t₁ ≫ (P.objIso D).inv.left) (t₂ ≫ pullback.snd _ _) hy ≫
      (P.objIso D).hom.left = t₂ := by
    apply pullback.hom_ext
    · have h : (t₁ ≫ (P.objIso D).inv.left) ≫ (P.objIso D).hom.left ≫ pullback.fst _ _ =
          t₁ ≫ pullback.fst _ _ := by rw [Category.assoc, reassoc_of% hinv]
      rw [Category.assoc, P.act_objIso_fst D _ _ _ (by rw [h, ← Category.assoc, hx₂])]
      exact (D.act_congr h hx₂.symm).trans ((D.act_self _).trans ht)
    · rw [Category.assoc, P.objIso_hom_left_snd, act_hom]
  have hg : (t₁ ≫ P.descentMap g) ≫ (E.obj ()).hom = (t₂ ≫ pullback.snd _ _) ≫ f := by
    rw [Category.assoc, descentMap_hom, ← Category.assoc, ← hx, hx₂]
  have h : ((t₁ ≫ (P.objIso D).inv.left) ≫ (g.hom ()).left) ≫ (P.objIso E).hom.left ≫
      pullback.fst _ _ = t₁ ≫ P.descentMap g := by simp only [descentMap, Category.assoc]
  conv_rhs => rw [← ht₂]
  rw [Category.assoc, objIso_hom_left_descentMap, ← Category.assoc, act_naturality,
    P.act_objIso_fst E _ _ _ (by rw [h, ← Category.assoc, hg])]
  exact ((E.act_congr h hg.symm).trans (E.act_self _)).symm

/-- A morphism of the pulled-back descent data along an fpqc covering comes from a morphism of
descent data. -/
private lemma exists_map_eq (hcover : Presieve.singleton f ∈ Scheme.fpqcPrecoverage X) :
    ∃ φ : D ⟶ E, P.functor.map φ = g := by
  let c := pullback.fst (D.obj ()).hom f
  have hc : EffectiveEpi c := effectiveEpi_of_singleton_mem
    (singleton_mem_of_isPullback (IsPullback.of_hasPullback _ _) hcover)
  let ψ := EffectiveEpi.desc c (P.descentMap g) fun _ _ h ↦ P.comp_descentMap_eq g h
  have hψ : c ≫ ψ = P.descentMap g := EffectiveEpi.fac c _ _
  let e : D.obj () ⟶ E.obj () := Over.homMk ψ <| by
    rw [← cancel_epi c, ← Category.assoc, hψ, descentMap_hom, pullback.condition]
  have he : ((P.objIso D).hom.left ≫ c) ≫ ψ =
      (g.hom ()).left ≫ (P.objIso E).hom.left ≫ pullback.fst _ _ := by
    rw [Category.assoc, hψ, objIso_hom_left_descentMap]
  have hact : D.actOn ≫ ψ = actOnMap e ≫ E.actOn := by
    have := P.epi_sourceMap hcover D
    have hs : P.sourceMap D ≫ actOnMap e = actOnMap (g.hom ()) ≫ P.sourceMap E := by
      apply pullback.hom_ext
      · rw [Category.assoc, actOnMap_fst, reassoc_of% P.sourceMap_fst D, Category.assoc,
          P.sourceMap_fst,
          actOnMap_fst_assoc, ← he]
        simp only [Category.assoc, c, e, Over.homMk_left]
      · rw [Category.assoc, actOnMap_snd, P.sourceMap_snd, Category.assoc, P.sourceMap_snd,
          actOnMap_snd_assoc]
    rw [← cancel_epi (P.sourceMap D), ← Category.assoc, ← P.actOn_objIso_fst, reassoc_of% hs,
      ← P.actOn_objIso_fst, ← actOn_comp_left_assoc g, ← he]
    simp only [Category.assoc, c]
  refine ⟨homOfActOn e hact, DescentData.hom_ext fun _ ↦ ?_⟩
  rw [← cancel_mono (P.objIso E).hom, ← P.map]
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simpa [homOfActOn, e, Over.pullback_map_left] using he
  · simp [Over.pullback_map_left, P.objIso_hom_left_snd]

end DescentData.PullbackFunctor

/-- Pullback along an fpqc covering `X' ⟶ X` over `S` is fully faithful on descent data. -/
@[stacks 0241]
theorem pullbackFunctor_fullyFaithful_of_fpqc
    {S X X' : Scheme.{u}} {a : X ⟶ S} {a' : X' ⟶ S} {f : X' ⟶ X}
    {comm : f ≫ a = a' ≫ (𝟙 S)}
    (P : DescentData.PullbackFunctor a a' (𝟙 S) f comm)
    (hcover : Presieve.singleton f ∈ Scheme.fpqcPrecoverage X) :
    Nonempty P.functor.FullyFaithful := by
  have : P.functor.Full := ⟨fun g ↦ P.exists_map_eq g hcover⟩
  have : P.functor.Faithful := ⟨fun {D E g₁ g₂} h ↦ by
    have := effectiveEpi_of_singleton_mem
      (singleton_mem_of_isPullback (IsPullback.of_hasPullback (D.obj ()).hom f) hcover)
    have h' : (Over.pullback f).map (g₁.hom ()) = (Over.pullback f).map (g₂.hom ()) := by
      rw [← cancel_epi (P.objIso D).hom, P.map, P.map, h]
    refine DescentData.hom_ext fun _ ↦ Over.OverMorphism.ext ?_
    rw [← cancel_epi (pullback.fst (D.obj ()).hom f)]
    simpa [Over.pullback_map_left] using
      congrArg (fun k ↦ k.left ≫ pullback.fst (E.obj ()).hom f) h'⟩
  exact ⟨.ofFullyFaithful _⟩

end AlgebraicGeometry
