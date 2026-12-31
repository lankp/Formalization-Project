/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/OneStep/BaseChangeAt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnFlatness.Devissage.Complete.Transport
public import SchemeTheory.MoreOnFlatness.Devissage.OneStep.BaseChange
public import SchemeTheory.MoreOnFlatness.FiniteOverSmoothFactorization
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap

/-!
# Base change of a one-step dévissage at a point

Let $(S', s') → (S, s)$ be a morphism of pointed schemes with $S'$ affine that induces an
isomorphism $κ(s) ≅ κ(s')$. The base change of a one-step dévissage at a point $x$ over $s$ is a
one-step dévissage at the point of $X ×_S S'$ over $x$ and $s'$.

## Main results

* `AlgebraicGeometry.OneStepDevissageAt.exists_of_isPullback`: for a cartesian square and a one-step
  dévissage that is the base change of the given one
* `AlgebraicGeometry.OneStepDevissageAt.exists_baseChange`: for the fibre product

## References

* [Stacks Project, Tag 05H8](https://stacks.math.columbia.edu/tag/05H8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

section CartesianSquare

variable {P X Y S : Scheme.{u}} {i : P ⟶ X} {j : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}

/-- A point of a cartesian square is determined by its two images if one of the morphisms induces an
isomorphism of residue fields. -/
lemma eq_of_isPullback_of_isIso_residueFieldMap (H : IsPullback i j f g) {p q : P}
    (hi : i p = i q) (hj : j p = j q) (hg : IsIso (g.residueFieldMap (j q))) : p = q := by
  have h₁ (r : P) : pullback.fst f g (H.isoPullback.hom r) = i r := by
    rw [← Scheme.Hom.comp_apply, H.isoPullback_hom_fst]
  have h₂ (r : P) : pullback.snd f g (H.isoPullback.hom r) = j r := by
    rw [← Scheme.Hom.comp_apply, H.isoPullback_hom_snd]
  exact H.isoPullback.hom.homeomorph.injective <|
    pullback_point_ext_of_isIso_residueFieldMap f g _ _ ((h₁ p).trans (hi.trans (h₁ q).symm))
      ((h₂ p).trans (hj.trans (h₂ q).symm))
      (show IsIso (g.residueFieldMap (pullback.snd f g (H.isoPullback.hom q))) from (h₂ q).symm ▸
        hg)

/-- The maps of residue fields of a commutative square commute, also for points and base points that
are only equal to the images. -/
lemma residueFieldMap_comp_eq_of_comm (w : i ≫ f = j ≫ g) {s : S} {t : Y} {x : X} {p : P}
    (ht : g t = s) (hx : f x = s) (hj : j p = t) (hi : i p = x) :
    ((S.residueFieldCongr ht).inv ≫ g.residueFieldMap t) ≫
        (Y.residueFieldCongr hj).inv ≫ j.residueFieldMap p =
      ((S.residueFieldCongr hx).inv ≫ f.residueFieldMap x) ≫
        (X.residueFieldCongr hi).inv ≫ i.residueFieldMap p := by
  subst ht hj hi
  have hsq := Scheme.Hom.residueFieldMap_congr w p
  simp only [Scheme.residueFieldMap_comp] at hsq
  simp only [Scheme.residueFieldCongr_refl, Iso.refl_inv, Category.id_comp, Category.assoc, hsq,
    Scheme.residueFieldCongr_inv]
  exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _)
    (Scheme.residueFieldCongr_trans_hom S hx.symm _).symm).trans (Category.assoc _ _ _))

/-- In a commutative square whose upper and lower morphisms induce isomorphisms of residue fields,
the residue field extension of the left morphism is purely transcendental if that of the right
morphism is. -/
lemma purelyTranscendental_residueField_of_comm (w : i ≫ f = j ≫ g)
    {s : S} {t : Y} {x : X} {p : P} (ht : g t = s) (hx : f x = s) (hj : j p = t)
    (hi : i p = x) (hg : IsIso (g.residueFieldMap t)) (hp : IsIso (i.residueFieldMap p))
    (hPT : letI : Algebra (S.residueField s) (X.residueField x) :=
        ((S.residueFieldCongr hx).inv ≫ f.residueFieldMap x).hom.toAlgebra
      PurelyTranscendental (S.residueField s) (X.residueField x)) :
    letI : Algebra (Y.residueField t) (P.residueField p) :=
      ((Y.residueFieldCongr hj).inv ≫ j.residueFieldMap p).hom.toAlgebra
    PurelyTranscendental (Y.residueField t) (P.residueField p) := by
  let α := (S.residueFieldCongr ht).inv ≫ g.residueFieldMap t
  let β := (X.residueFieldCongr hi).inv ≫ i.residueFieldMap p
  let : Algebra (S.residueField s) (X.residueField x) :=
    ((S.residueFieldCongr hx).inv ≫ f.residueFieldMap x).hom.toAlgebra
  let : Algebra (Y.residueField t) (P.residueField p) :=
    ((Y.residueFieldCongr hj).inv ≫ j.residueFieldMap p).hom.toAlgebra
  refine DCAG.Flatness.purelyTranscendental_of_ringEquiv
    (asIso α).symm.commRingCatIsoToRingEquiv (asIso β).commRingCatIsoToRingEquiv (fun a ↦ ?_) hPT
  have hα : α.hom ((inv α).hom a) = a := congr($(IsIso.inv_hom_id α).hom a)
  have h := congr($(residueFieldMap_comp_eq_of_comm w ht hx hj hi).hom ((inv α).hom a))
  exact (congrArg _ hα.symm).trans h

/-- The morphism between the fibres of a cartesian square is an isomorphism if the lower morphism
induces an isomorphism of residue fields. -/
private lemma isIso_fiberMapOfIsPullback (H : IsPullback i j f g) (t : Y)
    [IsIso (g.residueFieldMap t)] : IsIso (fiberMapOfIsPullback H t) :=
  MorphismProperty.of_isPullback (P := .isomorphisms Scheme)
    (isPullback_fiberToSpecResidueField_of_isPullback H t).flip (.infer_property _)

/-- Let `T` be a subset of a space and let `b` be a point of `T` at which `T` has its full
dimension. The same holds for the inverse image of `T` under a homeomorphism. -/
private lemma exists_topologicalKrullDimAt_eq_of_homeomorph {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ B) {R : Set A} {T : Set B} (hR : R = e ⁻¹' T) {a : A} {b : B}
    (hab : e a = b) (hb : b ∈ T) (hdim : topologicalKrullDimAt T ⟨b, hb⟩ = topologicalKrullDim T) :
    ∃ ha : a ∈ R, topologicalKrullDimAt R ⟨a, ha⟩ = topologicalKrullDim R := by
  subst hR hab
  let φ : ↥(e ⁻¹' T) ≃ₜ T := e.subtype fun _ ↦ Iff.rfl
  exact ⟨hb, (topologicalKrullDimAt_eq_of_homeomorph φ ⟨a, hb⟩).trans
    (hdim.trans (IsHomeomorph.topologicalKrullDim_eq _ φ.isHomeomorph).symm)⟩

/-- In a cartesian square whose lower morphism induces an isomorphism of residue fields at the image
of `p`, the support of the inverse image of `F` on the fibre through `p` has its full dimension at
`p` if that of `F` has on the fibre through the image of `p`. -/
private lemma exists_fiber_dimension_of_isPullback (H : IsPullback i j f g) {F : X.Modules}
    [F.IsFiniteType] {F' : P.Modules} [F'.IsFiniteType]
    (eF : (Scheme.Modules.pullback i).obj F ≅ F')
    {p : P} {x : X} (hx : i p = x) (hg : IsIso (g.residueFieldMap (j p)))
    (hmem : f.asFiber x ∈ SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F))
    (hdim : topologicalKrullDimAt
        (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F))
        ⟨f.asFiber x, hmem⟩ =
      topologicalKrullDim
        (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F))) :
    ∃ hmem' : j.asFiber p ∈
        SheafOfModules.supp ((Scheme.Modules.pullback (j.fiberι (j p))).obj F'),
      topologicalKrullDimAt
          (SheafOfModules.supp ((Scheme.Modules.pullback (j.fiberι (j p))).obj F')) ⟨_, hmem'⟩ =
        topologicalKrullDim
          (SheafOfModules.supp ((Scheme.Modules.pullback (j.fiberι (j p))).obj F')) := by
  subst hx
  have := isIso_fiberMapOfIsPullback H (j p)
  let e : j.fiber (j p) ≅ f.fiber (f (i p)) :=
    asIso (fiberMapOfIsPullback H (j p)) ≪≫
      fiberIsoOfEq f (Scheme.apply_eq_of_comp_eq H.w p).symm
  have he : e.hom ≫ f.fiberι (f (i p)) = j.fiberι (j p) ≫ i := by
    simp [e, fiberMapOfIsPullback_comp_fiberι]
  refine exists_topologicalKrullDimAt_eq_of_homeomorph e.hom.homeomorph ?_
    ((f.fiberι _).isEmbedding.injective ?_) hmem hdim
  · rw [DCAG.Modules.supp_pullback, DCAG.Modules.supp_pullback]
    ext w
    rw [Set.mem_preimage, SheafOfModules.mem_supp_iff_of_iso eF.symm, DCAG.Modules.supp_pullback]
    exact iff_of_eq (congrArg (· ∈ SheafOfModules.supp F) (Scheme.apply_eq_of_comp_eq he w).symm)
  · exact (Scheme.apply_eq_of_comp_eq he _).trans (by simp only [Scheme.Hom.fiberι_asFiber])

end CartesianSquare

namespace OneStepDevissageAt

/-- Let a cartesian square over `h : S' ⟶ S` be given with `h` inducing an isomorphism of residue
fields at the image of `x'`, and let `E` be the base change of a one-step dévissage at the image `x`
of `x'`. Then `E` with the points `z'` and `y'` over the distinguished points and the image of `x'`
is a one-step dévissage at `x'`. -/
theorem exists_of_isPullback {X S X' S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {F : X.Modules}
    {F' : X'.Modules} [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType]
    [LocallyOfFiniteType f'] [F'.IsQuasicoherent] [F'.IsFiniteType] {x : X} {x' : X'}
    (D : OneStepDevissageAt f F x) {h : S' ⟶ S} {pX : X' ⟶ X} (hX : IsPullback pX f' f h)
    (eF : (Scheme.Modules.pullback pX).obj F ≅ F') (hx : pX x' = x) (hs : h (f' x') = f x)
    (hres : IsIso (h.residueFieldMap (f' x'))) (E : OneStepDevissage f' F' (f' x'))
    {pY : E.Y ⟶ D.toOneStepDevissage.Y} {pZ : E.Z ⟶ D.toOneStepDevissage.Z}
    (hY : IsPullback pY E.g D.toOneStepDevissage.g h)
    (hZX : IsPullback pZ E.i D.toOneStepDevissage.i pX)
    (hZY : IsPullback pZ E.π D.toOneStepDevissage.π pY)
    {z' : E.Z} (hz : pZ z' = D.z) (hzs : E.g (E.π z') = f' x')
    {y' : E.Y} (hy : pY y' = D.y) (hys : E.g y' = f' x') :
    ∃ P : OneStepDevissageAt f' F' x',
      HEq P.toOneStepDevissage E ∧ HEq P.z z' ∧ HEq P.y y' := by
  have hiz : E.i z' = x' := eq_of_isPullback_of_isIso_residueFieldMap hX
    ((Scheme.apply_eq_of_comp_eq hZX.w z').symm.trans (by rw [hz, D.i_z, hx]))
    ((Scheme.apply_eq_of_comp_eq E.over_base z').trans hzs) hres
  have hπz : E.π z' = y' := eq_of_isPullback_of_isIso_residueFieldMap hY
    ((Scheme.apply_eq_of_comp_eq hZY.w z').symm.trans (by rw [hz, D.π_z, hy]))
    (hzs.trans hys.symm) (by rwa [hys])
  have hsingle : E.π ⁻¹' {y'} = {z'} := by
    have hpY : IsIso (pY.residueFieldMap (E.π z')) :=
      isIso_residueFieldMap_of_isPullback hY _ (by rwa [hzs])
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨hπz, fun w hw ↦
      eq_of_isPullback_of_isIso_residueFieldMap hZY ?_ (hw.trans hπz.symm) hpY⟩
    have hw' : pZ w ∈ D.toOneStepDevissage.π ⁻¹' {D.y} :=
      (Scheme.apply_eq_of_comp_eq hZY.w w).trans ((congrArg pY hw).trans hy)
    rw [D.fiber_eq_singleton] at hw'
    exact hw'.trans hz.symm
  obtain ⟨hmem, hdim⟩ :=
    exists_fiber_dimension_of_isPullback hX eF hx hres D.mem_fiber_support D.dimension
  exact ⟨{ toOneStepDevissage := E, mem_fiber_support := hmem, dimension := hdim, z := z', y := y',
           i_z := hiz, π_z := hπz, g_y := hys, fiber_eq_singleton := hsingle,
           residueField_purelyTranscendental :=
             purelyTranscendental_residueField_of_comm hY.w hs D.g_y hys hy hres
               (isIso_residueFieldMap_of_isPullback hY y' (by rwa [hys]))
                 D.residueField_purelyTranscendental }, .rfl, .rfl, .rfl⟩

/-- Let `h : S' ⟶ S` be a morphism with `S'` affine and `h s' = f x` that induces an isomorphism of
residue fields at `s'`, and let `B` be a base change of a one-step dévissage at `x`. Let `x'`, `z'`
and `y'` be the points of the base changes over the distinguished points and over `s'`. Then the
dévissage of `B` is a one-step dévissage at `x'` with distinguished points `z'` and `y'`. -/
@[stacks 05H8]
theorem exists_baseChange {X S S' : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (x : X)
    [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType]
    (D : OneStepDevissageAt f F x)
    (s' : S') (h : S' ⟶ S) (hs : h s' = f x) [IsAffine S']
    [IsIso ((S.residueFieldCongr hs).inv ≫ h.residueFieldMap s')]
    (B : OneStepDevissage.BaseChangeData f F (f x) s' h hs D.toOneStepDevissage) :
    letI := B.locallyOfFiniteType
    letI := B.quasicoherent
    letI := B.finiteType
    ∀ (x' : ↥(pullback f h)) (_ : pullback.fst f h x' = x)
      (_ : pullback.snd f h x' = s') (z' : B.devissage.Z) (_ : B.pZ z' = D.z)
      (_ : (B.devissage.π ≫ B.devissage.g) z' = s') (y' : B.devissage.Y)
      (_ : B.pY y' = D.y) (_ : B.devissage.g y' = s'),
      ∃ E : OneStepDevissageAt (pullback.snd f h)
          ((Scheme.Modules.pullback (pullback.fst f h)).obj F) x',
        HEq E.toOneStepDevissage B.devissage ∧ HEq E.z z' ∧ HEq E.y y' := by
  intro x' hx hxs z' hz hzs y' hy hys
  have := B.locallyOfFiniteType
  have := B.quasicoherent
  have := B.finiteType
  subst hxs
  exact D.exists_of_isPullback (.of_hasPullback f h) (Iso.refl _) hx hs
    (.of_isIso_comp_left (S.residueFieldCongr hs).inv _) B.devissage B.y_square B.x_square
    B.z_square hz hzs hy hys

end OneStepDevissageAt

end AlgebraicGeometry

end
