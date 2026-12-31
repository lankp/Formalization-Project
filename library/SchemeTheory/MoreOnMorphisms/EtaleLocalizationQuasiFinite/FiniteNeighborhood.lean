/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/EtaleLocalizationQuasiFinite/FiniteNeighborhood.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.Flatness.IsolatedPointsDecomposition

/-!
# Finite neighbourhoods of finitely many isolated points of a fibre

Let `f : X ⟶ S` be locally of finite type and let `x₁, …, xₙ` be isolated points of one fibre of
`f`. After one elementary étale base change of `S`, every `xᵢ` lies in an open subscheme which is
finite over the base, has one point over the distinguished point and has the same residue field
there.

## Main results

* `AlgebraicGeometry.exists_elementaryEtaleNeighborhood_finite_opens_of_isolated_fiber_points`

## References

* [Stacks Project, Lemma 37.41.1 (Tag 02LK)](https://stacks.math.columbia.edu/tag/02LK)
* [Stacks Project, Lemma 37.41.2 (Tag 02LL)](https://stacks.math.columbia.edu/tag/02LL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-! ### Finite neighbourhoods over an elementary étale neighbourhood -/

/-- Unpacking `DCAG.Flatness.IsFiniteNeighborhoodAt` into a chosen point together with the singleton
description of the fibre over the distinguished point. -/
private lemma exists_point_of_isFiniteNeighborhoodAt (f : X ⟶ S) (x : X)
    (U : EtaleNeighborhood S (f x)) (V : (pullback f U.toBase).Opens)
    (h : DCAG.Flatness.IsFiniteNeighborhoodAt f x U V) :
    ∃ v : V,
      IsFinite (V.ι ≫ pullback.snd f U.toBase) ∧
      {y : V | (V.ι ≫ pullback.snd f U.toBase) y = U.point} = {v} ∧
      (V.ι ≫ pullback.fst f U.toBase) v = x ∧
      IsIso ((V.ι ≫ pullback.fst f U.toBase).residueFieldMap v) := by
  rcases h with ⟨hfin, ⟨v, hv, huv⟩, hrest⟩
  refine ⟨v, hfin, ?_, (hrest v hv).1, (hrest v hv).2⟩
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨huv z, by rintro rfl; exact hv⟩

/-- A finite open subscheme with a single point over the distinguished point, where the residue
field does not change, is a finite neighbourhood. -/
private lemma isFiniteNeighborhoodAt_of_exists_point (f : X ⟶ S) (x : X)
    (U : EtaleNeighborhood S (f x)) (V : (pullback f U.toBase).Opens)
    (v : V) (hfin : IsFinite (V.ι ≫ pullback.snd f U.toBase))
    (hsingle : {z : V | (V.ι ≫ pullback.snd f U.toBase) z = U.point} = {v})
    (hx : (V.ι ≫ pullback.fst f U.toBase) v = x)
    (hres : IsIso ((V.ι ≫ pullback.fst f U.toBase).residueFieldMap v)) :
    DCAG.Flatness.IsFiniteNeighborhoodAt f x U V := by
  have hv : (V.ι ≫ pullback.snd f U.toBase) v = U.point :=
    hsingle.symm.subset (Set.mem_singleton v)
  have huniq : ∀ z : V, (V.ι ≫ pullback.snd f U.toBase) z = U.point → z = v :=
    fun z hz ↦ hsingle.subset hz
  refine ⟨hfin, ⟨v, hv, huniq⟩, fun z hz ↦ ?_⟩
  obtain rfl := huniq z hz
  exact ⟨hx, hres⟩

/-- Finiteness, a unique point over `t`, and an invertible residue field map at that point are
transported along an isomorphism of the sources. -/
lemma finite_unique_isIso_residueFieldMap_of_iso {A B T Y : Scheme.{u}} (e : A ≅ B)
    {pA : A ⟶ T} {pB : B ⟶ T} (hp : e.hom ≫ pB = pA) {gA : A ⟶ Y} {gB : B ⟶ Y}
    (hg : e.hom ≫ gB = gA) {t : T} {a : A} (hfin : IsFinite pA) (hpa : pA a = t)
    (huniq : ∀ a', pA a' = t → a' = a) (hres : IsIso (gA.residueFieldMap a)) :
    IsFinite pB ∧ {b : B | pB b = t} = {e.hom a} ∧ IsIso (gB.residueFieldMap (e.hom a)) := by
  subst hp hg
  have hinv : ∀ b, e.hom (e.inv b) = b := fun b ↦
    congrArg (fun k : B ⟶ B ↦ k b) e.inv_hom_id
  refine ⟨?_, ?_, ?_⟩
  · rw [← Iso.inv_hom_id_assoc e pB]
    infer_instance
  · ext b
    refine ⟨fun hb ↦ ?_, by rintro rfl; exact hpa⟩
    have hb' : (e.hom ≫ pB) (e.inv b) = t := by
      rw [Scheme.Hom.comp_apply, hinv]
      exact hb
    rw [Set.mem_singleton_iff, ← hinv b, huniq (e.inv b) hb']
  · rw [Scheme.residueFieldMap_comp] at hres
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ (e.hom.residueFieldMap a) inferInstance hres

/-- Let `U` be an elementary étale neighbourhood of `s`, let `y` be a point of the base change
`pullback f U.toBase` over `x` and the distinguished point, and let `V` be a finite neighbourhood of
the base change at `y` over an étale neighbourhood `T` of the distinguished point. Then the image of
`V` is a finite open of the base change of `f` along the composite neighbourhood, with a unique
point over its distinguished point, lying over `x` with unchanged residue field. -/
lemma exists_finite_open_of_isFiniteNeighborhoodAt_pullback_snd (f : X ⟶ S) (s : S)
    (U : EtaleNeighborhood S s) (hU : U.IsElementary) (x : X) (y : ↑(pullback f U.toBase))
    (hyx : pullback.fst f U.toBase y = x) (hyu : pullback.snd f U.toBase y = U.point)
    (T : EtaleNeighborhood U.scheme U.point)
    (V : (pullback (pullback.snd f U.toBase) T.toBase).Opens)
    (hV : DCAG.Flatness.IsFiniteNeighborhoodAt (pullback.snd f U.toBase) y
      { scheme := T.scheme
        point := T.point
        toBase := T.toBase
        map_point := T.map_point.trans hyu.symm } V) :
    ∃ (W : (pullback f (T.toBase ≫ U.toBase)).Opens) (w : W),
      IsFinite (W.ι ≫ pullback.snd f (T.toBase ≫ U.toBase)) ∧
      {z : W | (W.ι ≫ pullback.snd f (T.toBase ≫ U.toBase)) z = T.point} = {w} ∧
      (W.ι ≫ pullback.fst f (T.toBase ≫ U.toBase)) w = x ∧
      IsIso ((W.ι ≫ pullback.fst f (T.toBase ≫ U.toBase)).residueFieldMap w) := by
  let q := pullback.snd f U.toBase
  obtain ⟨hBfinite, ⟨vB, hBpoint, hBunique⟩, hBrest⟩ := hV
  let eAssoc := pullbackLeftPullbackSndIso f U.toBase T.toBase
  let j := V.ι ≫ eAssoc.hom
  let ezero := j.isoOpensRange
  have hAssocSnd := pullbackLeftPullbackSndIso_hom_snd f U.toBase T.toBase
  have hAssocFst := pullbackLeftPullbackSndIso_hom_fst f U.toBase T.toBase
  have hι : ezero.hom ≫ j.opensRange.ι = V.ι ≫ eAssoc.hom := Scheme.Hom.isoOpensRange_hom_ι j
  have hzeroProj : ezero.hom ≫ j.opensRange.ι ≫ pullback.snd f (T.toBase ≫ U.toBase) =
      V.ι ≫ pullback.snd q T.toBase := by
    rw [reassoc_of% hι, hAssocSnd]
  have hzeroFst : ezero.hom ≫ j.opensRange.ι ≫ pullback.fst f (T.toBase ≫ U.toBase) =
      (V.ι ≫ pullback.fst q T.toBase) ≫ pullback.fst f U.toBase := by
    rw [reassoc_of% hι, hAssocFst, Category.assoc]
  have hy : (V.ι ≫ pullback.fst q T.toBase) vB = y := (hBrest vB hBpoint).1
  let gOld := V.ι ≫ pullback.fst q T.toBase
  have hfirst : IsIso ((pullback.fst f U.toBase).residueFieldMap (gOld vB)) := by
    have hxy : gOld vB = y := hy
    rw [hxy]
    exact DCAG.Flatness.pullback_fst_residueFieldMap_isIso_of_elementary f s U hU y hyu
  have hold : IsIso ((gOld ≫ pullback.fst f U.toBase).residueFieldMap vB) := by
    rw [Scheme.residueFieldMap_comp (f := gOld) (g := pullback.fst f U.toBase) (x := vB)]
    exact IsIso.comp_isIso' hfirst (hBrest vB hBpoint).2
  obtain ⟨hfin, hsingle, hres⟩ := finite_unique_isIso_residueFieldMap_of_iso ezero hzeroProj
    hzeroFst hBfinite hBpoint hBunique hold
  refine ⟨j.opensRange, ezero.hom vB, hfin, hsingle, ?_, hres⟩
  change (ezero.hom ≫ j.opensRange.ι ≫ pullback.fst f (T.toBase ≫ U.toBase)) vB = x
  rw [hzeroFst]
  exact (congrArg (pullback.fst f U.toBase) hy).trans hyx

/-- A finite neighbourhood over an elementary étale neighbourhood `U`, with its chosen point,
persists after a further elementary étale neighbourhood `T` of the distinguished point. -/
lemma exists_finite_open_comp_of_finite_open (f : X ⟶ S) (s : S) (x : X) (hx : f x = s)
    (U : EtaleNeighborhood S s) (V : (pullback f U.toBase).Opens) (v : V)
    (hfin : IsFinite (V.ι ≫ pullback.snd f U.toBase))
    (hsingle : {z : V | (V.ι ≫ pullback.snd f U.toBase) z = U.point} = {v})
    (hxv : (V.ι ≫ pullback.fst f U.toBase) v = x)
    (hres : IsIso ((V.ι ≫ pullback.fst f U.toBase).residueFieldMap v))
    (T : EtaleNeighborhood U.scheme U.point) (hT : T.IsElementary) :
    ∃ (W : (pullback f (T.toBase ≫ U.toBase)).Opens) (w : W),
      IsFinite (W.ι ≫ pullback.snd f (T.toBase ≫ U.toBase)) ∧
      {z : W | (W.ι ≫ pullback.snd f (T.toBase ≫ U.toBase)) z = T.point} = {w} ∧
      (W.ι ≫ pullback.fst f (T.toBase ≫ U.toBase)) w = x ∧
      IsIso ((W.ι ≫ pullback.fst f (T.toBase ≫ U.toBase)).residueFieldMap w) := by
  subst hx
  exact ⟨_, exists_point_of_isFiniteNeighborhoodAt f x _ _
    (DCAG.Flatness.isFiniteNeighborhoodAt_baseChange f x U V
      (isFiniteNeighborhoodAt_of_exists_point f x U V v hfin hsingle hxv hres) T hT)⟩

/-- Let `U` be an elementary étale neighbourhood of `s` and let `x` over `s` be isolated in its
fibre. After a further elementary étale neighbourhood `N` the point `x` has a finite
neighbourhood. -/
private lemma exists_elementary_comp_finite_open (f : X ⟶ S) [LocallyOfFiniteType f] (s : S)
    (U : EtaleNeighborhood S s) (hU : U.IsElementary) (x : X) (hx : f x = s)
    (hxi : IsIsolatedPoint (f.asFiber x)) :
    ∃ N : EtaleNeighborhood U.scheme U.point, N.IsElementary ∧
      ∃ (V : (pullback f (N.toBase ≫ U.toBase)).Opens) (v : V),
        IsFinite (V.ι ≫ pullback.snd f (N.toBase ≫ U.toBase)) ∧
        {z : V | (V.ι ≫ pullback.snd f (N.toBase ≫ U.toBase)) z = N.point} = {v} ∧
        (V.ι ≫ pullback.fst f (N.toBase ≫ U.toBase)) v = x ∧
        IsIso ((V.ι ≫ pullback.fst f (N.toBase ≫ U.toBase)).residueFieldMap v) := by
  obtain ⟨y, hyx, hyu, hyi⟩ :=
    DCAG.Flatness.exists_isolated_point_pullback_of_elementary f s U hU x hx hxi
  obtain ⟨N⟩ := DCAG.Flatness.exists_etaleNeighborhood_finiteAt (pullback.snd f U.toBase) y hyi
  let N' : EtaleNeighborhood U.scheme U.point :=
    { scheme := N.neighborhood.scheme
      point := N.neighborhood.point
      toBase := N.neighborhood.toBase
      map_point := N.neighborhood.map_point.trans hyu }
  have hN' : N'.IsElementary := by
    rw [EtaleNeighborhood.isElementary_iff]
    simpa [N'] using N.neighborhood.isElementary_iff.mp N.elementary
  exact ⟨N', hN', exists_finite_open_of_isFiniteNeighborhoodAt_pullback_snd f s U hU x y hyx hyu
    N' N.openSubscheme N.spec⟩

/-! ### Finitely many isolated points at once -/

/-- Several isolated points in one fibre can simultaneously be made finite over an elementary étale
neighborhood. -/
@[stacks 02LL]
theorem exists_elementaryEtaleNeighborhood_finite_opens_of_isolated_fiber_points
    (f : X ⟶ S) [LocallyOfFiniteType f] (s : S) (n : ℕ) (x : Fin n → X) (hx : ∀ i, f (x i) = s)
    (hx_isolated : ∀ i, IsIsolatedPoint (f.asFiber (x i))) :
    ∃ (U : EtaleNeighborhood S s) (_ : U.IsElementary)
      (V : Fin n → (pullback f U.toBase).Opens)
      (v : ∀ i, V i),
      (∀ i, IsFinite ((V i).ι ≫ pullback.snd f U.toBase)) ∧
      (∀ i, {y : V i | ((V i).ι ≫ pullback.snd f U.toBase) y = U.point} = {v i}) ∧
      (∀ i, ((V i).ι ≫ pullback.fst f U.toBase) (v i) = x i) ∧
      (∀ i, IsIso (((V i).ι ≫ pullback.fst f U.toBase).residueFieldMap (v i))) := by
  classical
  revert x hx hx_isolated
  induction n with
    | zero =>
        intro x hx hxi
        exact ⟨EtaleNeighborhood.self S s, EtaleNeighborhood.isElementary_self S s,
          Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
          fun i ↦ i.elim0⟩
    | succ n ih =>
        intro x hx hxi
        obtain ⟨U, hU, Vt, vt, htail⟩ :=
          ih (fun i ↦ x i.succ) (fun i ↦ hx i.succ) fun i ↦ hxi i.succ
        obtain ⟨N', hN', Vzero, vzero, hzero⟩ :=
          exists_elementary_comp_finite_open f s U hU (x 0) (hx 0) (hxi 0)
        have hspec := fun i ↦ exists_finite_open_comp_of_finite_open f s (x i.succ) (hx i.succ)
          U (Vt i) (vt i) (htail.1 i) (htail.2.1 i) (htail.2.2.1 i) (htail.2.2.2 i) N' hN'
        let V : Fin (n + 1) → (pullback f (U.comp N').toBase).Opens :=
          Fin.cases Vzero fun i ↦ (hspec i).choose
        let v : ∀ i, V i := Fin.cases vzero fun i ↦ (hspec i).choose_spec.choose
        refine ⟨U.comp N', hU.comp hN', V, v, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
        · exact Fin.cases hzero.1 (fun j ↦ (hspec j).choose_spec.choose_spec.1) i
        · exact Fin.cases hzero.2.1 (fun j ↦ (hspec j).choose_spec.choose_spec.2.1) i
        · exact Fin.cases hzero.2.2.1 (fun j ↦ (hspec j).choose_spec.choose_spec.2.2.1) i
        · exact Fin.cases hzero.2.2.2 (fun j ↦ (hspec j).choose_spec.choose_spec.2.2.2) i

end AlgebraicGeometry
