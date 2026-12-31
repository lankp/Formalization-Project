/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChangeOfBigSite/SeparatedDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, documentation, imports and
proofs revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSite.Properties
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedMorphismDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ChangeOfBigSite.TransportedLimit

/-!
# Separatedness of a morphism descends to a stage of a limit

Let `B = lim B_i` be the limit of a directed system of quasi-compact algebraic spaces over `S` with
affine transition morphisms that satisfies `AlgebraicGeometry.Space.SiteContainsBaseChangeLimits`.
Let `f₀ : X₀ ⟶ Y₀` be a morphism of quasi-compact and quasi-separated algebraic spaces over a
quasi-separated stage `B₀`, with base changes `f_i` to `B_i` and `f` to `B`. If `f` is separated,
then so is some `f_i`.

## Main results

* `AlgebraicGeometry.Space.exists_isSeparated_pullbackMap_of_siteContainsBaseChangeLimits`: the
  statement above, with `i ≥ 0`.

## References

* [Stacks Project, Tag 0851](https://stacks.math.columbia.edu/tag/0851)
* [Stacks Project, Tag 084W](https://stacks.math.columbia.edu/tag/084W)
* [Stacks Project, Tag 04W1](https://stacks.math.columbia.edu/tag/04W1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Separatedness is invariant under isomorphisms of morphisms. -/
private theorem isSeparated_of_conj_iso {F F' G G' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : F ⟶ G) (f' : F' ⟶ G') (e : F ≅ F') (e' : G ≅ G') (w : f ≫ e'.hom = e.hom ≫ f')
    (hf : IsSeparated B S hS f) : IsSeparated B S hS f' := by
  have : f' = e.inv ≫ f ≫ e'.hom := by rw [w, Iso.inv_hom_id_assoc]
  rw [this]
  exact isSeparated_comp B S hS _ _ (@isSeparated_of_isIso B S hS _ _ _ (Iso.isIso_inv _))
    (isSeparated_comp B S hS _ _ hf (@isSeparated_of_isIso B S hS _ _ _ (Iso.isIso_hom _)))

/-- Presheaves on the big fppf site have fibre products. -/
private theorem hasPullback_presheaf {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z)
    (g : Y ⟶ Z) : HasPullback f g :=
  inferInstance

section Enlargement

variable (B' : BigFppfSite.{u}) (h : IsContained (τ := .fppf) B B')

/-- Let `P` and `Q` be the base changes of algebraic spaces `X` and `Y` over `Z` along a morphism `W
⟶ Z`, and `P'` and `Q'` the base changes on a larger site of their inverse images to the inverse
image of `W`. The morphism `P ⟶ Q` induced by a morphism `X ⟶ Y` over `Z` is separated if and only
if `P' ⟶ Q'` is. -/
private theorem isSeparated_iff_changeBigSite_of_isPullback {W X Y Z P Q : AlgebraicSpaces B S hS}
    {b : W ⟶ Z} {p : X ⟶ Z} {q : Y ⟶ Z} (f : X ⟶ Y)
    {W' P' Q' : (BigFppfOver B' S (largerContains h hS))ᵒᵖ ⥤ Type u}
    (e : ((changeBigSite B B' h S hS).obj W).obj ≅ W')
    {b' : W' ⟶ ((changeBigSite B B' h S hS).obj Z).obj}
    (hb : e.hom ≫ b' = ((changeBigSite B B' h S hS).map b).hom)
    {fst : P ⟶ W} {snd : P ⟶ X} (hP : IsPullback fst.hom snd.hom b.hom p.hom)
    {fst₂ : Q ⟶ W} {snd₂ : Q ⟶ Y} (hQ : IsPullback fst₂.hom snd₂.hom b.hom q.hom)
    (m : P ⟶ Q) (hm₁ : m ≫ fst₂ = fst) (hm₂ : m ≫ snd₂ = snd ≫ f)
    {fst' : P' ⟶ W'} {snd' : P' ⟶ ((changeBigSite B B' h S hS).obj X).obj}
    (hP' : IsPullback fst' snd' b' ((changeBigSite B B' h S hS).map p).hom)
    {fst₂' : Q' ⟶ W'} {snd₂' : Q' ⟶ ((changeBigSite B B' h S hS).obj Y).obj}
    (hQ' : IsPullback fst₂' snd₂' b' ((changeBigSite B B' h S hS).map q).hom)
    (m' : P' ⟶ Q') (hm₁' : m' ≫ fst₂' = fst')
    (hm₂' : m' ≫ snd₂' = snd' ≫ ((changeBigSite B B' h S hS).map f).hom) :
    IsSeparated B S hS m.hom ↔ IsSeparated B' S (largerContains h hS) m' := by
  let G := changeBigSite B B' h S hS
  have hcomp {U V T : AlgebraicSpaces B S hS} (a : U ⟶ V) (c : V ⟶ T) :
      (G.map a).hom ≫ (G.map c).hom = (G.map (a ≫ c)).hom :=
    (congrArg (fun k ↦ k.hom) (G.map_comp a c)).symm
  let α := (isPullback_changeBigSite_map_of_iso B B' h S hS hP e (Iso.refl _) b' (G.map p).hom hb
    (Category.id_comp _)).isoIsPullback _ _ hP'
  let β := (isPullback_changeBigSite_map_of_iso B B' h S hS hQ e (Iso.refl _) b' (G.map q).hom hb
    (Category.id_comp _)).isoIsPullback _ _ hQ'
  have hα₁ : α.hom ≫ fst' = (G.map fst).hom ≫ e.hom := IsPullback.isoIsPullback_hom_fst _ _ _ hP'
  have hα₂ : α.hom ≫ snd' = (G.map snd).hom :=
    (IsPullback.isoIsPullback_hom_snd _ _ _ hP').trans (Category.comp_id _)
  have hβ₁ : β.hom ≫ fst₂' = (G.map fst₂).hom ≫ e.hom := IsPullback.isoIsPullback_hom_fst _ _ _ hQ'
  have hβ₂ : β.hom ≫ snd₂' = (G.map snd₂).hom :=
    (IsPullback.isoIsPullback_hom_snd _ _ _ hQ').trans (Category.comp_id _)
  have w : (G.map m).hom ≫ β.hom = α.hom ≫ m' := by
    apply hQ'.hom_ext
    · rw [Category.assoc, hβ₁, ← Category.assoc, hcomp, hm₁, Category.assoc, hm₁', hα₁]
    · rw [Category.assoc, hβ₂, hcomp, hm₂, ← hcomp, Category.assoc, hm₂', ← Category.assoc, hα₂]
  exact ⟨fun H ↦ isSeparated_of_conj_iso B' S _ _ _ α β w
    (isSeparated_changeBigSite_map B B' h S hS m H),
    fun H ↦ isSeparated_of_changeBigSite_map B B' h S hS m (isSeparated_of_conj_iso B' S _ _ _
      α.symm β.symm ((Iso.comp_inv_eq _).mpr ((Category.assoc _ _ _).trans
        ((congrArg (α.inv ≫ ·) w).trans (Iso.inv_hom_id_assoc _ _))).symm) H)⟩

variable {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]

/-- The inverse image on a larger site of a morphism of algebraic spaces over a stage of a system
whose index category is small for that site, as a situation for the descent of its properties. -/
private noncomputable def changeBigSiteMorphismDescentSystem
    (hSize : #Iᵒᵖ < B'.cutoff.ord.cof) (hHomSize : ∀ i j : Iᵒᵖ, #(i ⟶ j) < B'.cutoff.ord.cof)
    (base : Iᵒᵖ ⥤ AlgebraicSpaces B S hS)
    (hAffine : ∀ {i j : Iᵒᵖ} (a : i ⟶ j), IsAffineHom B S hS (base.map a).hom)
    (i₀ : I) {X₀ Y₀ : AlgebraicSpaces B S hS} (p : X₀ ⟶ base.obj (op i₀))
    (q : Y₀ ⟶ base.obj (op i₀)) (f₀ : X₀ ⟶ Y₀) (hf₀ : f₀ ≫ q = p)
    (hBqc : IsQuasiCompactSpace B S hS (base.obj (op i₀)).obj)
    (hBqs : IsAbsolutelyQuasiSeparated B S hS (base.obj (op i₀)).obj)
    (hXqc : IsQuasiCompactSpace B S hS X₀.obj) (hXqs : IsAbsolutelyQuasiSeparated B S hS X₀.obj)
    (hYqc : IsQuasiCompactSpace B S hS Y₀.obj)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS Y₀.obj) :
    MorphismDescentSystem B' S (largerContains h hS) I where
  base := changeBigSiteSystem B B' h S hS base
  indexSize := by rwa [Cardinal.mk_congr (Opposite.equivToOpposite (α := I))]
  base_isAlgebraicSpace _ := ((changeBigSite B B' h S hS).obj _).property
  transition_affine a := isAffineHom_changeBigSite_map B B' h S hS _ (base.map a) (hAffine a)
  limit_isAlgebraicSpace := isAlgebraicSpace_limit B' S _ _ hSize hHomSize
    (fun _ ↦ ((changeBigSite B B' h S hS).obj _).property)
    (fun a ↦ isAffineHom_changeBigSite_map B B' h S hS _ (base.map a) (hAffine a))
  initial := i₀
  source₀ := ((changeBigSite B B' h S hS).obj X₀).obj
  target₀ := ((changeBigSite B B' h S hS).obj Y₀).obj
  sourceToBase := ((changeBigSite B B' h S hS).map p).hom
  targetToBase := ((changeBigSite B B' h S hS).map q).hom
  map₀ := ((changeBigSite B B' h S hS).map f₀).hom
  map₀_over := congrArg (fun k ↦ k.hom)
    (((changeBigSite B B' h S hS).map_comp f₀ q).symm.trans (congrArg _ hf₀))
  source₀_isAlgebraicSpace := ((changeBigSite B B' h S hS).obj X₀).property
  target₀_isAlgebraicSpace := ((changeBigSite B B' h S hS).obj Y₀).property
  base₀_quasiCompact := isQuasiCompactSpace_changeBigSite_obj B B' h S hS hBqc
  base₀_quasiSeparated := isAbsolutelyQuasiSeparated_changeBigSite_obj B B' h S hS hBqc hBqs
  source₀_quasiCompact := isQuasiCompactSpace_changeBigSite_obj B B' h S hS hXqc
  source₀_quasiSeparated := isAbsolutelyQuasiSeparated_changeBigSite_obj B B' h S hS hXqc hXqs
  target₀_quasiCompact := isQuasiCompactSpace_changeBigSite_obj B B' h S hS hYqc
  target₀_quasiSeparated := isAbsolutelyQuasiSeparated_changeBigSite_obj B B' h S hS hYqc hYqs

end Enlargement

/-- Let `B = lim B_i` be the limit of a directed system of quasi-compact algebraic spaces with
affine transition morphisms that satisfies `SiteContainsBaseChangeLimits`. Let `f₀ : X₀ ⟶ Y₀` be a
morphism of quasi-compact and quasi-separated algebraic spaces over a quasi-separated stage `B₀`. If
the base change `f : X ⟶ Y` of `f₀` to the limit is separated, then so is the base change
`f_i : X_i ⟶ Y_i` of `f₀` to some stage `B_i` with `i ≥ 0`. -/
@[stacks 0851 "under the site convention, for quasi-compact bases"]
theorem exists_isSeparated_pullbackMap_of_siteContainsBaseChangeLimits {I : Type u} [Preorder I]
    [IsDirected I (· ≤ ·)] [Nonempty I] (base : Iᵒᵖ ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hbase : ∀ i, IsAlgebraicSpace B S hS (base.obj i))
    (hAffine : ∀ {i j : Iᵒᵖ} (a : i ⟶ j), IsAffineHom B S hS (base.map a))
    (hconv : SiteContainsBaseChangeLimits B S hS base)
    (hQc : ∀ i, IsQuasiCompactSpace B S hS (base.obj i)) (i₀ : I)
    {X₀ Y₀ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : X₀ ⟶ base.obj (op i₀))
    (q : Y₀ ⟶ base.obj (op i₀)) (f₀ : X₀ ⟶ Y₀) (hf₀ : f₀ ≫ q = p)
    (hX₀ : IsAlgebraicSpace B S hS X₀) (hY₀ : IsAlgebraicSpace B S hS Y₀)
    (hB₀qs : IsAbsolutelyQuasiSeparated B S hS (base.obj (op i₀)))
    (hX₀qc : IsQuasiCompactSpace B S hS X₀) (hX₀qs : IsAbsolutelyQuasiSeparated B S hS X₀)
    (hY₀qc : IsQuasiCompactSpace B S hS Y₀) (hY₀qs : IsAbsolutelyQuasiSeparated B S hS Y₀)
    (hf : IsSeparated B S hS (pullback.map (limit.π base (op i₀)) p (limit.π base (op i₀)) q
      (𝟙 _) f₀ (𝟙 _) (by simp) (by simp [hf₀]))) :
    ∃ (i : I) (hi : i₀ ≤ i), IsSeparated B S hS (pullback.map (base.map (homOfLE hi).op) p
      (base.map (homOfLE hi).op) q (𝟙 _) f₀ (𝟙 _) (by simp) (by simp [hf₀])) := by
  obtain ⟨B', h, hSize', hHomSize', eL, heL⟩ := exists_changeBigSite_limit_iso B S hS base hbase
    hAffine hconv hQc
  let Da := ObjectProperty.lift _ base hbase
  let L : AlgebraicSpaces B S hS := ⟨limit base,
    isAlgebraicSpace_limit_of_siteContainsBaseChangeLimits B S hS base hconv hbase hAffine hQc⟩
  let pa : (⟨X₀, hX₀⟩ : AlgebraicSpaces B S hS) ⟶ Da.obj (op i₀) := ObjectProperty.homMk p
  let qa : (⟨Y₀, hY₀⟩ : AlgebraicSpaces B S hS) ⟶ Da.obj (op i₀) := ObjectProperty.homMk q
  let fa : (⟨X₀, hX₀⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y₀, hY₀⟩ := ObjectProperty.homMk f₀
  let M := changeBigSiteMorphismDescentSystem B S hS B' h hSize' hHomSize' Da hAffine i₀ pa qa fa
    (ObjectProperty.hom_ext _ hf₀) (hQc _) hB₀qs hX₀qc hX₀qs hY₀qc hY₀qs
  have {X Y Z : (BigFppfOver B' S (largerContains h hS))ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
      HasPullback f g := hasPullback_presheaf B' S _ f g
  have key {W : AlgebraicSpaces B S hS} (b : W ⟶ Da.obj (op i₀)) {W'} (e : _ ≅ W') (b') (hb) (m')
      (hm₁') (hm₂') := isSeparated_iff_changeBigSite_of_isPullback B S hS B' h (b := b) (p := pa)
    (q := qa) fa e (b' := b') hb
    (P := ⟨pullback b.hom p, isAlgebraicSpace_pullback B S hS _ _ W.property hX₀ (hbase _)⟩)
    (Q := ⟨pullback b.hom q, isAlgebraicSpace_pullback B S hS _ _ W.property hY₀ (hbase _)⟩)
    (fst := ObjectProperty.homMk (pullback.fst b.hom p))
      (snd := ObjectProperty.homMk (pullback.snd _ _))
    (IsPullback.of_hasPullback b.hom p) (fst₂ := ObjectProperty.homMk (pullback.fst b.hom q))
    (snd₂ := ObjectProperty.homMk (pullback.snd _ _)) (IsPullback.of_hasPullback b.hom q)
    (ObjectProperty.homMk (pullback.map b.hom p b.hom q (𝟙 _) f₀ (𝟙 _) (by simp) (by simp [hf₀])))
    (ObjectProperty.hom_ext _ ((pullback.lift_fst _ _ _).trans (Category.comp_id _)))
    (ObjectProperty.hom_ext _ (pullback.lift_snd _ _ _)) (IsPullback.of_hasPullback _ _)
    (IsPullback.of_hasPullback _ _) m' hm₁' hm₂'
  obtain ⟨i, hi, hsep⟩ := M.exists_isSeparated_mapAt_of_isSeparated_mapLimit
    ((key (W := L) (ObjectProperty.homMk (limit.π base (op i₀))) eL _ (heL (op i₀)) _
      M.mapLimit_fst M.mapLimit_snd).mp hf)
  exact ⟨i, hi, (key (Da.map (homOfLE hi).op) (Iso.refl _) _ (Category.id_comp _) _
    (M.mapAt_fst i hi) (M.mapAt_snd i hi)).mpr hsep⟩

end AlgebraicGeometry.Space

end
