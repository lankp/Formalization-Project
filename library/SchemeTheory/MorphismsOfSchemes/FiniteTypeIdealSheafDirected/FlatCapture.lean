/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteTypeIdealSheafDirected/FlatCapture.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.CommutativeAlgebra.Ideal.Annihilator.FlatBaseChange
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import SchemeTheory.MorphismsOfSchemes.Flat.SchemeTheoreticImage
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeIdealSheafDirected.Extension

/-!
# Extension of ideal sheaves of finite type along a flat morphism

Let `q : T ⟶ X` be a flat morphism of quasi-compact schemes with `X` quasi-separated, `𝒦` an ideal
sheaf on `X`, and `V₁, …, Vₙ` quasi-compact opens of `X` with ideal sheaves `ℐᵢ ≤ 𝒦|_{Vᵢ}` of finite
type that agree on the intersections.

## Main results

* `DCAG.FiniteTypeIdealSheaf.comap_iInf_of_flat`: the inverse image along a flat morphism commutes
  with finite intersections of ideal sheaves.
* `DCAG.FiniteTypeIdealSheaf.map_comap_snd_le_comap_map`: base change of the direct image of an
  ideal sheaf along a flat morphism.
* `DCAG.FiniteTypeIdealSheaf.exists_isFiniteType_le_comap_eq_of_flat`: there is an ideal sheaf `𝒥 ≤
  𝒦` of finite type with `𝒥|_{Vᵢ} = ℐᵢ` whose inverse image contains a given ideal sheaf of finite
  type on `T`.

## References

* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
* [Stacks Project, Tag 081I](https://stacks.math.columbia.edu/tag/081I)
* [Stacks Project, Tag 0860](https://stacks.math.columbia.edu/tag/0860)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace DCAG.FiniteTypeIdealSheaf

variable {X Y T W : Scheme.{u}}

/-! ### Inverse images of intersections -/

/-- The inverse image along a flat morphism commutes with intersections of two ideal sheaves. -/
theorem comap_inf_of_flat (q : T ⟶ Y) [Flat q] (I J : Y.IdealSheafData) :
    (I ⊓ J).comap q = I.comap q ⊓ J.comap q := by
  refine le_antisymm (le_inf (comap_mono q inf_le_left) (comap_mono q inf_le_right)) ?_
  refine le_of_iSup_eq_top
    (fun p : {p : Y.affineOpens × T.affineOpens // p.2.1 ≤ q ⁻¹ᵁ p.1.1} ↦ p.1.2) ?_ ?_
  · refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (q x)) isOpen_univ
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      T.isBasis_affineOpens.exists_subset_of_mem_open (a := x) (u := (q ⁻¹ᵁ U : Set T)) hxU
        (q ⁻¹ᵁ U).isOpen
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨(⟨U, hU⟩, ⟨V, hV⟩), hVU⟩, hxV⟩
  · rintro ⟨⟨U, V⟩, h⟩
    change (I.comap q).ideal V ⊓ (J.comap q).ideal V ≤ ((I ⊓ J).comap q).ideal V
    rw [DCAG.IdealSheaf.ideal_comap_appLE I q U V h,
      DCAG.IdealSheaf.ideal_comap_appLE J q U V h,
      DCAG.IdealSheaf.ideal_comap_appLE (I ⊓ J) q U V h]
    let := (q.appLE U V h).hom.toAlgebra
    have : Module.Flat Γ(Y, U.1) Γ(T, V.1) := q.flat_appLE U.2 V.2 h
    exact (map_inf_of_flat (S := Γ(T, V.1)) (I.ideal U) (J.ideal U)).ge

/-- The inverse image along a flat morphism commutes with finite intersections of ideal sheaves. -/
theorem comap_iInf_of_flat (q : T ⟶ Y) [Flat q] {ι : Type*} [Finite ι]
    (M : ι → Y.IdealSheafData) : (⨅ i, M i).comap q = ⨅ i, (M i).comap q := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, (s.inf M).comap q = s.inf fun i ↦ (M i).comap q := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [comap_top]
    | insert i s _ ih => rw [Finset.inf_insert, Finset.inf_insert, comap_inf_of_flat, ih]
  rw [← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf, key]

/-! ### Base change of direct images -/

/-- Let `Z` be the closed subscheme of an ideal sheaf `𝒜` on `W` and `g : W ⟶ Y` quasi-compact. The
direct image of `𝒜` is the kernel of `Z ⟶ Y`. -/
theorem map_eq_ker_subschemeι_comp (A : W.IdealSheafData) (g : W ⟶ Y) [QuasiCompact g] :
    A.map g = (A.subschemeι ≫ g).ker := by
  rw [← map_ker, ker_subschemeι]

/-- Let `g : W ⟶ Y` be quasi-compact, `q : T ⟶ Y` flat and `𝒜` an ideal sheaf on `W`. The direct
image on `T` of the inverse image of `𝒜` on `T ×_Y W` is contained in the inverse image of the
direct image of `𝒜` ([Stacks, Tag 081I]). -/
theorem map_comap_snd_le_comap_map (A : W.IdealSheafData) (g : W ⟶ Y) (q : T ⟶ Y) [Flat q]
    [QuasiCompact g] :
    (A.comap (pullback.snd q g)).map (pullback.fst q g) ≤ (A.map g).comap q := by
  rw [map_eq_ker_subschemeι_comp A g,
    map_eq_ker_subschemeι_comp (A.comap (pullback.snd q g)) (pullback.fst q g),
    ← ker_pullback_snd_eq_comap q (A.subschemeι ≫ g)]
  let a : pullback (A.subschemeι ≫ g) q ⟶ pullback q g :=
    pullback.lift (pullback.snd _ _) (pullback.fst _ _ ≫ A.subschemeι)
      (by rw [Category.assoc, ← pullback.condition])
  let b : pullback (A.subschemeι ≫ g) q ⟶ pullback (pullback.snd q g) A.subschemeι :=
    pullback.lift a (pullback.fst _ _) (pullback.lift_snd _ _ _)
  have hb : b ≫ pullback.fst _ _ = a := pullback.lift_fst _ _ _
  have ha' : a ≫ pullback.fst q g = pullback.snd _ _ := pullback.lift_fst _ _ _
  let u : pullback (A.subschemeι ≫ g) q ⟶ (A.comap (pullback.snd q g)).subscheme :=
    b ≫ (A.comapIso (pullback.snd q g)).inv
  have hu : u ≫ (A.comap (pullback.snd q g)).subschemeι ≫ pullback.fst q g =
      pullback.snd (A.subschemeι ≫ g) q := by
    rw [Category.assoc, comapIso_inv_subschemeι_assoc, reassoc_of% hb, ha']
  rw [← hu]
  exact Scheme.Hom.le_ker_comp u _

/-- Let `f : Z ⟶ X` be a quasi-compact monomorphism, `a : V ⟶ X` a flat monomorphism and `ℐ` an
ideal sheaf on `V`. If `Z ×_X V` is contained in the closed subscheme of `ℐ`, then `ℐ` is contained
in the inverse image of the kernel of `f`. -/
theorem le_comap_ker_of_mk_inf_le {Z V : Scheme.{u}} (f : Z ⟶ X) [Mono f] [QuasiCompact f]
    (a : V ⟶ X) [Mono a] [Flat a] (I : V.IdealSheafData)
    (h : Subobject.mk f ⊓ Subobject.mk a ≤ Subobject.mk (I.subschemeι ≫ a)) :
    I ≤ f.ker.comap a := by
  rw [← ker_pullback_snd_eq_comap a f]
  have hf : (Subobject.mk (I.subschemeι ≫ a)).Factors (pullback.snd f a ≫ a) :=
    Subobject.factors_of_le _ h ((Subobject.inf_factors _).2
      ⟨(Subobject.mk_factors_iff _ _).2 ⟨pullback.fst f a, pullback.condition⟩,
        (Subobject.mk_factors_iff _ _).2 ⟨pullback.snd f a, rfl⟩⟩)
  obtain ⟨g, hg⟩ := (Subobject.mk_factors_iff _ _).1 hf
  have hg' : g ≫ I.subschemeι = pullback.snd f a :=
    (cancel_mono a).1 ((Category.assoc _ _ _).trans hg)
  rw [← hg']
  exact (ker_subschemeι I).ge.trans (Scheme.Hom.le_ker_comp g _)

/-! ### Extension of ideal sheaves -/

/-- Let `X` be quasi-compact and quasi-separated, `𝒦` an ideal sheaf on `X`, `V i ⟶ X` finitely many
open immersions with `V i` quasi-compact, and `ℐ i ≤ 𝒦|_{V i}` ideal sheaves of finite type whose
closed subschemes agree on the intersections. Let `q : T ⟶ X` be flat with `T` quasi-compact, and `𝒟
≤ q⁻¹𝒦` an ideal sheaf of finite type on `T` that is contained in the inverse image of `ℐ i` over
every `V i`. Then there is an ideal sheaf `𝒥 ≤ 𝒦` of finite type with `𝒥|_{V i} = ℐ i` for all `i`
and `𝒟 ≤ q⁻¹𝒥`. -/
theorem exists_isFiniteType_le_comap_eq_of_flat [CompactSpace X] [QuasiSeparatedSpace X]
    (K : X.IdealSheafData) {ι : Type*} [Finite ι] {V : ι → Scheme.{u}} (A : ∀ i, V i ⟶ X)
    [∀ i, IsOpenImmersion (A i)] [∀ i, CompactSpace (V i)]
    (I : ∀ i, (V i).IdealSheafData) (hI : ∀ i, (I i).IsFiniteType)
    (hcompat : ∀ i j, Subobject.mk ((I i).subschemeι ≫ A i) ⊓ Subobject.mk (A j) =
      Subobject.mk ((I j).subschemeι ≫ A j) ⊓ Subobject.mk (A i))
    (hIK : ∀ i, I i ≤ K.comap (A i)) [CompactSpace T] (q : T ⟶ X) [Flat q]
    (ID : T.IdealSheafData) (hID : ID.IsFiniteType) (hIDK : ID ≤ K.comap q)
    (hIDI : ∀ i, ID.comap (pullback.fst q (A i)) ≤ (I i).comap (pullback.snd q (A i))) :
    ∃ J : X.IdealSheafData, J.IsFiniteType ∧ J ≤ K ∧ (∀ i, J.comap (A i) = I i) ∧
      ID ≤ J.comap q := by
  classical
  have := Fintype.ofFinite ι
  set K' := K ⊓ ⨅ i, (I i).map (A i) with hK'
  have hK'A : ∀ j, K'.comap (A j) = I j := by
    intro j
    refine le_antisymm ((comap_mono (A j) (inf_le_right.trans (iInf_le _ j))).trans
      (comap_map_le _ _)) ?_
    rw [hK', comap_inf_of_flat, comap_iInf_of_flat]
    refine le_inf (hIK j) (le_iInf fun i ↦ ?_)
    rw [map_eq_ker_subschemeι_comp]
    exact le_comap_ker_of_mk_inf_le _ (A j) (I j) ((hcompat i j).le.trans inf_le_left)
  have hIDK' : ID ≤ K'.comap q := by
    rw [hK', comap_inf_of_flat, comap_iInf_of_flat]
    refine le_inf hIDK (le_iInf fun i ↦ ?_)
    exact ((map_gc _).le_iff_le.mp (hIDI i)).trans (map_comap_snd_le_comap_map (I i) (A i) q)
  obtain ⟨J₁, hJ₁, hJ₁K', hIDJ₁⟩ := exists_isFiniteType_le_of_le_comap q K' ID hID hIDK'
  choose J₂ hJ₂ hJ₂K' hIJ₂ using fun i ↦
    exists_isFiniteType_le_of_le_comap (A i) K' (I i) (hI i) (hK'A i).ge
  have hJft : (J₁ ⊔ Finset.univ.sup J₂).IsFiniteType :=
    hJ₁.sup (Finset.sup_induction isFiniteType_bot (fun a ha b hb ↦ ha.sup hb)
      fun i _ ↦ hJ₂ i)
  have hJK' : J₁ ⊔ Finset.univ.sup J₂ ≤ K' := sup_le hJ₁K' (Finset.sup_le fun i _ ↦ hJ₂K' i)
  refine ⟨J₁ ⊔ Finset.univ.sup J₂, hJft, hJK'.trans inf_le_left, fun i ↦ le_antisymm
    ((comap_mono (A i) hJK').trans (hK'A i).le) ((hIJ₂ i).trans (comap_mono (A i)
      ((Finset.le_sup (f := J₂) (Finset.mem_univ i)).trans le_sup_right))),
    hIDJ₁.trans (comap_mono q le_sup_left)⟩

end DCAG.FiniteTypeIdealSheaf
